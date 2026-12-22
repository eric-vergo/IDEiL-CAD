/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 * POSIX wrappers for Ideil/Rt/IO.lean. Any thread. Errors become IO.Error. Lean sets policy. */
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <dirent.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/wait.h>
#ifdef __APPLE__
#define st_mtim st_mtimespec
#define st_ctim st_ctimespec
#endif
extern char **environ;
#define ERR(p) lean_io_result_mk_error(lean_decode_io_error(errno, p))
#define OK(o) lean_io_result_mk_ok(o)
#define OKU(e, p) ({ long v_ = (e); v_ < 0 ? ERR(p) : OK(lean_box_uint64((uint64_t)v_)); }) /* e once */
#define S(o) lean_string_cstr(o)
#define RETRY(e) ({ long r_; do r_ = (e); while (r_ < 0 && errno == EINTR); r_; })
/* open(2) close-on-exec; kind: 0 read, 1 write (create, truncate), 2 append (create), 3 as 1 but 0600 and never through a symlink,
 * 4 read nonblocking without links, 5 read nonblocking, 6 on Darwin try a directory lock (UINT64_MAX if busy) */
LEAN_EXPORT lean_obj_res ideil_sys_open(b_lean_obj_arg p, uint32_t kind) {
  int f = kind == 4 ? O_RDONLY | O_NONBLOCK | O_NOFOLLOW : kind == 5 ? O_RDONLY | O_NONBLOCK
        : kind == 0 || kind == 6 ? O_RDONLY : O_WRONLY | O_CREAT | (kind == 2 ? O_APPEND : O_TRUNC) | (kind == 3 ? O_NOFOLLOW : 0);
#ifdef __APPLE__
  if (kind == 6) f = O_SEARCH | O_EXLOCK | O_NONBLOCK;
#endif
  int fd = RETRY(open(S(p), f | O_CLOEXEC, kind == 3 ? 0600 : 0644));
  if (fd < 0 && kind == 6 && errno == EWOULDBLOCK) return OK(lean_box_uint64(UINT64_MAX));
  return OKU(fd, p); }
LEAN_EXPORT lean_obj_res ideil_sys_close(uint64_t fd) { return OKU(close((int)fd), NULL); }  /* close(2) of fd */
LEAN_EXPORT lean_obj_res ideil_sys_read(uint64_t fd, uint64_t n) {  /* read(2) of up to n bytes, a fresh ByteArray */
  lean_object *a = lean_alloc_sarray(1, 0, n);
  long r = RETRY(read((int)fd, lean_sarray_cptr(a), n));
  if (r < 0) { lean_dec(a); return ERR(NULL); }
  lean_to_sarray(a)->m_size = (size_t)r; return OK(a); }
LEAN_EXPORT lean_obj_res ideil_sys_write(uint64_t fd, b_lean_obj_arg a, uint64_t off) {  /* write(2) of a from byte off; the count */
  return OKU(RETRY(write((int)fd, lean_sarray_cptr(a) + off, lean_sarray_size(a) - off)), NULL); }
LEAN_EXPORT lean_obj_res ideil_sys_lseek(uint64_t fd, uint64_t off, uint32_t wh) {  /* whence 0 set, 1 cur, 2 end; the offset */
  return OKU(lseek((int)fd, (int64_t)off, wh == 0 ? SEEK_SET : wh == 1 ? SEEK_CUR : SEEK_END), NULL); }
/* stat4: #[kind (0 file, 1 dir, 2 other, 3 symbolic link: lstat only), size in bytes, mtime s, mtime ns, device, inode,
 * link count, ctime s, ctime ns] for _stat, _lstat, _fstat */
static lean_obj_res stat4(int r, struct stat *s, b_lean_obj_arg p) {
  if (r < 0) return ERR(p);
  uint64_t v[9] = {S_ISREG(s->st_mode) ? 0 : S_ISDIR(s->st_mode) ? 1 : S_ISLNK(s->st_mode) ? 3 : 2, (uint64_t)s->st_size,
                   (uint64_t)s->st_mtim.tv_sec, (uint64_t)s->st_mtim.tv_nsec, (uint64_t)s->st_dev, (uint64_t)s->st_ino,
                   (uint64_t)s->st_nlink, (uint64_t)s->st_ctim.tv_sec, (uint64_t)s->st_ctim.tv_nsec};
  lean_object *a = lean_mk_empty_array();
  for (int i = 0; i < 9; i++) a = lean_array_push(a, lean_box_uint64(v[i]));
  return OK(a); }
LEAN_EXPORT lean_obj_res ideil_sys_stat(b_lean_obj_arg p) { struct stat s; return stat4(stat(S(p), &s), &s, p); }
LEAN_EXPORT lean_obj_res ideil_sys_lstat(b_lean_obj_arg p) { struct stat s; return stat4(lstat(S(p), &s), &s, p); }  /* a link itself */
LEAN_EXPORT lean_obj_res ideil_sys_fstat(uint64_t fd) { struct stat s; return stat4(fstat((int)fd, &s), &s, NULL); }
LEAN_EXPORT lean_obj_res ideil_sys_mkdir(b_lean_obj_arg p, uint32_t mode) { return OKU(mkdir(S(p), (mode_t)mode), p); }  /* mkdir(2) with mode */
LEAN_EXPORT lean_obj_res ideil_sys_unlink(b_lean_obj_arg p) { return OKU(unlink(S(p)), p); }  /* unlink(2) of a file */
LEAN_EXPORT lean_obj_res ideil_sys_rmdir(b_lean_obj_arg p) { return OKU(rmdir(S(p)), p); }  /* rmdir(2) of an empty directory */
LEAN_EXPORT lean_obj_res ideil_sys_rename(b_lean_obj_arg a, b_lean_obj_arg b) { return OKU(rename(S(a), S(b)), a); }  /* rename(2) a to b */
/* rename(2) that fails (EEXIST) when dst names anything, a dangling link or an empty folder too */
LEAN_EXPORT lean_obj_res ideil_sys_rename_excl(b_lean_obj_arg a, b_lean_obj_arg b) {
#ifdef __APPLE__
  return OKU(renamex_np(S(a), S(b), RENAME_EXCL), b);
#else
  return OKU(renameat2(AT_FDCWD, S(a), AT_FDCWD, S(b), RENAME_NOREPLACE), b);
#endif
}
static lean_obj_res list_dir(b_lean_obj_arg p, size_t max) {  /* at most max entry names, without . and .. */
  DIR *d = opendir(S(p)); if (!d) return ERR(p);
  lean_object *a = lean_mk_empty_array(); struct dirent *e; size_t n = 0;
  while (n < max && (errno = 0, (e = readdir(d))))
    if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..")) { a = lean_array_push(a, lean_mk_string(e->d_name)); n++; }
  if (n < max && errno) { int err = errno; closedir(d); lean_dec(a); errno = err; return ERR(p); }
  closedir(d); return OK(a); }
LEAN_EXPORT lean_obj_res ideil_sys_list_dir(b_lean_obj_arg p) { return list_dir(p, (size_t)-1); }  /* every name */
LEAN_EXPORT lean_obj_res ideil_sys_list_dir_max(b_lean_obj_arg p, uint32_t max) { return list_dir(p, max); }  /* the first max */
/* pipe(2): (read end << 32) | write end, both close-on-exec. Darwin has no pipe2, so another thread's spawn may
 * fall between pipe and fcntl; its child still gets none of the two (c/ideil_spawn.c passes only 0-2, and the
 * pty child closes everything above 2). */
LEAN_EXPORT lean_obj_res ideil_sys_pipe(void) {
  int p[2]; if (pipe(p) < 0) return ERR(NULL);
  fcntl(p[0], F_SETFD, FD_CLOEXEC); fcntl(p[1], F_SETFD, FD_CLOEXEC);
  return OK(lean_box_uint64(((uint64_t)p[0] << 32) | (uint32_t)p[1])); }
LEAN_EXPORT lean_obj_res ideil_sys_wait(uint64_t pid, uint8_t nohang) {  /* waitpid: 0 running, else 1 + status */
  int st = 0; long r = RETRY(waitpid((pid_t)pid, &st, nohang ? WNOHANG : 0));
  if (r <= 0) return r < 0 ? ERR(NULL) : OK(lean_box_uint64(0));
  return OK(lean_box_uint64(1 + (WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st))));
}
LEAN_EXPORT lean_obj_res ideil_sys_kill(uint64_t pid, uint32_t sig) { return OKU(kill((pid_t)pid, (int)sig), NULL); }  /* kill(2): signal sig to pid */
LEAN_EXPORT lean_obj_res ideil_sys_environ(void) {  /* the environment as `K=V` strings */
  lean_object *a = lean_mk_empty_array();
  for (char **e = environ; *e; e++) a = lean_array_push(a, lean_mk_string(*e));
  return OK(a); }
LEAN_EXPORT lean_obj_res ideil_sys_mono_ns(void) {  /* CLOCK_MONOTONIC in nanoseconds */
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
  return OK(lean_box_uint64((uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec)); }
