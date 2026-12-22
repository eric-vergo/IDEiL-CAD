/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 * posix_spawnp for Ideil/Rt/IO.lean, with the child's spawn attributes: only descriptors 0-2 reach it (every
 * other one is closed at exec, whatever its close-on-exec flag), every signal at its default action and none
 * blocked, optionally a process group, its quality-of-service clamp (the class a build runs at) and, under a
 * terminal's crash reporter, crash exception ports reset so that a child that aborts leaves the host's small
 * report instead of the reporter's memory dump. Policy (which class, which group) is Lean's; errno -> IO.Error
 * as in c/ideil_sys.c. Also the other side of a child: a worker's protocol pipes moved off descriptors 0
 * and 1, so that no process the worker starts (with IO.Process, which passes 0-2 on) holds them.
 * C: POSIX_SPAWN_CLOEXEC_DEFAULT, posix_spawnattr_set_qos_class_np, posix_spawnattr_setexceptionports_np and
 * task_get_exception_ports are Darwin C APIs the toolchain's IO.Process does not reach. */
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <stdlib.h>
#include <unistd.h>
#ifdef __APPLE__
#include <mach/mach.h>
#include <pthread/spawn.h>
#endif
extern char **environ;
#ifndef POSIX_SPAWN_CLOEXEC_DEFAULT  /* not Darwin: descriptors without close-on-exec still reach the child */
#define POSIX_SPAWN_CLOEXEC_DEFAULT 0
#define posix_spawn_file_actions_addinherit_np(fa, i) 0
#define POSIX_SPAWN_START_SUSPENDED 0  /* the caller stops it (startGuard) */
#endif
#define S(o) lean_string_cstr(o)
#ifdef __APPLE__
/* Whether this task has a task-level EXC_CRASH handler. A terminal's crash reporter (VS Code's Crashpad)
 * sets one, and children inherit it across fork and exec; launchd (Finder, the Dock) sets none, so a
 * process started from there sees 0 and its children's ports are left as they are. */
static int foreign_crash_handler(void) {
  exception_mask_t m[EXC_TYPES_COUNT]; exception_handler_t p[EXC_TYPES_COUNT];
  exception_behavior_t b[EXC_TYPES_COUNT]; thread_state_flavor_t f[EXC_TYPES_COUNT];
  mach_msg_type_number_t n = EXC_TYPES_COUNT; int any = 0;
  if (task_get_exception_ports(mach_task_self(), EXC_MASK_CRASH, m, &n, p, b, f) != KERN_SUCCESS) return 0;
  for (mach_msg_type_number_t i = 0; i < n; i++)
    if (MACH_PORT_VALID(p[i])) { any = 1; mach_port_deallocate(mach_task_self(), p[i]); }
  return any;
}
/* The child's attributes: qos 1 utility, 2 background (a clamp its descendants inherit), else none; the
 * crash, resource and guard exception ports set to no port when a foreign crash handler is inherited (the
 * mask of scripts/crashpad_off.py), so crashes fall through to the host's handler (ReportCrash). */
static void child_attrs(posix_spawnattr_t *at, uint32_t qos) {
  uint32_t c = qos & 0xff;  /* bit 8: keep an inherited handler (the test build's keepCrashPorts) */
  if (c == 1 || c == 2) posix_spawnattr_set_qos_class_np(at, c == 1 ? QOS_CLASS_UTILITY : QOS_CLASS_BACKGROUND);
  if (!(qos & 0x100) && foreign_crash_handler())
    posix_spawnattr_setexceptionports_np(at, EXC_MASK_CRASH | EXC_MASK_RESOURCE | EXC_MASK_GUARD, MACH_PORT_NULL,
                                         EXCEPTION_DEFAULT, THREAD_STATE_NONE);
}
#else
static void child_attrs(posix_spawnattr_t *at, uint32_t qos) { (void)at; (void)qos; }  /* no classes here */
#endif
/* posix_spawnp: argv (argv[0] looked up on PATH), envp (empty: inherit), cwd ("": inherit), child fds 0/1/2
 * (f_i == i: this process's own stream i, inherited as itself), qos (0 inherit, 1 utility, 2 background;
 * plus 0x100: an inherited crash handler kept, never set by the product),
 * pg (0 this process's group, 1 a new group of its own, whose leader starts stopped, else the group pg); the pid */
LEAN_EXPORT lean_obj_res ideil_sys_spawn(b_lean_obj_arg argv, b_lean_obj_arg envp, b_lean_obj_arg cwd,
    uint32_t f0, uint32_t f1, uint32_t f2, uint32_t qos, uint64_t pg) {
  size_t n = lean_array_size(argv), m = lean_array_size(envp);
  char **av = calloc(n + 1, sizeof(char *)), **ev = calloc(m + 1, sizeof(char *));
  for (size_t i = 0; i < n; i++) av[i] = (char *)S(lean_array_get_core(argv, i));
  for (size_t i = 0; i < m; i++) ev[i] = (char *)S(lean_array_get_core(envp, i));
  posix_spawn_file_actions_t fa; posix_spawn_file_actions_init(&fa);
  uint32_t fs[3] = {f0, f1, f2};
  for (int i = 0; i < 3; i++)  /* dup2 onto itself would not clear close-on-exec, nor count as a file action */
    if (fs[i] == (uint32_t)i) posix_spawn_file_actions_addinherit_np(&fa, i);
    else posix_spawn_file_actions_adddup2(&fa, (int)fs[i], i);
  if (lean_string_size(cwd) > 1) posix_spawn_file_actions_addchdir_np(&fa, S(cwd));
  posix_spawnattr_t at; posix_spawnattr_init(&at); child_attrs(&at, qos);
  sigset_t all, none; sigfillset(&all); sigemptyset(&none);
  posix_spawnattr_setsigdefault(&at, &all); posix_spawnattr_setsigmask(&at, &none);
  short fl = POSIX_SPAWN_SETSIGDEF | POSIX_SPAWN_SETSIGMASK | POSIX_SPAWN_CLOEXEC_DEFAULT;
  if (pg) { fl |= POSIX_SPAWN_SETPGROUP; posix_spawnattr_setpgroup(&at, pg == 1 ? 0 : (pid_t)pg); }
  if (pg == 1) fl |= POSIX_SPAWN_START_SUSPENDED;  /* a leader is created stopped: no moment in which it runs */
  posix_spawnattr_setflags(&at, fl);
  pid_t pid; int e = n ? posix_spawnp(&pid, av[0], &fa, &at, av, m ? ev : environ) : EINVAL;
  posix_spawnattr_destroy(&at); posix_spawn_file_actions_destroy(&fa); free(av); free(ev);
  if (e) { errno = e; return lean_io_result_mk_error(lean_decode_io_error(errno, n ? lean_array_get_core(argv, 0) : NULL)); }
  return lean_io_result_mk_ok(lean_box_uint64((uint64_t)pid));
}
/* The protocol's pipes on descriptors 0 and 1 moved to new close-on-exec descriptors (at least 3), so that
 * no child inherits them; then 0 reads /dev/null and 1 writes to 2 (stderr; /dev/null when 2 is not open).
 * The two new descriptors as (in << 32) | out. On an error, 0 and 1 are the protocol's pipes as before. */
LEAN_EXPORT lean_obj_res ideil_sys_protocol_fds(void) {
  int in = fcntl(0, F_DUPFD_CLOEXEC, 3), out = fcntl(1, F_DUPFD_CLOEXEC, 3);
  int nul = open("/dev/null", O_RDWR | O_CLOEXEC);
  if (in < 0 || out < 0 || nul < 0 || dup2(nul, 0) < 0 || (dup2(2, 1) < 0 && dup2(nul, 1) < 0)) {
    int e = errno; if (in >= 0) { dup2(in, 0); close(in); }  /* 0 again what it was; a dup2 onto 1 that fails keeps 1 */
    if (out >= 0) close(out);
    if (nul >= 0) close(nul);
    errno = e;
    return lean_io_result_mk_error(lean_decode_io_error(errno, NULL));
  }
  close(nul);
  return lean_io_result_mk_ok(lean_box_uint64(((uint64_t)in << 32) | (uint32_t)out));
}
