/*
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
*/

// The source locations of the manual's API reference as links into a source repository
// (manual/Main.lean). The page names the repository in <meta name="ideil-source-url">. A page that
// IDEiL shows (data-lean-links) keeps its ideil: links, which IDEiL opens itself.
document.addEventListener('DOMContentLoaded', () => {
  const m = document.querySelector('meta[name="ideil-source-url"]');
  if (!m || document.documentElement.hasAttribute('data-lean-links')) return;
  for (const s of document.querySelectorAll('.ideil-src-text')) {
    const a = document.createElement('a');
    a.href = m.content.replace(/\/$/, '') + '/' + s.dataset.path + '#L' + s.dataset.line;
    a.textContent = s.textContent;
    s.replaceChildren(a);
  }
});
