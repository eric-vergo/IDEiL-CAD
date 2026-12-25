/*
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
*/

// The links to the public address of a book that IDEiL bundles, pointed at the bundled copy when
// IDEiL's server serves the page (a loopback address). Elsewhere, as on the published site, they
// keep the public address. manual/Main.lean checks that the list is its `bundledBooks`.
document.addEventListener('DOMContentLoaded', () => {
  if (!['127.0.0.1', 'localhost', '[::1]'].includes(location.hostname)) return;
  const books = [['https://lean-lang.org/doc/reference/latest/', '../reference/'],
    ['https://lean-lang.org/learn/', '../']];
  for (const [u, p] of books)
    for (const a of document.querySelectorAll('a[href="' + u + '"]'))
      a.setAttribute('href', p);
});
