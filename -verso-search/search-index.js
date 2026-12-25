/**
 * Copyright (c) 2026 Lean FRO LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo, Claude (Anthropic)
 */

// Enable typescript
// @ts-check

// Starts loading the full-text search index, `searchIndex.json` next to this script, and makes it
// available as the promise `window.versoSearchIndex`. The search box, the full-page search view and
// the highlighting of search terms all wait for this one promise, so each page fetches the index
// once. The promise resolves to `null` when the index cannot be loaded (also when the page is opened
// as a file, which browsers do not let fetch other files); full-text search then finds nothing.

/**
 * @typedef {{index: any, docPriorities: Record<string, number>, version: string}} LoadedSearchIndex
 */

(() => {
    const script = document.currentScript;
    const url = new URL(
        "searchIndex.json",
        script instanceof HTMLScriptElement ? script.src : document.baseURI,
    );
    const windowAny = /** @type {any} */ (window);
    /** @type {Promise<LoadedSearchIndex | null>} */
    const loaded = fetch(url)
        .then((response) => {
            if (!response.ok) {
                throw new Error(
                    `Failed to load ${url.href}: ${response.status} ${response.statusText}`,
                );
            }
            return response.json();
        })
        .then((data) => {
            if (typeof data.version !== "string" || !data.version) {
                throw new Error("Missing search index version");
            }
            return {
                index: windowAny.elasticlunr ? windowAny.elasticlunr.Index.load(data.index) : null,
                docPriorities: data.priorities ?? {},
                version: data.version,
            };
        })
        .catch((error) => {
            console.error("The full-text search index is unavailable:", error);
            return null;
        });
    windowAny.versoSearchIndex = loaded;
})();
