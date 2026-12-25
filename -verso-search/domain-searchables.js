/**
 * Copyright (c) 2026 Lean FRO LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo, Claude (Anthropic)
 */

// Enable typescript
// @ts-check

// The ways of turning a documentation domain's entries in `xref.json` into searchable items that
// the search box provides. A site's `search-config.json` names one of them for each domain (the
// Lean type `Verso.Search.Searchables`), so no code has to be generated for the site.

/**
 * @typedef {import("./search-box.js").Searchable} Searchable
 * @typedef {import("./search-box.js").DomainDataToSearchables} DomainDataToSearchables
 * @typedef {import("./search-box.js").CustomResultRender} CustomResultRender
 * @typedef {{kind: "names"}
 *         | {kind: "dataField", field: string}
 *         | {kind: "sections"}
 *         | {kind: "examples"}
 *         | {kind: "suggestions"}} Searchables
 */

/**
 * The link to an item of `xref.json`: its page and its id.
 * @param {any} item
 * @returns {string}
 */
const itemAddress = (item) => {
    if (typeof item.address !== "string" || typeof item.id !== "string") {
        throw new Error("Missing cross-reference destination");
    }
    return `${item.address}#${item.id}`;
};

/**
 * The entries of a domain's contents: each canonical name with its items.
 * @param {any} domainData
 * @returns {[string, any[]][]}
 */
const entriesOf = (domainData) => Object.entries(domainData.contents);

/**
 * Definitions in examples. Examples with repeated names should really get differing canonical
 * names, but it's unclear what to use for them, so each name is shown with as much of its context
 * as tells apart the examples that define it.
 * @param {string} domainId
 * @returns {DomainDataToSearchables}
 */
const exampleSearchables = (domainId) => (domainData) => {
    /** @type {Map<string, {context: string[], name: string, address: string}[]>} */
    const byName = new Map();
    for (const [, value] of entriesOf(domainData)) {
        for (const v of value) {
            const address = itemAddress(v);
            const name = v.data[address].display;
            const entries = byName.get(name) ?? [];
            entries.push({ context: v.data[address].context, name, address });
            byName.set(name, entries);
        }
    }
    return [...byName.values()].flatMap((value) => {
        const firstCtxt = value[0]?.context ?? [];
        let prefixLength = 0;
        for (let i = 0; i < firstCtxt.length; i++) {
            if (value.every((v) => i < v.context.length && v.context[i] === firstCtxt[i])) {
                prefixLength++;
            } else break;
        }
        return value.map((v) => ({
            searchKey: v.context.slice(prefixLength).concat(v.name).join(" › "),
            address: v.address,
            domainId,
            ref: value,
        }));
    });
};

/**
 * The function that turns the entries of the domain `domainId` into searchable items, in the way
 * that `searchables` describes.
 * @param {string} domainId
 * @param {Searchables} searchables
 * @returns {DomainDataToSearchables}
 */
export const searchablesOf = (domainId, searchables) => {
    switch (searchables.kind) {
        case "names":
            return (domainData) =>
                entriesOf(domainData).map(([key, value]) => ({
                    searchKey: key,
                    address: itemAddress(value[0]),
                    domainId,
                    ref: value,
                }));
        case "dataField": {
            const field = searchables.field;
            return (domainData) =>
                entriesOf(domainData).map(([, value]) => ({
                    searchKey: value[0].data[field],
                    address: itemAddress(value[0]),
                    domainId,
                    ref: value,
                }));
        }
        case "sections":
            return (domainData) =>
                entriesOf(domainData).map(([, value]) => ({
                    searchKey: `${value[0].data.sectionNum ?? ""} ${value[0].data.title}`,
                    address: itemAddress(value[0]),
                    domainId,
                    ref: value,
                    priority: value[0].data.searchPriority ?? 50,
                }));
        case "examples":
            return exampleSearchables(domainId);
        case "suggestions":
            return (domainData) =>
                entriesOf(domainData).map(([, value]) => ({
                    searchKey: value[0].data.searchTerm,
                    address: itemAddress(value[0]),
                    domainId,
                    ref: value[0].data.suggestedRedirect,
                }));
        default:
            console.error(`Unknown way of making searchable items for ${domainId}:`, searchables);
            return () => [];
    }
};

/**
 * Shows a suggestion with the name that it suggests.
 * @type {CustomResultRender}
 */
export const renderSuggestion = (searchable, matchedParts, document) => {
    const searchTerm = document.createElement("p");
    for (const { t, v } of matchedParts) {
        if (t === "text") {
            searchTerm.append(v);
        } else {
            const emEl = document.createElement("em");
            searchTerm.append(emEl);
            emEl.textContent = v;
        }
    }
    searchTerm.append(document.createElement("br"));
    searchTerm.append(`↪ ${searchable.ref}`);
    return searchTerm;
};
