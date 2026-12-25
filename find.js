/**
 * Copyright (c) 2024 Lean FRO LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Author: David Thrane Christiansen
 */

// Enable typescript
// @ts-check

/**
 * @typedef {{id: string, address: string, data: unknown}} Item // Metadata for one particular item. The `data` depends on the domain.
 * @typedef {Record<string, Item[]>} DomainData // A mapping from canonical names to metadata. The array is usually a singleton.
 * @typedef {{title: string | null, description: string | null, contents: DomainData}} Domain
 * @typedef {Record<string, Domain>} XRef
 * @typedef {Item & {domain: string, name: string}} Option // An item together with the name of the domain that contains it.
 */

/**
 * The replacements for characters that are not valid in slugs. This mirrors the mangling table in
 * MultiVerso.Slug.
 * @type {Record<string, string>}
 */
const slugReplacements = {
    "<": "_LT_",
    ">": "_GT_",
    ";": "_SEMI_",
    "‹": "_FLQ_",
    "›": "_FRQ_",
    "«": "_FLQQ_",
    "»": "_FLQQ_",
    "⟨": "_LANGLE_",
    "⟩": "_RANGLE_",
    "(": "_LPAR_",
    ")": "_RPAR_",
    "[": "_LSQ_",
    "]": "_RSQ_",
    "→": "_ARR_",
    "↦": "_MAPSTO_",
    "⊢": "_VDASH_",
};

/**
 * Converts a string to a valid slug, mangling as appropriate. This mirrors the slug computation in
 * MultiVerso.Slug, so names can be compared with links that were minted from their slugs.
 * @param {string} s
 * @returns {string}
 */
function sluggify(s) {
    let out = "";
    for (const c of s) {
        if (/^[a-zA-Z0-9_-]$/.test(c)) out += c;
        else if (c === " " || c === "\t" || c === "\r" || c === "\n") out += "-";
        else out += slugReplacements[c] ?? "___";
    }
    return out;
}

/**
 * Creates an element whose children are the given nodes and strings.
 * @template {keyof HTMLElementTagNameMap} K
 * @param {K} tag
 * @param {...(Node | string)} children
 * @returns {HTMLElementTagNameMap[K]}
 */
function el(tag, ...children) {
    const elem = document.createElement(tag);
    elem.append(...children);
    return elem;
}

/**
 * Shows a heading and an explanatory message once the page has loaded.
 * @param {string} title
 * @param {...Node} message
 */
function show(title, ...message) {
    showWith(true, title, ...message);
}

/**
 * Shows a heading and an explanatory message once the page has loaded. With `setTitle` false, the
 * document keeps its own title.
 * @param {boolean} setTitle
 * @param {string} title
 * @param {...Node} message
 */
function showWith(setTitle, title, ...message) {
    const render = () => {
        if (setTitle) document.title = title;
        document.querySelector("#title")?.replaceChildren(title);
        document.querySelector("#message")?.replaceChildren(...message);
    };
    if (document.readyState === "loading") {
        addEventListener("DOMContentLoaded", render);
    } else {
        render();
    }
}

/**
 * A historical section link carries a slug. Compare that spelling directly with each
 * section's slug. Mangling the query would turn unrelated names into plausible aliases.
 * A literal name may itself coincide with a historical slug, so an unmarked link must
 * offer both interpretations. Generated canonical links require an exact match.
 * @param {XRef} xref
 * @param {string[]} domains
 * @param {string} name
 * @param {boolean} canonical
 * @returns {Option[]}
 */
function lookup(xref, domains, name, canonical) {
    /** @type {Option[]} */
    const options = [];
    for (const domain of domains) {
        const items = xref[domain]?.contents;
        if (!items) continue;
        if (Object.hasOwn(items, name)) {
            for (const item of items[name] ?? []) {
                options.push({ ...item, domain, name });
            }
        }
        if (canonical || domain !== "Verso.Genre.Manual.section" || !/^[a-zA-Z0-9_-]+$/.test(name)) {
            continue;
        }
        for (const [key, entries] of Object.entries(items)) {
            if (key !== name && sluggify(key) === name) {
                for (const item of entries) {
                    options.push({ ...item, domain, name: key });
                }
            }
        }
    }
    return options;
}

/**
 * Computes the URL of an item.
 *
 * Stored addresses look like absolute paths ('/Axiom'). The URL is relative to the `<base>` tag, so
 * the leading slash is removed.
 * @param {Option} option
 * @returns {URL}
 */
function optionUrl(option) {
    const url = new URL(option.address.replace(/^\//, ""), document.baseURI);
    url.hash = option.id;
    return url;
}

/**
 * Describes a domain by its title, falling back to its name.
 * @param {XRef} xref
 * @param {string} domain
 * @returns {(Node | string)[]}
 */
function describeDomain(xref, domain) {
    const title = xref[domain]?.title;
    return title ? [el("code", domain), ": ", title] : [el("code", domain)];
}

/**
 * Loads the cross-reference database from the site root.
 * @returns {Promise<XRef>}
 */
async function loadXref() {
    const url = new URL("xref.json", document.baseURI);
    const response = await fetch(url);
    if (!response.ok) {
        throw new Error(`Failed to load ${url.href}: ${response.status} ${response.statusText}`);
    }
    return /** @type {XRef} */ (await response.json());
}

async function main() {
    const params = new URLSearchParams(document.location.search);
    const name = params.get("name");
    /** @type {XRef} */
    let xref;
    try {
        xref = await loadXref();
    } catch (error) {
        console.error("Cross-reference data is unavailable:", error);
        show(
            "Cross-reference data is unavailable",
            el(
                "p",
                "The cross-reference database for this site did not load, so no names can be found.",
            ),
        );
        return;
    }

    if (!name) {
        // Keep the page's own title: "No name provided" describes the missing query parameter,
        // not the page, and would otherwise become the name of a bookmark or browser tab.
        showWith(
            false,
            "No name provided",
            el(
                "p",
                "This page expects a ",
                el("code", "name"),
                " query parameter, along with documentation domains.",
            ),
        );
        return;
    }

    const requested = [...new Set(params.getAll("domain"))];
    const unknown = requested.filter((d) => !Object.hasOwn(xref, d));
    const domains =
        requested.length > 0 ? requested.filter((d) => Object.hasOwn(xref, d)) : Object.keys(xref);

    /** @type {Node[]} */
    const unknownNote =
        unknown.length > 0
            ? [
                  el(
                      "p",
                      unknown.length === 1
                          ? "This domain does not exist:"
                          : "These domains do not exist:",
                  ),
                  el("ul", ...unknown.map((d) => el("li", el("code", d)))),
              ]
            : [];

    const options = lookup(xref, domains, name, params.get("canonical") === "1");
    const [only] = options;

    if (only && options.length === 1) {
        window.location.replace(optionUrl(only));
    } else if (options.length === 0) {
        show(
            `Not found: '${name}'`,
            el("p", "The name ", el("code", name), " was not found."),
            ...unknownNote,
            ...(domains.length > 0
                ? [
                      el("p", "Searched domains:"),
                      el("ul", ...domains.map((d) => el("li", ...describeDomain(xref, d)))),
                  ]
                : [el("p", "No domains were searched.")]),
        );
    } else {
        show(
            `Ambiguous: '${name}'`,
            el("p", "The name ", el("code", name), " refers to more than one item. Options:"),
            el(
                "ul",
                ...options.map((option) => {
                    const data = option.data;
                    const title =
                        data && typeof data === "object" && "title" in data &&
                        typeof data.title === "string" && data.title !== option.name
                            ? data.title + " — "
                            : "";
                    const link = el(
                        "a",
                        title,
                        el("code", option.name),
                        " in ",
                        ...describeDomain(xref, option.domain),
                        " (",
                        el("code", option.address + "#" + option.id),
                        ")",
                    );
                    link.href = optionUrl(option).href;
                    return el("li", el("p", link));
                }),
            ),
            ...unknownNote,
        );
    }
}

void main();
