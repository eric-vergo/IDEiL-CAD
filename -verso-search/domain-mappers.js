/**
 * Copyright (c) 2026 Lean FRO LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo, Claude (Anthropic)
 */

// Enable typescript
// @ts-check

// The search box's configuration: how each documentation domain's entries in `xref.json` become
// searchable items, the priorities of the results, and the path of the full-page search view. Verso
// writes it as data, `search-config.json` next to this module, and this module turns it into the
// domain mappers that the search box uses. Mappers that a site gives as JavaScript code come from
// `custom-domain-mappers.js`, which Verso generates only for them.

import { renderSuggestion, searchablesOf } from "./domain-searchables.js";

/**
 * @typedef {import("./search-box.js").DomainMappers} DomainMappers
 * @typedef {import("./search-box.js").SearchPrioritiesInput} SearchPrioritiesInput
 * @typedef {import("./domain-searchables.js").Searchables} Searchables
 * @typedef {{displayName: string, className: string, searchables: Searchables}} DomainConfig
 * @typedef {{
 *   searchPagePath: string | null,
 *   priorities: SearchPrioritiesInput,
 *   domains: Record<string, DomainConfig>,
 *   customDomains: boolean,
 * }} SiteSearchConfig
 */

const configUrl = new URL("search-config.json", import.meta.url);

/**
 * The configuration of a site whose configuration cannot be loaded: no domains, so the search box
 * finds no names, and no search page.
 * @type {SiteSearchConfig}
 */
const emptyConfig = { searchPagePath: null, priorities: {}, domains: {}, customDomains: false };

/**
 * Loads the site's configuration. A failure (also a load that leaving the page aborts) is logged,
 * and the search box goes on without domains rather than failing the modules that import this one.
 * @returns {Promise<SiteSearchConfig>}
 */
const loadConfig = async () => {
    try {
        const response = await fetch(configUrl);
        if (!response.ok) {
            throw new Error(
                `Failed to load ${configUrl.href}: ${response.status} ${response.statusText}`,
            );
        }
        const config = /** @type {SiteSearchConfig} */ (await response.json());
        for (const domain of Object.values(config.domains)) {
            if (typeof domain.displayName !== "string" || !domain.searchables?.kind) {
                throw new Error("Invalid search domain");
            }
        }
        return config;
    } catch (error) {
        console.warn("The search box's configuration is unavailable:", error);
        return emptyConfig;
    }
};

/**
 * Loads the site's mappers that are code, when it has some. A failure is logged, and the search box
 * goes on without them.
 * @param {SiteSearchConfig} config
 * @returns {Promise<DomainMappers>}
 */
const loadCustomMappers = async (config) => {
    if (!config.customDomains) return {};
    try {
        const url = new URL("custom-domain-mappers.js", import.meta.url).href;
        return (await import(url)).domainMappers;
    } catch (error) {
        console.warn("The site's own domain mappers are unavailable:", error);
        return {};
    }
};

const config = await loadConfig();

/** @type {DomainMappers} */
const customMappers = await loadCustomMappers(config);

/**
 * The domain mappers of the site, by domain name.
 * @type {DomainMappers}
 */
export const domainMappers = {
    ...Object.fromEntries(
        Object.entries(config.domains).map(([domainId, domain]) => [
            domainId,
            {
                dataToSearchables: searchablesOf(domainId, domain.searchables),
                displayName: domain.displayName,
                className: domain.className,
                ...(domain.searchables.kind === "suggestions"
                    ? { customRender: renderSuggestion }
                    : {}),
            },
        ]),
    ),
    ...customMappers,
};

/**
 * The priorities of the site's search results.
 * @type {SearchPrioritiesInput}
 */
export const searchPriorities = config.priorities;

/**
 * The site-root-relative path of the full-page search results view, if the site has one.
 * @type {string | null}
 */
export const searchPagePath = config.searchPagePath ?? null;
