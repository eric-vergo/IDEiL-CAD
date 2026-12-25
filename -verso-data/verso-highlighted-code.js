;(async () => {
    // Don't show hovers inside of closed tactic states
    function blockedByTactic(elem) {
        let parent = elem.parentNode;
        while (parent && "classList" in parent) {
            if (parent.classList.contains("tactic")) {
                const toggle = parent.querySelector(":scope > input.tactic-toggle");
                if (toggle) {
                    return !toggle.checked;
                }
            }
            parent = parent.parentNode;
        }
        return false;
    }

    // The innermost element under the pointer, used to show only the most specific hover
    let hoverTarget = null;
    let pointerX, pointerY;
    let parked = false;
    function trackPointer(event) {
        if (pointerX !== event.clientX || pointerY !== event.clientY) parked = false;
        pointerX = event.clientX;
        pointerY = event.clientY;
    }
    document.addEventListener(
        "mouseover",
        (e) => {
            trackPointer(e);
            hoverTarget = e.target;
        },
        true,
    );

    // Visible tippy references; a tooltip is blocked while an unrelated one is visible
    const visibleTippies = new Set();
    function blockedByTippy(elem) {
        for (const ref of visibleTippies) {
            if (!ref.contains(elem) && !elem.contains(ref)) return true;
        }
        return false;
    }

    // Whether the element's tooltip would have content to show. Content nested in a
    // collapsed tactic region is covered by the region's proof-state tooltip, whether or
    // not a tippy instance is currently attached to it.
    function showsContent(el) {
        if (!el._tippy) return false;
        if (el.classList.contains("tactic")) {
            const toggle = el.querySelector(":scope > input.tactic-toggle");
            return !!toggle && !toggle.checked;
        }
        return (
            (!!el.querySelector(".hover-info") || "versoHover" in el.dataset) &&
            !blockedByTactic(el)
        );
    }

    // The nearest enclosing element whose tooltip has content
    function innermostShowable(el) {
        while (el && el.nodeType === Node.ELEMENT_NODE) {
            if (showsContent(el)) return el;
            el = el.parentElement;
        }
        return null;
    }

    const tokenSelector =
        ".hl.lean .const.token, .hl.lean .keyword.token, .hl.lean .literal.token, .hl.lean .option.token, .hl.lean .var.token, .hl.lean .typed.token, .hl.lean .has-info, .hl.lean .tactic, .hl.lean .level-var, .hl.lean .level-const, .hl.lean .level-op, .hl.lean .sort";

    // Tippy attaches its triggers only after the documentation arrives. Remember the
    // latest trigger while waiting, respecting Escape even within a multi-part token.
    const pending = new AbortController();
    const options = { capture: true, signal: pending.signal };
    let trigger = null;
    document.addEventListener("mouseover", (event) => {
        const token = event.target.closest(tokenSelector);
        if (!token) trigger = null;
        else if (!token.contains(event.relatedTarget)) trigger = "hover";
    }, options);
    document.addEventListener("focusin", (event) => {
        trigger = event.target.matches(tokenSelector) ? "focus" : null;
    }, options);
    // Escape also cancels the show delay, including on enclosing tokens. Leave
    // the key available to the rest of the page and the focused control.
    const dismissible = new Set();
    function dismissHovers(event) {
        if (event.key !== "Escape" || event.isComposing) return;
        trigger = null;
        for (const tip of dismissible) {
            tip.clearDelayTimeouts();
            tip.hide();
        }
        dismissible.clear();
    }
    document.addEventListener("keydown", dismissHovers, true);

    // A reader can reach code while other page assets are still loading.
    await new Promise(resolve => window.addEventListener("load", resolve, { once: true }));

    // Binding highlights via event delegation with cached lookups
    const bindingCache = new Map(); // context+binding -> [token elements]
    let highlightedTokens = [];
    function getBindingTokens(context, binding) {
        const key = context + "\0" + binding;
        let tokens = bindingCache.get(key);
        if (!tokens) {
            tokens = [];
            for (const example of document.querySelectorAll(".hl.lean")) {
                if (example.dataset.leanContext == context) {
                    for (const tok of example.querySelectorAll(
                        '.token[data-binding="' + CSS.escape(binding) + '"]',
                    )) {
                        tokens.push(tok);
                    }
                }
            }
            bindingCache.set(key, tokens);
        }
        return tokens;
    }
    for (const container of document.querySelectorAll(".hl.lean")) {
        container.addEventListener("mouseover", (event) => {
            const c = event.target.closest(".token");
            if (!c || !c.dataset.binding || c.dataset.binding === "" || !container.contains(c))
                return;
            if (blockedByTactic(c)) return;
            const tokens = getBindingTokens(container.dataset.leanContext, c.dataset.binding);
            for (const tok of tokens) {
                tok.classList.add("binding-hl");
            }
            highlightedTokens = tokens;
        });
        container.addEventListener("mouseout", (event) => {
            const c = event.target.closest(".token");
            if (!c || !container.contains(c)) return;
            for (const tok of highlightedTokens) {
                tok.classList.remove("binding-hl");
            }
            highlightedTokens = [];
        });
    }
    // Add hovers
    // Pages may provide their own source of hover content as `window.versoLoadDocData`. Leaving
    // the page while the hover data loads aborts the fetch.
    const loadedDocData = await (
        window.versoLoadDocData
            ? window.versoLoadDocData()
            : fetch("-verso-docs.json").then((resp) => resp.json())
    ).catch((error) => {
        console.error("Failed to load hover data:", error);
        return null;
    });
    pending.abort();
    if (!loadedDocData) {
        document.removeEventListener("keydown", dismissHovers, true);
        return;
    }
    const versoDocData = loadedDocData;

    function hideParentTooltips(element) {
        let parent = element.parentElement;
        while (parent) {
            const tippyInstance = parent._tippy;
            if (tippyInstance) {
                tippyInstance.hide();
            }
            parent = parent.parentElement;
        }
    }

    function hideDescendantTooltips(element) {
        for (const ref of visibleTippies) {
            if (ref !== element && element.contains(ref)) {
                ref._tippy.hide();
            }
        }
    }

    // Renders the documentation for a hover ID from the doc table
    function docHoverContent(hoverId) {
        const info = document.createElement("span");
        info.className = "hover-info";
        info.style.display = "block";
        const data = versoDocData[hoverId];
        if (data) {
            /* Verso generated the HTML from the Markdown at site build time. */
            const parsed = new DOMParser().parseFromString(data, "text/html");
            info.append(...parsed.body.childNodes);
            if (typeof versoRenderMath === "function") versoRenderMath(info);
        } else {
            info.textContent = "Failed to load doc ID: " + hoverId;
        }
        return info;
    }

    let keyboardTip = null;
    let resumed = null;
    const defaultTippyProps = {
        /* DEBUG -- remove the space: * /
      onHide(any) { return false; },
      trigger: "click",
      // */
        /* theme: "lean", */
        maxWidth: "none",
        appendTo: () => document.body,
        interactive: true,
        delay: [100, null],
        /* ignoreAttributes: true, */
        followCursor: "initial",
        onTrigger(inst, event) {
            if (event.type === "focus") parked = false;
            dismissible.add(inst);
        },
        onUntrigger(inst) {
            if (!inst.state.isVisible) dismissible.delete(inst);
        },
        onShow(inst) {
            dismissible.delete(inst);
            if (keyboardTip || parked) return false;
            const ref = inst.reference;
            if (ref.className == "tactic") {
                const toggle = ref.querySelector(":scope > input.tactic-toggle");
                if (toggle && toggle.checked) {
                    return false;
                }
            } else if (ref.querySelector(".hover-info") || "versoHover" in ref.dataset) {
                if (blockedByTactic(ref)) {
                    return false;
                }
            } else {
                // Nothing to show here!
                return false;
            }
            // Show only the most specific hover under the pointer
            if (
                hoverTarget &&
                ref.contains(hoverTarget) &&
                innermostShowable(hoverTarget) !== ref
            ) {
                return false;
            }
            hideParentTooltips(ref);
            hideDescendantTooltips(ref);
            if (blockedByTippy(ref)) {
                return false;
            }
            dismissible.add(inst);
        },
        onHide(inst) {
            dismissible.delete(inst);
        },
        onDestroy(inst) {
            dismissible.delete(inst);
            if (resumed === inst) resumed = null;
        },
        onShown(inst) {
            visibleTippies.add(inst.reference);
        },
        onHidden(inst) {
            visibleTippies.delete(inst.reference);
            if (resumed === inst) {
                resumed = null;
                inst.setProps({ followCursor: defaultTippyProps.followCursor });
            }
        },
        content(tgt) {
            const content = document.createElement("span");
            if (tgt.className == "tactic") {
                const state = tgt.querySelector(":scope > .tactic-state").cloneNode(true);
                state.style.display = "block";
                content.appendChild(state);
                content.style.display = "block";
                content.className = "hl lean popup";
            } else {
                content.className = "hl lean";
                content.style.display = "block";
                content.style.maxHeight = "300px";
                content.style.overflowY = "auto";
                content.style.overflowX = "hidden";
                // Messages come from the inline hover-info; documentation comes from the doc
                // table. An element with both (a message span sharing a documented token's
                // extent) shows both in one tooltip.
                const hoverId = tgt.dataset.versoHover;
                const hoverInfo = tgt.querySelector(".hover-info");
                if (hoverInfo) {
                    content.appendChild(hoverInfo.cloneNode(true));
                }
                if (hoverId) {
                    // TODO stop doing an implicit conversion from string to number here
                    content.appendChild(docHoverContent(hoverId));
                }
                if (hoverInfo && hoverId) {
                    content.classList.add("mixed");
                }
                const extraLinks =
                    tgt.dataset["versoLinks"] || tgt.parentElement.dataset["versoLinks"];
                if (extraLinks) {
                    try {
                        const extras = JSON.parse(extraLinks);
                        const links = document.createElement("ul");
                        links.className = "extra-doc-links";
                        extras.forEach((l) => {
                            const li = document.createElement("li");
                            const a = document.createElement("a");
                            a.href = l["href"];
                            a.title = l.long;
                            a.textContent = l.short;
                            li.appendChild(a);
                            links.appendChild(li);
                        });
                        content.appendChild(links);
                    } catch (error) {
                        console.error(error);
                    }
                }
            }
            return content;
        },
    };

    document
        .querySelectorAll(
            ".hl.lean .const.token, .hl.lean .keyword.token, .hl.lean .literal.token, .hl.lean .option.token, .hl.lean .var.token, .hl.lean .typed.token, .hl.lean .level-var, .hl.lean .level-const, .hl.lean .level-op, .hl.lean .sort",
        )
        .forEach((element) => {
            element.setAttribute("data-tippy-theme", "lean");
        });
    document.querySelectorAll(".hl.lean .has-info.warning").forEach((element) => {
        element.setAttribute("data-tippy-theme", "warning message");
    });
    document.querySelectorAll(".hl.lean .has-info.information").forEach((element) => {
        element.setAttribute("data-tippy-theme", "info message");
    });
    document.querySelectorAll(".hl.lean .has-info.error").forEach((element) => {
        element.setAttribute("data-tippy-theme", "error message");
    });
    document.querySelectorAll(".hl.lean .tactic").forEach((element) => {
        element.setAttribute("data-tippy-theme", "tactic");
    });
    // Skip tokens inside closed tactics — they interfere with tactic tippys
    const closedTactics = new Set();
    document.querySelectorAll(".hl.lean .tactic").forEach((tactic) => {
        const toggle = tactic.querySelector(":scope > input.tactic-toggle");
        if (toggle && !toggle.checked) closedTactics.add(tactic);
    });
    function isInsideClosedTactic(el) {
        const tactic = el.closest(".tactic");
        return tactic && tactic !== el && closedTactics.has(tactic);
    }

    tippy(
        Array.from(document.querySelectorAll(tokenSelector)).filter(
            (el) => !isInsideClosedTactic(el),
        ),
        defaultTippyProps,
    );

    let active;
    if (trigger === "hover" && hoverTarget?.matches(":hover")) {
        active = innermostShowable(hoverTarget);
    } else if (trigger === "focus" && document.activeElement?.matches(tokenSelector)) {
        active = document.activeElement;
    }
    if (active && showsContent(active)) {
        // Without a trigger event Tippy has no cursor coordinates. Anchor this
        // show to the token, then resume normal cursor positioning on hide.
        resumed = active._tippy;
        resumed.setProps({ followCursor: false });
        resumed.show();
    }

    // Each code block or paragraph contributes one keyboard stop. Its links
    // retain their native Tab order. Read the rendered branch on demand.
    // Signatures can have separate narrow and wide copies, and proof states
    // can open and close.
    const blockSelector = "code.hl.lean.block, pre.hl.lean";
    const excluded = ".hover-info, .hover-container, .popup, [data-tippy-root]";

    function documented(el) {
        const id = el.dataset.versoHover;
        const hasDoc = Object.hasOwn(versoDocData, id) && versoDocData[id];
        return showsContent(el) && (hasDoc || el.matches(".has-info, .tactic"));
    }

    function available(el) {
        return documented(el) && !el.closest("[inert], [aria-hidden=true]") &&
            el.getClientRects().length && getComputedStyle(el).visibility === "visible";
    }

    function browse(block, candidates) {
        let index = 0;
        let term;
        let tip;
        const session = new AbortController();
        const options = { signal: session.signal };
        const previousDescription = block.getAttribute("aria-describedby");

        function close() {
            term?.classList.remove("verso-doc-current");
            if (previousDescription === null) block.removeAttribute("aria-describedby");
            else block.setAttribute("aria-describedby", previousDescription);
            // Removing a tooltip beneath a stationary pointer can fire a
            // mouseenter on another token. Wait for actual movement or focus.
            if (tip) parked = true;
            tip?.destroy();
            tip = null;
            keyboardTip = null;
        }
        function leave(event) {
            if (event.relatedTarget === block || tip?.popper.contains(event.relatedTarget)) return;
            close();
            session.abort();
        }

        function show(step) {
            const terms = candidates.filter(available);
            const position = terms.indexOf(term);
            if (position >= 0) index = position;
            if (!terms.length) return close();
            term?.classList.remove("verso-doc-current");
            index = (Math.min(index, terms.length - 1) + step + terms.length) % terms.length;
            term = terms[index];
            term.classList.add("verso-doc-current");
            term.scrollIntoView({ block: "nearest", inline: "nearest" });

            const content = document.createElement("div");
            const hint = document.createElement("div");
            hint.className = "verso-doc-hint";
            const body = term._tippy.props.content.cloneNode(true);
            const links = body.querySelectorAll("a[href]");
            links.forEach(a => a.tabIndex = -1);
            hint.textContent = `Lean docs ${index + 1} of ${terms.length} · ← → browse · Esc dismiss` +
                (links.length ? " · Enter for links" : "");
            content.append(hint, body);
            if (!tip) {
                for (const inst of dismissible) {
                    inst.clearDelayTimeouts();
                    inst.hide();
                }
                tip = tippy(block, {
                    trigger: "manual",
                    interactive: true,
                    duration: 0,
                    theme: "lean",
                    role: "group",
                    hideOnClick: false,
                    appendTo: block.closest("dialog") || document.body,
                    aria: { expanded: false, content: null },
                    getReferenceClientRect: () => term.getBoundingClientRect(),
                    content,
                });
                keyboardTip = tip;
                tip.popper.addEventListener("focusout", leave);
                tip.popper.addEventListener("keydown", handleKey);
                tip.popper.setAttribute("aria-live", "polite");
                tip.popper.setAttribute("aria-atomic", "true");
                block.setAttribute("aria-describedby",
                    [previousDescription, tip.popper.id].filter(Boolean).join(" "));
                tip.show();
            } else {
                tip.setContent(content);
            }
        }

        function handleKey(event) {
            if (event.isComposing || event.ctrlKey || event.metaKey) return;
            // The tooltip can be at the end of the document. At its boundary,
            // resume native tab navigation at the source block.
            if (event.key === "Tab" && event.target !== block && tip) {
                const links = tip.popper.querySelectorAll("a[href]");
                if (event.target === links[event.shiftKey ? 0 : links.length - 1]) {
                    block.focus({ preventScroll: true });
                    close();
                    if (event.shiftKey) event.preventDefault();
                }
                return;
            }
            if (event.altKey || event.shiftKey) return;
            if (event.key === "Escape" && tip) {
                if (event.target !== block) block.focus({ preventScroll: true });
                close();
            } else if (event.target !== block || !window.getSelection().isCollapsed) {
                return;
            } else if (event.key === "ArrowLeft" || event.key === "ArrowRight") {
                show(event.key === "ArrowLeft" ? -1 : 1);
            } else if (event.key === "Enter" && tip) {
                const links = tip.popper.querySelectorAll("a[href]");
                if (!links.length) return;
                links.forEach(a => a.removeAttribute("tabindex"));
                links[0].focus();
            } else {
                return;
            }
            event.preventDefault();
        }

        document.addEventListener("mousemove", trackPointer, options);
        block.addEventListener("blur", leave, options);
        block.addEventListener("keydown", handleKey, options);
        window.addEventListener("resize", () => {
            if (tip && document.activeElement === block) show(0);
        }, options);
        if (block.matches(":focus-visible")) show(0);
    }

    // Finish layout reads before changing the page's tab order.
    const blocks = [];
    for (const block of document.querySelectorAll(blockSelector)) {
        if (block.closest(excluded + ", a, [contenteditable]") || block.hasAttribute("tabindex"))
            continue;
        const candidates = Array.from(block.querySelectorAll(tokenSelector)).filter(el =>
            !el.closest(excluded) && el.closest(blockSelector) === block);
        if (!candidates.some(documented)) continue;
        if (block.getClientRects().length && !candidates.some(available)) continue;
        blocks.push({ block, candidates });
    }
    for (const { block, candidates } of blocks) {
        block.classList.add("verso-doc-block");
        block.tabIndex = 0;
        block.addEventListener("focus", () => {
            if (!keyboardTip) browse(block, candidates);
        });
    }

    // Group inline snippets by paragraph, including snippets inside emphasis
    // and links. Do not take over author-managed controls or visual copies.
    const prose = new Map();
    const skipInline = [
        excluded, blockSelector, "[hidden]", "[inert]", "[aria-hidden=true]",
        "[aria-readonly=true]", "[contenteditable]", "button", "label",
        "select", "textarea", '[role="img"]', '[role="textbox"]',
    ].join(", ");
    for (const code of document.querySelectorAll("p code.hl.lean.inline")) {
        const block = code.closest("p");
        if (block.matches("[tabindex], [role]") || block.closest("a") ||
            code.closest(skipInline)) continue;
        for (const el of code.querySelectorAll(tokenSelector)) {
            const managed = el.closest("[tabindex]");
            if (managed && block.contains(managed)) continue;
            if (el.closest(skipInline) || !documented(el)) continue;
            if (!prose.has(block)) prose.set(block, []);
            prose.get(block).push(el);
        }
    }
    function startReading(event) {
        const p = event.currentTarget;
        if (!keyboardTip) browse(p, prose.get(p));
    }

    // A paragraph can contain documentation only in its narrow layout.
    // Also reevaluate when a disclosure reveals or hides its contents.
    function refreshProse() {
        const changes = [];
        for (const [p, candidates] of prose) {
            const enabled = p.classList.contains("verso-doc-block");
            if (!enabled && p.hasAttribute("tabindex")) continue;
            if (enabled !== candidates.some(available)) changes.push([p, !enabled]);
        }
        for (const [p, enable] of changes) {
            p.classList.toggle("verso-doc-block", enable);
            if (enable) {
                p.tabIndex = 0;
                p.addEventListener("focus", startReading);
            } else {
                p.removeAttribute("tabindex");
                p.removeEventListener("focus", startReading);
            }
        }
    }
    if (prose.size) {
        refreshProse();
        window.addEventListener("resize", refreshProse);
        document.addEventListener("toggle", refreshProse, true);
    }

    // Create/destroy token tippys when tactic checkbox toggles
    const tacticTippySelector =
        ".const.token, .keyword.token, .literal.token, .option.token, .var.token, .typed.token, .has-info, .level-var, .level-const, .level-op, .sort";
    document.querySelectorAll(".hl.lean .tactic").forEach((tactic) => {
        const toggle = tactic.querySelector(":scope > input.tactic-toggle");
        if (toggle)
            toggle.addEventListener("change", () => {
                parked = false;
                if (toggle.checked) {
                    closedTactics.delete(tactic);
                    tactic.querySelectorAll(tacticTippySelector).forEach((el) => {
                        if (!el._tippy) {
                            tippy(el, defaultTippyProps);
                        }
                    });
                } else {
                    closedTactics.add(tactic);
                    tactic.querySelectorAll(tacticTippySelector).forEach((el) => {
                        if (el._tippy) el._tippy.destroy();
                    });
                }
                // The toggle changes which element's tooltip belongs to the pointer's position,
                // but the pointer stays put, so no hover event announces the change. Show the
                // right tooltip once the click that flipped the toggle has hidden the old one.
                setTimeout(() => {
                    if (hoverTarget && hoverTarget.isConnected) {
                        const showable = innermostShowable(hoverTarget);
                        if (showable && showable._tippy) showable._tippy.show();
                    }
                }, 0);
            });
    });
})();
