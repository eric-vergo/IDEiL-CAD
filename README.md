# IDEiL-CAD

Make a solid with the **Part** menu or write it in Lean 4. Both ways edit the same `.lean` file.
Each feature has a row in the file. Click a face to find the step that made it.
Change the step to update the model.

**Prototype for Apple silicon Macs running macOS 26 or later.** Build the app from source.
There is no binary download. File formats and interfaces can change.

[Build the app](#build-the-app) · [Make a block](#make-a-block) ·
[Read a measurement](#read-a-measurement) · [Inspect the proofs](#inspect-the-proofs) ·
[Change the code](#change-the-code) · [Manual](https://eric-vergo.github.io/IDEiL-CAD/)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="manual/static/shots/cad-first-dark.png">
  <img alt="A block with a hole and a chamfer beside the Lean file that defines it"
       src="manual/static/shots/cad-first-light.png">
</picture>

## Build the app

You need Git, Python 3, Xcode or its command line tools, and a macOS 26 SDK.
The SDK contains the system libraries for the build. Xcode 27 alone lacks a compatible SDK.
The [build notes](docs/design/mac-bundle.md) explain how the build selects one.

In Terminal, clone the repository. Read [bootstrap.sh](scripts/bootstrap.sh) before running it.
The option below installs the Lean toolchain manager (elan) if needed and Lean 4.36.0.
It leaves your default toolchain unchanged.

```sh
git clone https://github.com/eric-vergo/IDEiL-CAD.git
cd IDEiL-CAD
bash scripts/bootstrap.sh --toolchain-only
```

If elan was newly installed, open a new Terminal window and return to the cloned folder.
Run the following commands there. Lake, Lean's build tool, downloads the pinned packages.
The second command gets the package history that the app build checks.

```sh
lake build
bash scripts/fetch-packages.sh
bash scripts/bundle-app.sh --no-docs --no-generator
```

Open `dist/IDEiL-CAD.app` in Finder. Read the [online manual](https://eric-vergo.github.io/IDEiL-CAD/)
in a browser. In this build **Help ▸ Documentation** says that no manual was found.
The blueprint site generator is also omitted. For both, see
[Build with documentation](#build-with-documentation).

## Make a block

1. Create an empty folder for your own parts. Choose **Open Folder…** on the Welcome page.
   Select that folder. Only trust a folder whose contents and authors you trust.
   Checking a Lean file can run code from the folder and its dependencies.
2. Choose **File ▸ New Part…**. Accept the proposed name with **Enter**.
   The app saves a new file and opens the CAD layout. You can start without a Lean project.
3. Choose **Part ▸ Block…**. Leave **Low corner** at `0, 0, 0`.
   Set the three **High corner** coordinates to `40`, `30` and `10`.
4. Check the preview. Choose **OK**. Wait for the block and its row to appear.
   Choose **File ▸ Save**. The saved file contains the instructions to make the part.
5. Find the **#cad** row. This command reports measurements. The volume of this block is
   40 × 30 × 10 = **12,000 cubic units**. If the row shortens the value, hover over it for details.

To see the same block in Lean, open its feature row. The two corners are the arguments of
`block`. The [plate tutorial](https://eric-vergo.github.io/IDEiL-CAD/User-Guide/Computer-Aided-Design/#cad-first)
uses a cylinder of **radius 6** to cut a hole. For the same size in **Part ▸ Hole…**, use
**Diameter 12**.

If a feature says **refused**, read its reason. The picture can show the last step that worked.
A dim picture can still show the previous version. Wait for the current result before measuring
or exporting. See [Known limits](https://eric-vergo.github.io/IDEiL-CAD/User-Guide/Known-Limits-of-the-CAD-Workspace/).

## Read a measurement

A feature row tells you what the modeling engine built. **built, rounded** means the shape carries
rounded data. The **#cad** row labels each measurement separately. The picture is always approximate.

For example, `12.5664 ± 0.0005` gives the interval from 12.5659 to 12.5669.
Read the words beside it before using either endpoint.

| Label | What you can conclude |
|---|---|
| **guaranteed** | A Lean theorem covers the volume calculation. The interval encloses the volume of the model as specified. Keep any qualification about rounded inputs or the places joined in a loft. The interval gives no manufacturing tolerance. |
| **computed bounds, not proved** | Treat the interval as a calculation. The proof may exclude this loft. For a sum of bodies, the calculation that checks for overlap has no proof. Read the individual rows. |
| **computed bounds, being confirmed** | Wait for the check to finish. |
| **computed bounds, not confirmed** | The app could not confirm the model or the measuring program for this result. Read the warning. |
| **exact, not proved** | The formula comes from exact arithmetic. A separate program measures the model. This label gives no proof of the result. A decimal beside the formula is rounded. |
| **approximate** | The value has no stated error bound. Check for a separate volume interval. |

Two labels can both be right. A volume formula can be **exact, not proved** while its interval is
**guaranteed**. The guarantee applies only to the interval. It depends on Lean, the compiler,
the libraries, the code that carries and prints the result, and the computer. It cannot tell
whether you modeled the right part. Code in a file can also print these words itself.

Read [The Words Beside a Number](https://eric-vergo.github.io/IDEiL-CAD/User-Guide/Computer-Aided-Design/#cad-numbers)
for examples and reasons a result can be missing.

## Share a part

**Before either export**, save your work and wait for all bodies to appear.
An edit before the files are written stops the export, and the app says so. An edit during the writing
is too late. The files then show the part before that edit, and the app says this too.
If the list of bodies changed while the form was open, **OK** exports nothing. The form then says
what changed. Check your choice and choose **OK** again.
Check the output in the receiving program, including the body count and dimensions.

- To keep the features editable, share the Lean file and any files it imports.
- To exchange geometry, choose **File ▸ Export STEP…** with the solid in view. Choose **OK**
  to prepare the files. Review the names and the result of reading each file back.
  **Checked** means the comparison passed within the stated distance in millimeters.
  **Not checked** means some questions remain open. Read the details before you choose
  **Write** or **Replace**. The volume guarantee does not extend to the exported geometry.
- For a slicer, choose **File ▸ Export for Printing…**.
  [3MF and STL](https://eric-vergo.github.io/IDEiL-CAD/User-Guide/Computer-Aided-Design/#cad-print)
  both use triangles.

**Dragging a sketch point** changes numbers in the file. One undo takes back the whole drag.
**Esc** during the drag puts the point back. Your earlier edits stay.

Try [sketches, lofts and more parts](samples/) or
[edit features with forms](https://eric-vergo.github.io/IDEiL-CAD/User-Guide/Computer-Aided-Design/#cad-features).
The terminal editor `ideil` shows measurements. The 3D view requires the app.

## Inspect the proofs

- **A particular set.** With the separate [space package](docs/design/space-package.md),
  `#cad` can show a Mathlib set. **Proved** refers to the displayed theorem that the set equals
  a solid or lies between two solids. Check the statement. Measurements have their own labels.
  **Claimed, not proved** gives the reason the check did not establish the claim.
- **A particular part.** Start with [a cube cut by a ball](space/Gallery/CornerCut.lean) and
  [Workspace is R³](https://eric-vergo.github.io/IDEiL-CAD/Workspace-is-R___3/).
  The solid is the closure of the interior of the point set. Read the hypotheses of each theorem.
  The app does not include Mathlib, LeanCert or the proof packages.
- **An interval.** The [measurement code](cadview/CadView/Cad/MeasureData.lean) calls
  `Solid.volumeWithinUntil`. In the pinned leancad checkout, which the root build makes, read
  `.lake/packages/leancad/proofs/Proofs/Tight.lean` for `Solid.volumeWithinUntil_spec` and
  `Tight.Answer.shown_spec`. For a loft on its own, see `Loft.stated_spec` in
  `.lake/packages/leancad/proofs/Proofs/LoftStated.lean`.
  [CAD Inside IDEiL](https://eric-vergo.github.io/IDEiL-CAD/Architecture/CAD-Inside-IDEiL/)
  explains how the program chooses a label.
- **The editor.** [Editor marks](docs/proved/MARKS.md) describe checks of your Lean declarations.
  A tick on a theorem concerns its Lean statement. A human must decide whether that statement
  captures the design intent. The following counts cover [editor proofs](proofs/) only.

<details>
<summary>Which editor functions do the theorems mention?</summary>

<!-- Theorem counts: written by `lake exe ideil-reach counts --update`; the gate checks them -->
- There are 416 theorems: the public theorems of `proofs/` that the manual's chapter lists,
  one row each in `manual/proved-subjects.tsv`, which `bash scripts/proofs-check.sh --update`
  writes (the lemmas the proofs share and private lemmas are checked the same way and are not
  counted). "Proved" here means only this: `bash scripts/proofs-check.sh`, described below,
  passes on the commit in question; the gate runs that check every time. The theorems fall into
  three groups, by the definitions their statements mention:
  - 348 are about functions a shipped program runs (the text buffer's edits, undo, the
    wheel's bookkeeping, the parsing of a `lean-toolchain` file, the buttons the Library offers,
    and more): the statement mentions a definition that the code of the terminal program, the app
    or the engine refers to, and every other IDEiL definition it mentions is one written only to
    state the property (named, with its reason, in `specificationDefs` of
    `LeanTests/Reach/Allow.lean`). The gate checks this against the compiled Lean environments of
    those programs' root modules (`lake exe ideil-reach check`). It is a fact about references in
    that compiled code, not about which branches run.
  - 53 are about an IDEiL definition that no shipped program refers to: for example a fold
    written in `proofs/`, a stated invariant of the GUI's drawing (`balanced`, `Valid`) that no
    program computes, or a Lean decoder of the GUI's frame bytes that only the tests run.
    `theoremsNotRun` in the same file names each of them with the reason it is kept.
  - 15 mention no definition counted by `ProofsCheck.subjectsOf`. These statements can use
    Lean's own operations or types, or definitions from modules such as `CadView` that the
    scan omits.
<!-- End of the theorem counts. -->

`bash scripts/proofs-check.sh` builds the editor proofs, checks their export with con-leche and
checks their axioms. The editor as a whole has no correctness proof. The [security notes](docs/SECURITY.md)
distinguish tested behavior from theorems.

</details>

## Change the code

Start with [Where to Make a Change](https://eric-vergo.github.io/IDEiL-CAD/Architecture/CAD-Inside-IDEiL/#arch-cad-change).

| Change | Start here |
|---|---|
| A form or a feature | [Operation table](Ideil/Core/CadOps.lean), [generated edits](cadview/CadView/Cad/Write.lean), [form tests](LeanTests/FeatureForms.lean) |
| A measurement or its label | [Measurement design](docs/design/cad-measurement.md), [report](cadview/CadView/Cad/Report.lean), [several bodies](cadview/CadView/Cad/SeveralReport.lean) |
| The modeling engine | [Pinned fork and revision](cadview/lakefile.toml), then `.lake/packages/leancad/docs/index.md` after the root build. Use a separate checkout to change the kernel. |
| Sketches | [Sketcher](sketch/), [checker proofs](sketch-proofs/) |
| The editor and the app | [Editor](Ideil/), [GUI](IdeilGui/), [native code](c/), [style](docs/STYLE.md) |

For the editor test builds, run `lake build` and `lake build ideil-gui`.
The product disables test hooks. See [features and tests](docs/FEATURES.md) and
[GUI tests](docs/QA-GUI.md) to select a suite.

The full [bootstrap script](scripts/bootstrap.sh) also installs test dependencies.
[Local QA](scripts/qa.sh) needs Python 3.12, pexpect, pyte and GNU timeout.
Its `--quick` option skips a terminal stress test. Both forms also check the proof packages, which have
separate prerequisites.
Read [the setup for shared dependencies](scripts/sketch-proofs.sh) before running
[space checks](scripts/space.sh) or sketch proof checks.

### Build with documentation

After the package fetch above, run these commands from the repository root.
They build the manual and the site generator. Both can download missing packages.
`--no-books` leaves out the offline Lean Language Reference.

```sh
bash scripts/docs-build.sh
bash scripts/generator-build.sh --fetch
bash scripts/bundle-app.sh --no-books
```

## Security and license

Report suspected vulnerabilities privately as described in [SECURITY.md](SECURITY.md).

IDEiL-CAD is a fork of IDEiL, the Lean editor. It uses Rouan van der Ende's leancad under the
Apache 2.0 option. See the [Apache 2.0 license](LICENSE), [third-party notices](docs/THIRD-PARTY.md)
and [license texts](vendor/licenses/).

Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI) and Codex (OpenAI).
