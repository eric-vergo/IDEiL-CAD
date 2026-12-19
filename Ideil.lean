/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.Version
import Ideil.Core.AppIdentity
import Ideil.Lang.Lex
import Ideil.Lang.LeanTokens
import Ideil.Lang.AbbrevTable
import Ideil.Edit.Abbrev
import Ideil.UI.App
import Ideil.UI.Scene
import Ideil.UI.Paint.Pairs
import Ideil.UI.Draw.Frame
import Ideil.Engine
import Ideil.Engine.Embedded.Requests
import Ideil.Engine.Embedded.Goals
import Ideil.Engine.Embedded.GoTo
import Ideil.Engine.Embedded.Tokens
import Ideil.Engine.Embedded.Completion
import Ideil.Engine.Embedded.Status
import Ideil.UI.EngineBridge
import Ideil.Kernel.Verify
import Ideil.Rt.IO
import Ideil.Rt.Sysroot
import Ideil.Rt.Signal
import Ideil.Rt.Pty
import Ideil.Rt.Qos
import Ideil.Term.Encode
import Ideil.Rt.Interp
import Ideil.Project.Workspace
import Ideil.Project.Setup
import Ideil.Project.Build
import Ideil.Project.Engines
import Ideil.Project.BookLinks
import Ideil.Engine.SrcPath

/-!
# IDEiL library root

The root of the `Ideil` library. An import of `Ideil` brings in the modules that the executables
and tests build on:

* the text core and lexers;
* the editing operations;
* the UI shell loop and engine bridge;
* the engines and kernel checks;
* the runtime layer (I/O, pty, the IR interpreter);
* the project services (workspaces, setup, builds, engine creation).
-/
