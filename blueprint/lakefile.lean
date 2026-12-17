import Lake
open Lake DSL

-- Verso Blueprint's v4.33.0 release line, and the Verso it pins: upstream
-- v4.33.0 plus one fix (split-page section anchors), commit 36664a0.
require verso from git "https://github.com/leanprover/verso"@"36664a0ebe032ef3f9e72a8ed0d7be9b14af17d2"
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"2d1956e051c672f7c70edcb88dd08a00b5908122"
-- The SubVerso that Verso Blueprint's v4.33.0 line pins (tag verso-v4.33.0),
-- stated directly so that the older one inherited through the formalization's
-- dependencies does not win.
require subverso from git "https://github.com/leanprover/subverso"@"verso-v4.33.0"

-- The formalization, by path (it requires RawLeans by git tag).
-- Listed last so that its pins (Mathlib's proofwidgets and plausible) win
-- where they differ from Verso Blueprint's.
require TvkfCdc2026 from ".."

package CDCBlueprint where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib CDCBlueprint where
