/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ProvabilityLogic

/-! Löb's scheme on all frames with at most three worlds, computed from the truth definition. -/

namespace ProvabilityLogicTest.ExhaustiveFrames

open ProvabilityLogic ModalLogic Formula

/-- The frame given by a relation with values in `Bool`. -/
def frameOf {n : ℕ} (r : Fin n → Fin n → Bool) : Frame (Fin n) := ⟨fun w v => r w v = true⟩

instance {n : ℕ} (r : Fin n → Fin n → Bool) : DecidableRel (frameOf r).access :=
  fun w v => inferInstanceAs (Decidable (r w v = true))

/-- On all 16 frames with two worlds, Löb's scheme is valid exactly when the frame is transitive and
irreflexive. The validity is computed from the truth definition, without the correspondence
theorem. -/
example : ∀ r : Fin 2 → Fin 2 → Bool, Valid (frameOf r) (loeb (.atom ())) ↔
    (∀ w v u, r w v → r v u → r w u) ∧ ∀ w, r w w = false := by
  decide +kernel

/-- The relation on `Fin n` whose graph is given by the bits of a number. -/
def rel (n code : ℕ) (w v : Fin n) : Bool := code.testBit (w.val * n + v.val)

/-- The same for all 512 frames with three worlds. -/
example : ((List.range 512).all fun c =>
    decide (Valid (frameOf (rel 3 c)) (loeb (.atom ()))) ==
      decide ((∀ w v u, rel 3 c w v → rel 3 c v u → rel 3 c w u) ∧ ∀ w, rel 3 c w w = false)) =
    true := by
  decide +kernel

end ProvabilityLogicTest.ExhaustiveFrames
