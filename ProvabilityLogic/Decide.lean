/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ProvabilityLogic.Frame
public import Mathlib.Data.Fintype.Pi

/-!
# Deciding truth and validity in finite frames

If a frame has finitely many worlds, and accessibility and the valuation are decidable, truth of a
formula at a world is decidable. If there are also finitely many atoms, validity on the frame is
decidable, by running through all valuations. This is meant for testing small frames.

## Main statements

* `ProvabilityLogic.decidableHolds`: truth at a world.
* `ProvabilityLogic.valid_iff_forall_bool`, `ProvabilityLogic.decidableValid`: validity on a frame.
-/

@[expose] public section

universe u v

namespace ProvabilityLogic

open ModalLogic

variable {World : Type u} {Atom : Type v}

/-- Truth at a world of a finite model is decidable. -/
instance decidableHolds [Fintype World] (F : Frame World) (V : Valuation World Atom)
    [DecidableRel F.access] [∀ w a, Decidable (V w a)] :
    ∀ (w : World) (φ : Formula Atom), Decidable (Holds F V w φ)
  | w, .atom a => inferInstanceAs (Decidable (V w a))
  | _, .falsum => inferInstanceAs (Decidable False)
  | w, .imp φ ψ =>
    have := decidableHolds F V w φ
    have := decidableHolds F V w ψ
    inferInstanceAs (Decidable (Holds F V w φ → Holds F V w ψ))
  | w, .box φ =>
    have := fun v => decidableHolds F V v φ
    inferInstanceAs (Decidable (∀ v, F.access w v → Holds F V v φ))
  | w, .diamond φ =>
    have := fun v => decidableHolds F V v φ
    inferInstanceAs (Decidable (∃ v, F.access w v ∧ Holds F V v φ))

/-- For validity it is enough to consider valuations with values in `Bool`. -/
theorem valid_iff_forall_bool {F : Frame World} {φ : Formula Atom} :
    Valid F φ ↔ ∀ (V : World → Atom → Bool) (w : World), Holds F (fun w a => V w a = true) w φ := by
  classical
  refine ⟨fun h V w => h _ w, fun h V w => ?_⟩
  simpa using h (fun w a => decide (V w a)) w

/-- Validity on a finite frame, for finitely many atoms, is decidable. -/
instance decidableValid [Fintype World] [DecidableEq World] [Fintype Atom] [DecidableEq Atom]
    (F : Frame World) [DecidableRel F.access] (φ : Formula Atom) : Decidable (Valid F φ) :=
  decidable_of_iff _ valid_iff_forall_bool.symm

end ProvabilityLogic
