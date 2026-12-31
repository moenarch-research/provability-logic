/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Correspondence
public import Mathlib.Order.WellFounded
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Data.Fintype.Order

/-!
# Löb's scheme and its frames

Löb's scheme is `□(□φ → φ) → □φ`. It is valid on a frame exactly when the frame is transitive and
conversely well-founded, that is, when accessibility has no infinite ascending chain. No finiteness
is needed. Such frames are called GL frames here, after Gödel and Löb.

Converse well-foundedness is not first-order definable, so this correspondence lies outside the
Lemmon–Scott schemes of `ModalLogic.Correspondence`.

## Main definitions

* `ProvabilityLogic.loeb`: Löb's scheme.
* `ProvabilityLogic.ConverselyWellFounded`, `ProvabilityLogic.IsGL`: the frame conditions.

## Main statements

* `ProvabilityLogic.isGL_iff_valid_loeb`: the correspondence, for one atom.
* `ProvabilityLogic.converselyWellFounded_iff_no_ascending`: no infinite ascending chain.
* `ProvabilityLogic.IsGL.not_access_self`, `ProvabilityLogic.IsGL.not_serial`: GL frames are
  irreflexive, and in a nonempty one some world sees nothing.
* `ProvabilityLogic.isGL_iff_of_finite`: a finite frame is a GL frame exactly when it is
  transitive and irreflexive.
* `ProvabilityLogic.fixedPoint_unique`: in GL frames a definition `p ↔ φ(p)`, with `p` only under
  modalities in `φ`, fixes `p`.

## References

* G. Boolos, *The Logic of Provability*, 1993
* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001
* C. Bernardi, *The uniqueness of the fixed-point in every diagonalizable algebra*, Studia Logica
  35, 1976
-/

@[expose] public section

universe u v

namespace ProvabilityLogic

open ModalLogic Formula

variable {World : Type u} {Atom : Type v}

/-- Löb's scheme `□(□φ → φ) → □φ`. -/
def loeb (φ : Formula Atom) : Formula Atom :=
  .imp (.box (.imp (.box φ) φ)) (.box φ)

/-- Accessibility has no infinite ascending chain. In the form used here: the converse of
accessibility is well-founded. -/
def ConverselyWellFounded (F : Frame World) : Prop :=
  WellFounded fun v w => F.access w v

/-- GL frames: transitive and conversely well-founded. -/
structure IsGL (F : Frame World) : Prop where
  /-- Accessibility is transitive. -/
  transitive : F.Transitive
  /-- Accessibility is conversely well-founded. -/
  converselyWellFounded : ConverselyWellFounded F

/-- No world sees itself. -/
def Irreflexive (F : Frame World) : Prop :=
  ∀ w, ¬ F.access w w

variable {F : Frame World}

/-- Löb's scheme is valid on GL frames. -/
theorem IsGL.valid_loeb (h : IsGL F) (φ : Formula Atom) : Valid F (loeb φ) := by
  intro V w hw v
  induction v using h.converselyWellFounded.induction with
  | h v ih => exact fun hwv => hw v hwv fun u hvu => ih u hvu (h.transitive w v u hwv hvu)

/-- **Correspondence for Löb's scheme.** A frame validates `□(□p → p) → □p` if and only if it is
transitive and conversely well-founded. -/
theorem isGL_iff_valid_loeb (F : Frame World) : IsGL F ↔ Valid F (loeb (.atom ())) := by
  refine ⟨fun h => h.valid_loeb _, fun h => ⟨fun w v u hwv hvu => ?_, ⟨fun w => ?_⟩⟩⟩
  · -- `p` is false exactly at `v` and `u`.
    by_contra hwu
    refine h (fun x _ => x ≠ v ∧ x ≠ u) w (fun x hwx hx => ⟨?_, ?_⟩) v hwv |>.1 rfl
    · rintro rfl
      exact (hx u hvu).2 rfl
    · rintro rfl
      exact hwu hwx
  · -- `p` is true exactly at the worlds that start no infinite chain.
    exact .intro w fun v hwv => h (fun x _ => Acc (fun v w => F.access w v) x) w
      (fun x _ hx => .intro x fun y hxy => hx y hxy) v hwv

/-- A frame is conversely well-founded if and only if it has no infinite ascending chain. -/
theorem converselyWellFounded_iff_no_ascending :
    ConverselyWellFounded F ↔ ¬ ∃ s : ℕ → World, ∀ n, F.access (s n) (s (n + 1)) := by
  rw [ConverselyWellFounded, wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype]
  simp

/-- Conversely well-founded frames are irreflexive. -/
theorem ConverselyWellFounded.not_access_self (h : ConverselyWellFounded F) : Irreflexive F :=
  fun w hw => h.irrefl.irrefl w hw

/-- GL frames are irreflexive. -/
theorem IsGL.not_access_self (h : IsGL F) : Irreflexive F :=
  h.converselyWellFounded.not_access_self

/-- Every nonempty set of worlds of a conversely well-founded frame has a member that sees no
other member. -/
theorem ConverselyWellFounded.exists_last (h : ConverselyWellFounded F) {P : World → Prop}
    (hP : ∃ w, P w) : ∃ w, P w ∧ ∀ v, F.access w v → ¬ P v :=
  let ⟨w, hw, hmin⟩ := h.has_min {w | P w} hP
  ⟨w, hw, fun v hwv hv => hmin v hv hwv⟩

/-- In a nonempty GL frame some world sees nothing, so seriality fails. -/
theorem IsGL.not_serial [Nonempty World] (h : IsGL F) : ¬ F.Serial := fun hs =>
  let ⟨w, _, hw⟩ := h.converselyWellFounded.exists_last (P := fun _ => True)
    ⟨Classical.arbitrary World, trivial⟩
  let ⟨v, hwv⟩ := hs w
  hw v hwv trivial

/-- In a nonempty GL frame the reflection scheme `□p → p` is not valid. -/
theorem IsGL.not_valid_axiomT [Nonempty World] (h : IsGL F) :
    ¬ Valid F (.imp (.box (.atom ())) (.atom ())) := fun hT =>
  h.not_access_self (Classical.arbitrary World) ((F.reflexive_iff_valid_axiomT.mpr hT) _)

/-- A transitive irreflexive frame with finitely many worlds is a GL frame. -/
theorem isGL_of_finite [Finite World] (ht : F.Transitive) (hi : Irreflexive F) : IsGL F :=
  have : IsTrans World fun v w => F.access w v := ⟨fun a b c hab hbc => ht c b a hbc hab⟩
  have : Std.Irrefl fun v w => F.access w v := ⟨hi⟩
  ⟨ht, Finite.wellFounded_of_trans_of_irrefl _⟩

/-- For finitely many worlds, GL frames are the transitive irreflexive frames. -/
theorem isGL_iff_of_finite [Finite World] : IsGL F ↔ F.Transitive ∧ Irreflexive F :=
  ⟨fun h => ⟨h.transitive, h.not_access_self⟩, fun h => isGL_of_finite h.1 h.2⟩

/-! ### Uniqueness of fixed points -/

/-- `Modalized p φ`: in `φ` the atom `p` occurs only under modalities. -/
def Modalized (p : Atom) : Formula Atom → Prop
  | .atom a => a ≠ p
  | .falsum => True
  | .imp φ ψ => Modalized p φ ∧ Modalized p ψ
  | .box _ => True
  | .diamond _ => True

/-- On a transitive frame, truth at `w` depends only on the valuation at `w` and at the worlds
that `w` sees. -/
theorem holds_congr_of_transitive (ht : F.Transitive) {V V' : Valuation World Atom}
    (φ : Formula Atom) {w : World} (hw : ∀ a, V w a ↔ V' w a)
    (hs : ∀ v, F.access w v → ∀ a, V v a ↔ V' v a) : Holds F V w φ ↔ Holds F V' w φ := by
  induction φ generalizing w with
  | atom a => exact hw a
  | falsum => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hw hs) (ihψ hw hs)
  | box φ ih =>
    exact forall₂_congr fun v hwv => ih (hs v hwv) fun u hvu => hs u (ht w v u hwv hvu)
  | diamond φ ih =>
    exact exists_congr fun v => and_congr_right fun hwv =>
      ih (hs v hwv) fun u hvu => hs u (ht w v u hwv hvu)

/-- **Uniqueness of fixed points**, semantically. Suppose that `p` occurs in `φ` only under
modalities. If two valuations on a GL frame agree on all other atoms, and both make `p ↔ φ` true
everywhere, then they agree on `p` as well. Bernardi (1976) proves uniqueness for diagonalizable
algebras. -/
theorem fixedPoint_unique (hF : IsGL F) {p : Atom} {φ : Formula Atom} (hφ : Modalized p φ)
    {V V' : Valuation World Atom} (hother : ∀ w a, a ≠ p → (V w a ↔ V' w a))
    (hV : ∀ w, V w p ↔ Holds F V w φ) (hV' : ∀ w, V' w p ↔ Holds F V' w φ) (w : World) :
    V w p ↔ V' w p := by
  induction w using hF.converselyWellFounded.induction with
  | h w ih =>
    have hall : ∀ v, F.access w v → ∀ a, V v a ↔ V' v a := fun v hwv a => by
      by_cases ha : a = p
      · exact ha ▸ ih v hwv
      · exact hother v a ha
    rw [hV, hV']
    clear hV hV'
    induction φ with
    | atom a => exact hother w a hφ
    | falsum => rfl
    | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1) (ihψ hφ.2)
    | box φ =>
      exact forall₂_congr fun v hwv => holds_congr_of_transitive hF.transitive φ
        (hall v hwv) fun u hvu => hall u (hF.transitive w v u hwv hvu)
    | diamond φ =>
      exact exists_congr fun v => and_congr_right fun hwv =>
        holds_congr_of_transitive hF.transitive φ
          (hall v hwv) fun u hvu => hall u (hF.transitive w v u hwv hvu)

end ProvabilityLogic
