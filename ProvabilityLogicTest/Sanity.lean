/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ProvabilityLogic

/-! Each definition holds in one case and fails in another, and the hypotheses of the main
theorems can be satisfied together. -/

namespace ProvabilityLogicTest.Sanity

open ProvabilityLogic ModalLogic Formula

/-- The formula `p` over one atom. -/
abbrev p : Formula Unit := .atom ()

/-! ### Frames -/

example : IsGL deadEnd ∧ IsGL twoStep := ⟨isGL_deadEnd, isGL_twoStep⟩

/-- A world that sees itself. -/
def loop : Frame Unit := ⟨fun _ _ => True⟩

example : loop.Transitive ∧ ¬ ConverselyWellFounded loop ∧ ¬ IsGL loop :=
  ⟨fun _ _ _ _ _ => trivial, fun h => h.not_access_self () trivial,
    fun h => h.not_access_self () trivial⟩

/-- On the reflexive point, K, 4 and T are valid and Löb's scheme is not. -/
example : Valid loop (.imp (.box p) (.box (.box p))) ∧ Valid loop (.imp (.box p) p) ∧
    ¬ Valid loop (loeb p) :=
  ⟨fun _ _ h _ _ => h, fun _ _ h => h () trivial,
    fun h => ((isGL_iff_valid_loeb loop).mpr h).not_access_self () trivial⟩

/-- The empty frame is a GL frame and is serial, so the theorem on seriality needs a world. -/
example : IsGL (⟨fun _ _ => False⟩ : Frame Empty) ∧ (⟨fun _ _ => False⟩ : Frame Empty).Serial :=
  ⟨⟨fun w => w.elim, ⟨fun w => w.elim⟩⟩, fun w => w.elim⟩

/-! ### Tautologies -/

example : Tautology (.imp p p) := fun _ hv => (hv.imp_iff _ _).mpr id

/-- The truth value of a formula when all atoms, boxes and diamonds are false. -/
def allFalse : Formula Unit → Prop
  | .imp φ ψ => allFalse φ → allFalse ψ
  | _ => False

/-- `□p → □p` is an instance of a tautology, but `□(p → p)` is not: necessitation is needed. -/
example : Tautology (.imp (.box p) (.box p)) ∧ ¬ Tautology (.box (.imp p p)) ∧
    Proves (.box (.imp p p)) := by
  refine ⟨fun _ hv => (hv.imp_iff _ _).mpr id, fun h => ?_,
    .nec (.taut fun _ hv => (hv.imp_iff _ _).mpr id)⟩
  exact h allFalse ⟨id, fun _ _ => Iff.rfl⟩

/-! ### Modalized -/

example : Modalized () (neg (.box p)) ∧ ¬ Modalized () (.imp (.box p) p) :=
  ⟨⟨trivial, trivial⟩, fun h => h.2 rfl⟩

/-- Without the restriction, fixed points are not unique: `p ↔ p` has all valuations as
solutions. -/
example : ∃ V V' : Valuation Unit Unit, (∀ w, V w () ↔ Holds deadEnd V w p) ∧
    (∀ w, V' w () ↔ Holds deadEnd V' w p) ∧ ¬ (V () () ↔ V' () ()) :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ => Iff.rfl, fun _ => Iff.rfl, by simp⟩

/-! ### Theories -/

/-- The hypotheses of Löb's theorem and of the incompleteness theorems hold for two theories. -/
example : (glTheory Unit).HBL .box ∧ (glTheory Unit).HasLoebSentences .box ∧
    (glTheory Unit).Consistent :=
  ⟨hbl_glTheory, hasLoebSentences_glTheory, consistent_glTheory⟩

example : stageTheory.HBL stageBox ∧ stageTheory.DiagonalLemma stageLocal ∧
    stageTheory.HasLoebSentences stageBox ∧ stageTheory.Consistent :=
  ⟨hbl_stageTheory, diagonalLemma_stageTheory, hasLoebSentences_stageTheory, consistent_stageTheory⟩

/-- The additional hypothesis of the first incompleteness theorem also holds there, for every
sentence. -/
example (A : ℕ → Prop) (h : stageTheory.Provable (stageBox A)) : stageTheory.Provable A :=
  fun n => h (n + 1) n (Nat.lt_succ_self n)

/-- So the theory of stages has an undecided sentence. -/
example : ∃ G, ¬ stageTheory.Provable G ∧ ¬ stageTheory.Provable (stageTheory.not G) := by
  obtain ⟨G, hG⟩ := diagonalLemma_stageTheory (fun A => stageTheory.not (stageBox A))
    fun _ _ _ h => imp_congr (forall₂_congr h) Iff.rfl
  exact ⟨G, Theory.not_provable_goedelSentence hbl_stageTheory.d1 consistent_stageTheory hG,
    Theory.not_provable_not_goedelSentence hbl_stageTheory.d1 consistent_stageTheory hG
      fun h n => h (n + 1) n (Nat.lt_succ_self n)⟩

/-- An inconsistent theory proves its own consistency. -/
example : ∃ T : Theory Prop, ¬ T.Consistent ∧ T.HBL id ∧ T.Provable (T.con id) :=
  ⟨⟨False, fun A B => A → B, fun _ => True, fun _ => trivial, fun _ _ => trivial⟩,
    fun h => h trivial, ⟨fun _ => trivial, fun _ _ => trivial, fun _ => trivial⟩, trivial⟩

/-! ### Completeness and compactness -/

/-- One frame is not enough: `□⊥` is valid on the GL frame with one world and is not a theorem. -/
example : Valid deadEnd (.box (.falsum : Formula Unit)) ∧
    ¬ Proves (.box (.falsum : Formula Unit)) :=
  ⟨fun _ _ _ h => h.elim, not_proves_box_falsum⟩

/-- The infinite set of formulas used against compactness has satisfiable finite parts, in
particular nonempty ones. -/
example : (.diamond (.atom 0)) ∈ chainTheory ∧
    ∃ (n : ℕ) (F : Frame (Fin n)) (V : Valuation (Fin n) ℕ) (w : Fin n),
      IsGL F ∧ Holds F V w (.diamond (.atom 0)) := by
  obtain ⟨n, F, V, w, hF, h⟩ := finite_satisfiable_chainTheory {.diamond (.atom 0)}
    (by rintro _ rfl; exact .inl rfl) (Set.finite_singleton _)
  exact ⟨.inl rfl, n, F, V, w, hF, h _ rfl⟩

end ProvabilityLogicTest.Sanity
