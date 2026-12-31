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

/-! ### Substitution -/

/-- Substituting truth for `p` in `□p → p` gives a theorem, though `□p → p` is none. So the converse
of `Proves.subst` fails. -/
example : ¬ Proves (.imp (.box p) p) ∧
    Proves (Formula.subst (fun _ => verum) (.imp (.box p) p) : Formula Unit) :=
  ⟨not_proves_reflection (), .taut fun _ hv => (hv.imp_iff _ _).mpr fun _ => hv.verum_iff.mpr ⟨⟩⟩

/-! ### Reading modal formulas in a theory -/

/-- `□⊥` says that there is no earlier stage: it is true at stage 0 only. -/
example (f : Unit → ℕ → Prop) (n : ℕ) :
    stageTheory.realize stageBox f (.box .falsum) n ↔ n = 0 :=
  ⟨fun h => Nat.eq_zero_of_not_pos (h 0), fun h m hm => by omega⟩

/-- A diamond says "at some earlier stage", as the dual of "at all earlier stages". -/
example (f : Unit → ℕ → Prop) (n : ℕ) :
    stageTheory.realize stageBox f (.diamond p) n ↔ ∃ m < n, f () m := by
  change ¬ (∀ m < n, ¬ f () m) ↔ _
  push Not
  rfl

/-- An implication between two atoms is read as the implication of the two sentences. -/
example : ¬ stageTheory.Provable (stageTheory.realize stageBox
    (fun b n => if b then n = 0 else n = 1) (.imp (.atom true) (.atom false))) :=
  fun h => absurd (h 0 rfl) Nat.zero_ne_one

/-- What the reading adds: GL does not prove `□p → p`, and neither is it a theorem of the stages for
every `p`; for the sentence "true" it is. -/
example : ¬ stageTheory.Provable
      (stageTheory.realize stageBox (fun _ _ => False) (.imp (.box p) p)) ∧
    stageTheory.Provable (stageTheory.realize stageBox (fun _ _ => True) (.imp (.box p) p)) :=
  ⟨fun h => h 0 fun _ hm => absurd hm (Nat.not_lt_zero _), fun _ _ => trivial⟩

/-- In GL as a theory, with `□` as provability and each atom as itself, a formula without diamonds
expresses itself; a diamond becomes `¬□¬`. -/
example : (glTheory Unit).realize .box .atom (.imp (.box p) (.diamond p)) =
    .imp (.box p) (neg (.box (neg p))) := rfl

/-! ### Building frames -/

/-- The new root sees every old world, nothing sees the root, and the old steps are kept. -/
example : (∀ b, (addRoot twoStep).access none (some b)) ∧
    (∀ w, ¬ (addRoot twoStep).access w none) ∧
    ∀ a b, (addRoot twoStep).access (some a) (some b) ↔ twoStep.access a b :=
  ⟨fun _ => trivial, fun w => by cases w <;> exact id, fun _ _ => Iff.rfl⟩

/-- A root below two steps gives three: `□□⊥` is valid before and not after. -/
example : Valid twoStep (.box (.box (.falsum : Formula Unit))) ∧
    ¬ Valid (addRoot twoStep) (.box (.box (.falsum : Formula Unit))) :=
  ⟨fun _ _ _ h _ h' => Bool.false_ne_true (h'.1.symm.trans h.2),
    fun h => h (fun _ _ => True) none (some false) trivial (some true) ⟨rfl, rfl⟩⟩

/-- `isGL_addRoot` needs its hypothesis: a loop stays a loop. -/
example : ¬ IsGL (addRoot loop) := fun h => h.not_access_self (some ()) trivial

/-- Side by side, no world of one part sees the other part. -/
example : (∀ a b, ¬ (sumFrame twoStep loop).access (.inl a) (.inr b)) ∧
    ∀ a b, ¬ (sumFrame twoStep loop).access (.inr b) (.inl a) :=
  ⟨fun _ _ => id, fun _ _ => id⟩

/-- **The sum of two frames validates what both validate.** -/
theorem valid_sumFrame_iff {World World' Atom : Type} (F : Frame World) (G : Frame World')
    (φ : Formula Atom) : Valid (sumFrame F G) φ ↔ Valid F φ ∧ Valid G φ := by
  have hl (V : Valuation (World ⊕ World') Atom) (w : World) :=
    holds_comp_iff (F := F) (G := sumFrame F G) .inl
      (by rintro w (v | v) <;> simp [sumFrame]) V w φ
  have hr (V : Valuation (World ⊕ World') Atom) (w : World') :=
    holds_comp_iff (F := G) (G := sumFrame F G) .inr
      (by rintro w (v | v) <;> simp [sumFrame]) V w φ
  constructor
  · exact fun h => ⟨fun V w => (hl (Sum.elim V fun _ _ => True) w).mp (h _ _),
      fun V w => (hr (Sum.elim (fun _ _ => True) V) w).mp (h _ _)⟩
  · rintro ⟨h, h'⟩ V (w | w)
    exacts [(hl V w).mpr (h _ w), (hr V w).mpr (h' _ w)]

/-- So `□⊥` holds on two dead ends and not on a dead end beside two steps. -/
example : Valid (sumFrame deadEnd deadEnd) (.box (.falsum : Formula Unit)) ∧
    ¬ Valid (sumFrame deadEnd twoStep) (.box (.falsum : Formula Unit)) :=
  ⟨(valid_sumFrame_iff _ _ _).mpr ⟨fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩,
    fun h => ((valid_sumFrame_iff _ _ _).mp h).2 (fun _ _ => True) false true ⟨rfl, rfl⟩⟩

/-! ### The countermodel -/

/-- The countermodel for `□⊥` has two worlds. The first makes `□⊥` false and sees the second, which
makes it true and sees nothing. -/
example : worlds (.box (.falsum : Formula Unit)) = {∅, {.box .falsum}} ∧
    Sees (.box (.falsum : Formula Unit)) ∅ {.box .falsum} ∧
    ∀ X ∈ worlds (.box (.falsum : Formula Unit)), ¬ Sees (.box .falsum) {.box .falsum} X := by
  decide

/-- The countermodel for a formula that is no theorem refutes it: `□p` fails at some world. -/
example : ∃ X, ¬ Holds (counterFrame (.box p)) (fun X a => .atom a ∈ X.1) X (.box p) := by
  by_contra h
  push Not at h
  exact (by decide : ¬ Proves (.box p)) (proves_iff_forall_worlds.mpr fun X hX =>
    (holds_counterFrame_iff subset_rfl ⟨X, hX⟩).mp (h ⟨X, hX⟩))

/-- A diamond enters the construction as `¬□¬`. -/
example : base (.diamond p) = {.box (neg p), p} ∧ boxed (.imp (.box p) (.diamond p)) = {p, neg p} ∧
    peval ∅ (.diamond p) = true ∧ peval {.box (neg p)} (.diamond p) = false := by decide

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
