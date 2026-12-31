/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ProvabilityLogic.Hilbert

/-!
# Löb's theorem and Gödel's second incompleteness theorem

This file treats the arithmetical side abstractly. A theory is a type of sentences with falsity and
implication, and a set of theorems that contains the tautologies and is closed under modus ponens.
A provability operator sends a sentence `A` to the sentence "`A` is provable".

Two things are assumed of the operator, and both are hypotheses of the theorems:

* the Hilbert–Bernays–Löb derivability conditions, `HBL`;
* the fixed points that Löb's proof needs, `HasLoebSentences`. They are the instances of the
  diagonal lemma for the formulas `Prov(x) → A`; `DiagonalLemma.hasLoebSentences` derives them from
  the lemma for a class of formulas.

That an arithmetical theory such as PA satisfies them is not proved here.

## Main statements

* `ProvabilityLogic.Theory.loeb_theorem`: **Löb's theorem**.
* `ProvabilityLogic.Theory.formalized_loeb`: its formalised version, Löb's scheme inside the theory.
* `ProvabilityLogic.Theory.second_incompleteness`: **Gödel's second incompleteness theorem**.
* `ProvabilityLogic.Theory.not_provable_goedelSentence`,
  `ProvabilityLogic.Theory.not_provable_not_goedelSentence`: the first incompleteness theorem.
* `ProvabilityLogic.Theory.goedelSentence_iff_con`: Gödel's sentence is equivalent to consistency.
* `ProvabilityLogic.Proves.arithmetical_soundness`: every theorem of GL is a theorem of the theory
  under every reading of the atoms.

## References

* M. H. Löb, *Solution of a problem of Leon Henkin*, Journal of Symbolic Logic 20, 1955
* D. Hilbert and P. Bernays, *Grundlagen der Mathematik II*, 1939
* R. M. Solovay, *Provability interpretations of modal logic*, Israel Journal of Mathematics
  25, 1976
* G. Boolos, *The Logic of Provability*, 1993
-/

@[expose] public section

universe u v

namespace ProvabilityLogic

open ModalLogic

/-- A theory in classical logic, given by its sentences and theorems. The structure of sentences is
left open, except for falsity and implication. -/
structure Theory (S : Type u) where
  /-- Falsity. -/
  bot : S
  /-- Implication. -/
  imp : S → S → S
  /-- The theorems. -/
  Provable : S → Prop
  /-- Tautologies are theorems. -/
  taut : ∀ {A}, IsTautology bot imp A → Provable A
  /-- The theorems are closed under modus ponens. -/
  mp : ∀ {A B}, Provable (imp A B) → Provable A → Provable B

namespace Theory

variable {S : Type u} (T : Theory S)

/-- Negation, as implication of falsity. -/
def not (A : S) : S := T.imp A T.bot

/-- A theory is consistent if falsity is not a theorem. -/
def Consistent : Prop := ¬ T.Provable T.bot

/-- `A` and `B` are provably equivalent. -/
def Equivalent (A B : S) : Prop := T.Provable (T.imp A B) ∧ T.Provable (T.imp B A)

/-- The Hilbert–Bernays–Löb derivability conditions for a provability operator. -/
structure HBL (box : S → S) : Prop where
  /-- What is provable is provably provable. -/
  d1 : ∀ {A}, T.Provable A → T.Provable (box A)
  /-- Provable sentences are provably closed under modus ponens. -/
  d2 : ∀ A B, T.Provable (T.imp (box (T.imp A B)) (T.imp (box A) (box B)))
  /-- The first condition, inside the theory. -/
  d3 : ∀ A, T.Provable (T.imp (box A) (box (box A)))

/-- For every sentence `A` there is a sentence that says "if I am provable, then `A`". -/
def HasLoebSentences (box : S → S) : Prop :=
  ∀ A, ∃ L, T.Equivalent L (T.imp (box L) A)

/-- The diagonal lemma for a class of functions on sentences. The functions stand for formulas
`φ(x)` with one free variable, by `A ↦ φ(⌜A⌝)`. The lemma says that each has a fixed point up to
provable equivalence. -/
def DiagonalLemma (C : Set (S → S)) : Prop :=
  ∀ f ∈ C, ∃ G, T.Equivalent G (f G)

/-- The sentence that states the consistency of the theory: falsity is not provable. -/
def con (box : S → S) : S := T.not (box T.bot)

variable {T} {box : S → S} {A B C : S}

/-- The diagonal lemma gives the fixed points for Löb’s proof, if it covers the functions `X ↦ (□X →
A)`. -/
theorem DiagonalLemma.hasLoebSentences {K : Set (S → S)} (h : T.DiagonalLemma K)
    (hK : ∀ A, (fun X => T.imp (box X) A) ∈ K) : T.HasLoebSentences box :=
  fun A => h _ (hK A)

/-! ### Propositional reasoning -/

theorem of₁ (h₁ : T.Provable A) (h : ∀ v, IsBoolean T.bot T.imp v → v A → v B) : T.Provable B :=
  T.mp (T.taut fun v hv => (hv.imp_iff _ _).mpr (h v hv)) h₁

theorem of₂ (h₁ : T.Provable A) (h₂ : T.Provable B)
    (h : ∀ v, IsBoolean T.bot T.imp v → v A → v B → v C) : T.Provable C :=
  T.mp (of₁ h₁ fun v hv hA => (hv.imp_iff _ _).mpr (h v hv hA)) h₂

theorem trans (h₁ : T.Provable (T.imp A B)) (h₂ : T.Provable (T.imp B C)) :
    T.Provable (T.imp A C) :=
  of₂ h₁ h₂ fun v hv => by simp only [hv.imp_iff]; tauto

/-- A provability operator preserves provable implications. -/
theorem HBL.mono (h : T.HBL box) (hAB : T.Provable (T.imp A B)) :
    T.Provable (T.imp (box A) (box B)) :=
  T.mp (h.d2 A B) (h.d1 hAB)

/-! ### Löb's theorem -/

/-- The heart of Löb's proof: if `L` says "if I am provable, then `A`", then `□L → □A`. -/
theorem HBL.box_loebSentence (h : T.HBL box) {L : S}
    (hL : T.Provable (T.imp L (T.imp (box L) A))) : T.Provable (T.imp (box L) (box A)) :=
  of₂ (trans (h.mono hL) (h.d2 (box L) A)) (h.d3 L) fun v hv => by
    simp only [hv.imp_iff]
    tauto

/-- **Löb's theorem.** If a theory proves `□A → A`, then it proves `A`. -/
theorem loeb_theorem (h : T.HBL box) (hd : T.HasLoebSentences box)
    (hA : T.Provable (T.imp (box A) A)) : T.Provable A := by
  obtain ⟨L, hL, hL'⟩ := hd A
  have hbox : T.Provable (T.imp (box L) A) := trans (h.box_loebSentence hL) hA
  exact T.mp hbox (h.d1 (T.mp hL' hbox))

/-- **Löb's theorem, formalised**: the theory proves `□(□A → A) → □A`. -/
theorem formalized_loeb (h : T.HBL box) (hd : T.HasLoebSentences box) (A : S) :
    T.Provable (T.imp (box (T.imp (box A) A)) (box A)) := by
  obtain ⟨L, hL, hL'⟩ := hd A
  have h₁ := h.box_loebSentence hL
  -- `(□A → A) → L`, by `h₁`
  have h₂ : T.Provable (T.imp (T.imp (box A) A) L) := of₂ h₁ hL' fun v hv => by
    simp only [hv.imp_iff]
    tauto
  exact trans (h.mono h₂) h₁

/-! ### The incompleteness theorems -/

/-- **Gödel's second incompleteness theorem.** A consistent theory does not prove its own
consistency. -/
theorem second_incompleteness (h : T.HBL box) (hd : T.HasLoebSentences box) (hT : T.Consistent) :
    ¬ T.Provable (T.con box) :=
  fun hcon => hT (loeb_theorem h hd hcon)

/-- The second incompleteness theorem inside the theory: if the theory is consistent, then its
consistency is not provable. -/
theorem formalized_second_incompleteness (h : T.HBL box) (hd : T.HasLoebSentences box) :
    T.Provable (T.imp (T.con box) (T.not (box (T.con box)))) :=
  of₁ (formalized_loeb h hd T.bot) fun v hv => by
    simp only [con, not, hv.imp_iff]
    tauto

/-- The first incompleteness theorem, first half: a consistent theory does not prove a sentence that
states its own unprovability. Only the first derivability condition is needed. -/
theorem not_provable_goedelSentence (d1 : ∀ {A}, T.Provable A → T.Provable (box A))
    (hT : T.Consistent) {G : S} (hG : T.Equivalent G (T.not (box G))) : ¬ T.Provable G :=
  fun h => hT (T.mp (T.mp hG.1 h) (d1 h))

/-- The first incompleteness theorem, second half: if moreover the theory proves `□G` only when it
proves `G`, then it does not refute `G`. -/
theorem not_provable_not_goedelSentence (d1 : ∀ {A}, T.Provable A → T.Provable (box A))
    (hT : T.Consistent) {G : S} (hG : T.Equivalent G (T.not (box G)))
    (hsound : T.Provable (box G) → T.Provable G) : ¬ T.Provable (T.not G) := fun h =>
  not_provable_goedelSentence d1 hT hG <| hsound <| of₂ h hG.2 fun v hv => by
    have := hv.not_bot
    simp only [not, hv.imp_iff]
    tauto

/-- A sentence that states its own unprovability is provably equivalent to the consistency of the
theory. So all such sentences are equivalent. -/
theorem goedelSentence_iff_con (h : T.HBL box) {G : S} (hG : T.Equivalent G (T.not (box G))) :
    T.Equivalent G (T.con box) := by
  have h₁ : T.Provable (T.imp (box G) (box T.bot)) := h.box_loebSentence hG.1
  have h₂ : T.Provable (T.imp (box T.bot) (box G)) :=
    h.mono (T.taut fun v hv => (hv.imp_iff _ _).mpr fun hb => (hv.not_bot hb).elim)
  constructor
  · refine of₂ hG.1 h₂ fun v hv => ?_
    simp only [con, not, hv.imp_iff]
    tauto
  · refine of₂ hG.2 h₁ fun v hv => ?_
    simp only [con, not, hv.imp_iff]
    tauto

/-! ### Reading modal formulas in a theory -/

/-- The sentence that a modal formula expresses, given a sentence for each atom. A box is read as
provability, and `◇φ` as `¬□¬φ`. -/
def realize {Atom : Type v} (T : Theory S) (box : S → S) (f : Atom → S) : Formula Atom → S
  | .atom a => f a
  | .falsum => T.bot
  | .imp φ ψ => T.imp (realize T box f φ) (realize T box f ψ)
  | .box φ => box (realize T box f φ)
  | .diamond φ => T.not (box (T.not (realize T box f φ)))

end Theory

variable {S : Type u} {Atom : Type v}

/-- **Arithmetical soundness of GL.** If the derivability conditions and the diagonal lemma hold,
then every theorem of GL is provable under every reading of its atoms. Solovay's theorem is the
converse for PA; it is not proved here. -/
theorem Proves.arithmetical_soundness {T : Theory S} {box : S → S} (h : T.HBL box)
    (hd : T.HasLoebSentences box) (f : Atom → S) {φ : Formula Atom} (hφ : Proves φ) :
    T.Provable (T.realize box f φ) := by
  induction hφ with
  | taut hφ => exact T.taut (hφ.map (T.realize box f) rfl fun _ _ => rfl)
  | axiomK φ ψ => exact h.d2 _ _
  | ax hφ =>
    obtain ⟨φ, rfl⟩ := hφ
    exact Theory.formalized_loeb h hd _
  | dual φ =>
    refine T.taut fun v hv => ?_
    simp only [Theory.realize, Formula.biimp, Formula.conj, Formula.neg, Theory.not, hv.imp_iff]
    tauto
  | mp _ _ ih₁ ih₂ => exact T.mp ih₁ ih₂
  | nec _ ih => exact h.d1 ih

/-! ### Two theories that satisfy the hypotheses -/

/-- GL itself, as a theory whose sentences are the modal formulas. -/
def glTheory (Atom : Type v) : Theory (Formula Atom) where
  bot := .falsum
  imp := .imp
  Provable := Proves
  taut := .taut
  mp := .mp

/-- The box of GL satisfies the derivability conditions. -/
theorem hbl_glTheory : (glTheory Atom).HBL .box := ⟨.nec, .axiomK, .axiom4⟩

/-- In GL, `□A → A` is itself a sentence that says "if I am provable, then `A`". -/
theorem hasLoebSentences_glTheory : (glTheory Atom).HasLoebSentences .box := by
  refine fun A => ⟨.imp (.box A) A, ?_, ?_⟩ <;>
  · refine (Proves.box_loeb_iff A).of₁ fun v hv => ?_
    simp only [glTheory, hv.imp_iff, hv.biimp_iff]
    tauto

/-- GL, as a theory, is consistent. -/
theorem consistent_glTheory : (glTheory Atom).Consistent := not_proves_falsum

/-- A theory whose sentences are the sets of natural numbers. Read `A n` as "`A` is true at stage
`n`". The theorems are the sentences that are true at every stage. -/
def stageTheory : Theory (ℕ → Prop) where
  bot := fun _ => False
  imp A B := fun n => A n → B n
  Provable A := ∀ n, A n
  taut h n := h (fun A => A n) ⟨id, fun _ _ => Iff.rfl⟩
  mp h hA n := h n (hA n)

/-- "Provable" at a stage means true at all earlier stages. -/
def stageBox (A : ℕ → Prop) : ℕ → Prop := fun n => ∀ m < n, A m

/-- The theory of stages is consistent. -/
theorem consistent_stageTheory : stageTheory.Consistent := fun h => h 0

/-- The box of the theory of stages satisfies the derivability conditions. -/
theorem hbl_stageTheory : stageTheory.HBL stageBox where
  d1 h _ _ _ := h _
  d2 _ _ _ h hA m hm := h m hm (hA m hm)
  d3 _ _ h _ hm k hk := h k (hk.trans hm)

/-- The functions on sentences whose value at a stage depends only on earlier stages. -/
def stageLocal : Set ((ℕ → Prop) → ℕ → Prop) :=
  {f | ∀ A B n, (∀ m < n, A m ↔ B m) → (f A n ↔ f B n)}

/-- The diagonal lemma holds in full for these functions, by recursion on the stage. -/
theorem diagonalLemma_stageTheory : stageTheory.DiagonalLemma stageLocal := by
  intro f hf
  let G : ℕ → Prop := WellFounded.fix (C := fun _ => Prop) Nat.lt_wfRel.wf
    fun n ih => f (fun m => ∃ h : m < n, ih m h) n
  have hG : ∀ n, G n ↔ f G n := fun n => by
    have : G n = f (fun m => ∃ _ : m < n, G m) n := WellFounded.fix_eq _ _ n
    rw [this]
    exact hf _ _ n fun m hm => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm, h⟩⟩
  exact ⟨G, fun n => (hG n).mp, fun n => (hG n).mpr⟩

/-- The theory of stages has the fixed points that Löb’s proof needs. -/
theorem hasLoebSentences_stageTheory : stageTheory.HasLoebSentences stageBox :=
  diagonalLemma_stageTheory.hasLoebSentences fun _ _ _ _ h =>
    imp_congr (forall₂_congr h) Iff.rfl

end ProvabilityLogic
