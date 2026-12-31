/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ProvabilityLogic

/-! Worked examples: self-referential sentences, decided in GL, and the reading of GL in two
concrete theories. -/

namespace ProvabilityLogicTest

open ProvabilityLogic ModalLogic Formula

/-- The atom `p`. -/
abbrev p : Formula (Fin 2) := .atom 0

/-- The atom `q`. -/
abbrev q : Formula (Fin 2) := .atom 1

/-! ### Theorems and non-theorems, found by the decision procedure -/

/-- 4 is a theorem, reflection is not. -/
example : Proves (.imp (.box p) (.box (.box p))) ∧ ¬ Proves (.imp (.box p) p) := by
  constructor <;> decide +kernel

/-- Gödel's sentence: what is provably equivalent to its own unprovability is provably equivalent
to consistency. -/
example : Proves (.imp (.box (biimp p (neg (.box p)))) (.box (biimp p (neg (.box .falsum))))) := by
  decide +kernel

/-- Henkin's sentence: what is provably equivalent to its own provability is provable. -/
example : Proves (.imp (.box (biimp p (.box p))) (.box p)) := by decide +kernel

/-- The sentence that says "my negation is provable" is provably equivalent to inconsistency. -/
example : Proves (.imp (.box (biimp p (.box (neg p)))) (.box (biimp p (.box .falsum)))) := by
  decide +kernel

/-- Löb's sentence "if I am provable, then `q`" is provably equivalent to `□q → q`. -/
example : Proves (.imp (.box (biimp p (.imp (.box p) q)))
    (.box (biimp p (.imp (.box q) q)))) := by decide +kernel

/-- If the theory is consistent, it is consistent with its own inconsistency. -/
example : Proves (.imp (.diamond verum) (.diamond (.box (.falsum : Formula (Fin 2))))) := by
  decide +kernel

/-- Provability of all consistency statements is inconsistency: `□◇p → □⊥`. -/
example : Proves (.imp (.box (.diamond p)) (.box .falsum)) := by decide +kernel

/-- Nor is it a theorem that inconsistency is provable: `□□⊥` is not one. -/
example : ¬ Proves (.box (.box (.falsum : Formula (Fin 2)))) := by decide +kernel

/-- The linearity scheme is not a theorem: provability is not linearly ordered. -/
example : ¬ Proves (disj (.box (.imp (conj p (.box p)) q)) (.box (.imp (conj q (.box q)) p))) := by
  decide +kernel

/-- A disjunction of boxes is a theorem only if one of the disjuncts is, as in the disjunction
property. A disjunction of atoms with negation shows that the boxes matter. -/
example : Proves (disj p (neg p)) ∧ ¬ Proves p ∧ ¬ Proves (neg p) ∧
    ¬ Proves (disj (.box p) (.box (neg p))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Frames -/

/-- `n` sees the smaller numbers: an infinite GL frame. -/
def down : Frame ℕ := ⟨fun n m => m < n⟩

theorem isGL_down : IsGL down := ⟨fun _ _ _ h h' => lt_trans h' h, Nat.lt_wfRel.wf⟩

/-- `n` sees the larger numbers. This frame is transitive and irreflexive, but it is not a GL frame:
for infinite frames irreflexivity is not enough. -/
def up : Frame ℕ := ⟨fun n m => n < m⟩

example : up.Transitive ∧ Irreflexive up ∧ ¬ IsGL up :=
  ⟨fun _ _ _ => lt_trans, fun _ => lt_irrefl _, fun h =>
    converselyWellFounded_iff_no_ascending.mp h.converselyWellFounded
      ⟨id, fun n => Nat.lt_succ_self n⟩⟩

/-- So Löb's scheme fails on it. -/
example : ¬ Valid up (loeb (.atom ())) := fun h =>
  converselyWellFounded_iff_no_ascending.mp ((isGL_iff_valid_loeb up).mpr h).converselyWellFounded
    ⟨id, fun n => Nat.lt_succ_self n⟩

/-- Converse well-foundedness without transitivity is not enough either. -/
example : ¬ Valid (⟨fun w v => w.val + 1 = v.val⟩ : Frame (Fin 3)) (loeb (.atom ())) := fun h =>
  absurd (((isGL_iff_valid_loeb _).mpr h).transitive 0 1 2 rfl rfl) (by decide)

/-- `□ⁿ⊥` holds at `m` in the descending frame exactly when `m < n`. -/
example (V : Valuation ℕ (Fin 2)) (n m : ℕ) :
    Holds down V m (Formula.iterBox n .falsum) ↔ m < n := by
  induction n generalizing m with
  | zero => simp [Formula.iterBox, Holds]
  | succ n ih =>
    simp only [Formula.iterBox, Holds, ih]
    exact ⟨fun h => by by_contra hm; exact lt_irrefl n (h n (show n < m by omega)),
      fun h k (hk : k < m) => by omega⟩

/-- On the descending frame, a sentence `p` with `p ↔ ¬□p` everywhere is true everywhere except at
0. The proof guesses this solution and uses that there is only one. -/
example (V : Valuation ℕ (Fin 2)) (h : ∀ w, V w 0 ↔ Holds down V w (neg (.box p))) (w : ℕ) :
    V w 0 ↔ w ≠ 0 := by
  have := fixedPoint_unique isGL_down (p := (0 : Fin 2)) (φ := neg (.box p)) ⟨trivial, trivial⟩
    (V := V) (V' := fun w a => if a = 0 then w ≠ 0 else V w a)
    (fun w a ha => by simp [ha]) h ?_ w
  · simpa using this
  · intro w
    simp only [ite_true, holds_neg, Holds, down]
    refine ⟨fun hw h => h 0 (Nat.pos_of_ne_zero hw) rfl, fun h hw => h fun v hv => ?_⟩
    omega

/-! ### Theories -/

/-- In the theory of stages, the consistency statement is true from stage 1 on, and so is not a
theorem. -/
example : stageTheory.con stageBox = fun n => 0 < n := by
  funext n
  simp only [Theory.con, Theory.not, stageTheory, stageBox, imp_false, eq_iff_iff]
  exact ⟨fun h => by by_contra hn; exact h fun m hm => by omega, fun h h' => h' 0 h⟩

example : ¬ stageTheory.Provable (stageTheory.con stageBox) :=
  Theory.second_incompleteness hbl_stageTheory hasLoebSentences_stageTheory consistent_stageTheory

/-- The derivability conditions alone do not give the theorem: with "`A` is a theorem" read as
"`A` is true", all three conditions and consistency hold, the consistency statement is provable,
and there is no Löb sentence for falsity. -/
example : stageTheory.HBL id ∧ stageTheory.Consistent ∧ stageTheory.Provable (stageTheory.con id) ∧
    ¬ stageTheory.HasLoebSentences id := by
  have h : stageTheory.HBL id := ⟨id, fun _ _ _ h => h, fun _ _ h => h⟩
  have hcon : stageTheory.Provable (stageTheory.con id) := fun _ h => h
  exact ⟨h, consistent_stageTheory, hcon, fun hd =>
    Theory.second_incompleteness h hd consistent_stageTheory hcon⟩

/-- A consistent theory can prove its own inconsistency: restrict the theory of stages to stage 0.
So the last hypothesis of the first incompleteness theorem cannot be dropped. -/
def zeroTheory : Theory (ℕ → Prop) where
  bot := fun _ => False
  imp A B := fun n => A n → B n
  Provable A := A 0
  taut h := h (fun A => A 0) ⟨id, fun _ _ => Iff.rfl⟩
  mp h hA := h hA

example : zeroTheory.HBL stageBox ∧ zeroTheory.HasLoebSentences stageBox ∧
    zeroTheory.Consistent ∧ zeroTheory.Provable (stageBox zeroTheory.bot) := by
  have hno : ∀ A : ℕ → Prop, stageBox A 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)
  refine ⟨⟨fun _ => hno _, fun _ _ _ _ => hno _, fun _ _ => hno _⟩, fun A => ?_, id, hno _⟩
  exact ⟨A, fun h _ => h, fun h => h (hno _)⟩

end ProvabilityLogicTest
