/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ProvabilityLogic.Frame

/-!
# The Hilbert system GL

The axioms of GL are the propositional tautologies and the schemes K and Löb. The rules are modus
ponens and necessitation. This is the system of Boolos (1993), with one more axiom scheme: diamonds
are primitive in `ModalLogic.Formula`, so `◇φ ↔ ¬□¬φ` has to be stated. The scheme 4 is not an
axiom, because it is derivable.

## Main definitions

* `ProvabilityLogic.IsBoolean`, `ProvabilityLogic.IsTautology`: truth-value assignments that respect
  falsity and implication, and what is true under all of them. They are stated for any type with a
  falsity and an implication, and are used again for arithmetical theories.
* `ProvabilityLogic.Proves`: derivability in GL.

## Main statements

* `ProvabilityLogic.Proves.sound`: theorems of GL are valid on GL frames.
* `ProvabilityLogic.Proves.axiom4`: `□φ → □□φ` is derivable from K and Löb.
* `ProvabilityLogic.Proves.loeb_rule`: Löb's rule.
* `ProvabilityLogic.not_proves_reflection`, `ProvabilityLogic.not_proves_serial`: neither `□p → p`
  nor `◇⊤` is a theorem.

## References

* G. Boolos, *The Logic of Provability*, 1993
* K. Segerberg, *An Essay in Classical Modal Logic*, 1971
-/

@[expose] public section

universe u v

namespace ProvabilityLogic

open ModalLogic Formula

/-! ### Tautologies -/

section Tautology

variable {S : Type u}

/-- An assignment of truth values that respects falsity and implication. -/
structure IsBoolean (bot : S) (imp : S → S → S) (v : S → Prop) : Prop where
  /-- Falsity is false. -/
  not_bot : ¬ v bot
  /-- An implication is true when truth passes from the antecedent to the consequent. -/
  imp_iff (A B : S) : v (imp A B) ↔ (v A → v B)

/-- `A` is true under every assignment of truth values that respects falsity and implication. If
sentences are built freely from falsity, implication and other sentences, these are the instances
of propositional tautologies. -/
def IsTautology (bot : S) (imp : S → S → S) (A : S) : Prop :=
  ∀ v, IsBoolean bot imp v → v A

/-- Tautologies are preserved by maps that respect falsity and implication. -/
theorem IsTautology.map {S' : Type v} {bot : S} {imp : S → S → S} {bot' : S'}
    {imp' : S' → S' → S'} {A : S} (h : IsTautology bot imp A) (f : S → S') (hbot : f bot = bot')
    (himp : ∀ A B, f (imp A B) = imp' (f A) (f B)) : IsTautology bot' imp' (f A) :=
  fun v hv => h (fun A => v (f A))
    ⟨hbot ▸ hv.not_bot, fun A B => by rw [himp]; exact hv.imp_iff _ _⟩

end Tautology

variable {World : Type u} {Atom : Type v}

/-- Truth, as `⊥ → ⊥`. -/
def verum : Formula Atom := .imp .falsum .falsum

/-- Disjunction in its classical encoding `¬φ → ψ`. -/
def disj (φ ψ : Formula Atom) : Formula Atom := .imp (neg φ) ψ

/-- Equivalence, as the conjunction of both implications. -/
def biimp (φ ψ : Formula Atom) : Formula Atom := conj (.imp φ ψ) (.imp ψ φ)

/-- An assignment of truth values to modal formulas that respects falsity and implication. The
atoms, boxes and diamonds may have any values. -/
abbrev BoolVal (v : Formula Atom → Prop) : Prop := IsBoolean .falsum .imp v

/-- Propositional tautologies in the modal language, with boxes and diamonds counted as atoms. -/
abbrev Tautology (φ : Formula Atom) : Prop := IsTautology .falsum .imp φ

namespace IsBoolean

variable {v : Formula Atom → Prop} (hv : BoolVal v) (φ ψ : Formula Atom)
include hv

theorem falsum_iff : v .falsum ↔ False := iff_false_intro hv.not_bot

theorem neg_iff : v (neg φ) ↔ ¬ v φ := by
  rw [neg, hv.imp_iff, hv.falsum_iff]

theorem verum_iff : v verum ↔ True := by
  simp [verum, hv.imp_iff]

theorem conj_iff : v (conj φ ψ) ↔ v φ ∧ v ψ := by
  rw [conj, hv.neg_iff, hv.imp_iff, hv.neg_iff]
  tauto

theorem disj_iff : v (disj φ ψ) ↔ v φ ∨ v ψ := by
  rw [disj, hv.imp_iff, hv.neg_iff]
  tauto

theorem biimp_iff : v (biimp φ ψ) ↔ (v φ ↔ v ψ) := by
  rw [biimp, hv.conj_iff, hv.imp_iff, hv.imp_iff]
  tauto

end IsBoolean

/-- Truth at a world is a truth-value assignment. -/
theorem boolVal_holds (F : Frame World) (V : Valuation World Atom) (w : World) :
    BoolVal fun φ => Holds F V w φ :=
  ⟨id, fun _ _ => Iff.rfl⟩

/-! ### The system -/

/-- Derivability in GL. -/
inductive Proves : Formula Atom → Prop
  /-- Propositional tautologies. -/
  | taut {φ : Formula Atom} : Tautology φ → Proves φ
  /-- `□(φ → ψ) → (□φ → □ψ)`. -/
  | axiomK (φ ψ : Formula Atom) :
    Proves (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  /-- `□(□φ → φ) → □φ`. -/
  | loeb (φ : Formula Atom) : Proves (loeb φ)
  /-- `◇φ ↔ ¬□¬φ`. -/
  | dual (φ : Formula Atom) : Proves (biimp (.diamond φ) (neg (.box (neg φ))))
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Atom} : Proves (.imp φ ψ) → Proves φ → Proves ψ
  /-- Necessitation. -/
  | nec {φ : Formula Atom} : Proves φ → Proves (.box φ)

/-- **Soundness of GL.** Theorems of GL are valid on every transitive and conversely well-founded
frame. -/
theorem Proves.sound {φ : Formula Atom} (h : Proves φ) {F : Frame World} (hF : IsGL F) :
    Valid F φ := by
  induction h with
  | taut h => exact fun V w => h _ (boolVal_holds F V w)
  | axiomK φ ψ => exact valid_axiomK F φ ψ
  | loeb φ => exact hF.valid_loeb φ
  | dual φ =>
    intro V w
    have hv := boolVal_holds F V w
    refine (hv.biimp_iff _ _).mpr ?_
    rw [hv.neg_iff]
    simp only [Holds, neg, not_forall, not_not, exists_prop, imp_false]
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.box

namespace Proves

variable {φ ψ χ θ : Formula Atom}

/-- What follows propositionally from a theorem is a theorem. -/
theorem of₁ (h₁ : Proves φ) (h : ∀ v, BoolVal v → v φ → v ψ) : Proves ψ :=
  .mp (.taut fun v hv => (hv.imp_iff _ _).mpr (h v hv)) h₁

/-- What follows propositionally from two theorems is a theorem. -/
theorem of₂ (h₁ : Proves φ) (h₂ : Proves ψ) (h : ∀ v, BoolVal v → v φ → v ψ → v χ) : Proves χ :=
  .mp (h₁.of₁ fun v hv hφ => (hv.imp_iff _ _).mpr (h v hv hφ)) h₂

/-- What follows propositionally from three theorems is a theorem. -/
theorem of₃ (h₁ : Proves φ) (h₂ : Proves ψ) (h₃ : Proves χ)
    (h : ∀ v, BoolVal v → v φ → v ψ → v χ → v θ) : Proves θ :=
  .mp (h₁.of₂ h₂ fun v hv hφ hψ => (hv.imp_iff _ _).mpr (h v hv hφ hψ)) h₃

/-- Implications compose. -/
theorem trans (h₁ : Proves (.imp φ ψ)) (h₂ : Proves (.imp ψ χ)) : Proves (.imp φ χ) :=
  h₁.of₂ h₂ fun v hv => by simp only [hv.imp_iff]; tauto

/-- Boxes are monotone. -/
theorem box_mono (h : Proves (.imp φ ψ)) : Proves (.imp (.box φ) (.box ψ)) :=
  .mp (.axiomK φ ψ) (.nec h)

/-- Equivalents may be exchanged under a box. -/
theorem box_congr (h : Proves (biimp φ ψ)) : Proves (biimp (.box φ) (.box ψ)) :=
  have h₁ : Proves (.imp φ ψ) := h.of₁ fun v hv => by simp only [hv.imp_iff, hv.biimp_iff]; tauto
  have h₂ : Proves (.imp ψ φ) := h.of₁ fun v hv => by simp only [hv.imp_iff, hv.biimp_iff]; tauto
  h₁.box_mono.of₂ h₂.box_mono fun v hv => by simp only [hv.imp_iff, hv.biimp_iff]; tauto

/-- `□(φ ∧ ψ) → □φ`. -/
theorem box_conj_left (φ ψ : Formula Atom) : Proves (.imp (.box (conj φ ψ)) (.box φ)) :=
  box_mono (.taut fun v hv => by simp only [hv.imp_iff, hv.conj_iff]; tauto)

/-- `□(φ ∧ ψ) → □ψ`. -/
theorem box_conj_right (φ ψ : Formula Atom) : Proves (.imp (.box (conj φ ψ)) (.box ψ)) :=
  box_mono (.taut fun v hv => by simp only [hv.imp_iff, hv.conj_iff]; tauto)

/-- `□φ → (□ψ → □(φ ∧ ψ))`. -/
theorem box_conj (φ ψ : Formula Atom) :
    Proves (.imp (.box φ) (.imp (.box ψ) (.box (conj φ ψ)))) :=
  (box_mono (.taut fun v hv => by simp only [hv.imp_iff, hv.conj_iff]; tauto)).trans
    (.axiomK ψ (conj φ ψ))

/-- **4 is a theorem of GL**: `□φ → □□φ`. The proof applies Löb's axiom to `□φ ∧ φ`. -/
theorem axiom4 (φ : Formula Atom) : Proves (.imp (.box φ) (.box (.box φ))) := by
  let ψ : Formula Atom := conj (.box φ) φ
  have h₁ : Proves (.imp φ (.imp (.box ψ) ψ)) :=
    (box_conj_right (.box φ) φ).of₁ fun v hv => by
      simp only [ψ, hv.imp_iff, hv.conj_iff]
      tauto
  exact (h₁.box_mono.trans (.loeb ψ)).trans (box_conj_left (.box φ) φ)

/-- **Löb's rule**: if `□φ → φ` is a theorem, so is `φ`. -/
theorem loeb_rule (h : Proves (.imp (.box φ) φ)) : Proves φ :=
  .mp h (.mp (.loeb φ) (.nec h))

/-- The converse of Löb's scheme, so that `□(□φ → φ)` and `□φ` are equivalent. -/
theorem box_loeb_iff (φ : Formula Atom) :
    Proves (biimp (.box (.imp (.box φ) φ)) (.box φ)) :=
  (Proves.loeb φ).of₂ (box_mono (φ := φ) (ψ := .imp (.box φ) φ)
    (.taut fun v hv => by simp only [hv.imp_iff]; tauto)) fun v hv => by
      simp only [ProvabilityLogic.loeb, hv.imp_iff, hv.biimp_iff]
      tauto

/-- Gödel's second incompleteness theorem inside GL: `¬□⊥ → ¬□¬□⊥`. If it is consistent, it does
not prove its consistency. -/
theorem consistency : Proves (.imp (neg (.box .falsum))
    (neg (.box (neg (.box (.falsum : Formula Atom)))))) :=
  (Proves.loeb .falsum).of₁ fun v hv => by
    simp only [ProvabilityLogic.loeb, neg, hv.imp_iff]
    tauto

end Proves

/-! ### Substitution -/

/-- Simultaneous substitution of formulas for atoms. -/
def subst {Atom' : Type*} (σ : Atom → Formula Atom') : Formula Atom → Formula Atom'
  | .atom a => σ a
  | .falsum => .falsum
  | .imp φ ψ => .imp (subst σ φ) (subst σ ψ)
  | .box φ => .box (subst σ φ)
  | .diamond φ => .diamond (subst σ φ)

/-- The theorems of GL are closed under substitution. -/
theorem Proves.subst {Atom' : Type*} (σ : Atom → Formula Atom') {φ : Formula Atom}
    (h : Proves φ) : Proves (subst σ φ) := by
  induction h with
  | taut h => exact .taut (h.map (ProvabilityLogic.subst σ) rfl fun _ _ => rfl)
  | axiomK φ ψ => exact .axiomK _ _
  | loeb φ => exact .loeb _
  | dual φ => exact .dual _
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.nec

/-! ### What GL does not prove -/

/-- The frame with a single world that sees nothing. -/
def deadEnd : Frame Unit := ⟨fun _ _ => False⟩

theorem isGL_deadEnd : IsGL deadEnd :=
  isGL_of_finite (fun _ _ _ h => h.elim) fun _ h => h

/-- The frame with two worlds, of which the first sees the second. -/
def twoStep : Frame Bool := ⟨fun w v => w = false ∧ v = true⟩

theorem isGL_twoStep : IsGL twoStep :=
  isGL_of_finite (fun _ _ _ h h' => ⟨h.1, h'.2⟩) fun _ h => Bool.false_ne_true (h.1.symm.trans h.2)

/-- GL is consistent. -/
theorem not_proves_falsum : ¬ Proves (.falsum : Formula Atom) :=
  fun h => h.sound isGL_deadEnd (fun _ _ => True) ()

/-- GL does not prove `¬□⊥`, the statement of its own consistency. -/
theorem not_proves_consistency : ¬ Proves (neg (.box (.falsum : Formula Atom))) :=
  fun h => h.sound isGL_deadEnd (fun _ _ => True) () fun _ h => h

/-- The reflection scheme fails in GL: `□p → p` is not a theorem. -/
theorem not_proves_reflection (a : Atom) : ¬ Proves (.imp (.box (.atom a)) (.atom a)) :=
  fun h => h.sound isGL_deadEnd (fun _ _ => False) () fun _ h => h.elim

/-- Seriality fails in GL: `◇⊤` is not a theorem. -/
theorem not_proves_serial : ¬ Proves (.diamond (verum : Formula Atom)) :=
  fun h => let ⟨_, h, _⟩ := h.sound isGL_deadEnd (fun _ _ => True) (); h

/-- `□⊥` is not a theorem either: GL does not prove its own inconsistency. -/
theorem not_proves_box_falsum : ¬ Proves (.box (.falsum : Formula Atom)) :=
  fun h => h.sound isGL_twoStep (fun _ _ => True) false true ⟨rfl, rfl⟩

end ProvabilityLogic
