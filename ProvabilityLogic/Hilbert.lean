/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Hilbert
public import ProvabilityLogic.Frame

/-!
# The Hilbert system GL

The axioms of GL are the propositional tautologies and the schemes K and Löb. The rules are modus
ponens and necessitation. This is the system of Boolos (1993), with one more axiom scheme: diamonds
are primitive in `ModalLogic.Formula`, so `◇φ ↔ ¬□¬φ` has to be stated. The scheme 4 is not an
axiom, because it is derivable.

`ModalLogic.KProves Ax` is derivability in K with the additional axioms `Ax`. GL is the case in
which `Ax` consists of the instances of Löb's scheme. So the derived rules of `KProves`, such as
`KProves.of₁`, `KProves.trans` and `KProves.box_mono`, apply to GL.

## Main definitions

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

variable {World : Type u} {Atom : Type v}

/-! ### The system -/

/-- Derivability in GL: in K with the instances of Löb's scheme as additional axioms. -/
abbrev Proves (φ : Formula Atom) : Prop := KProves (Set.range loeb) φ

namespace Proves

variable {φ ψ : Formula Atom}

/-- Propositional tautologies are theorems. -/
theorem taut (h : Tautology φ) : Proves φ := KProves.taut h

/-- The scheme K: `□(φ → ψ) → (□φ → □ψ)`. -/
theorem axiomK (φ ψ : Formula Atom) :
    Proves (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ))) := KProves.axiomK φ ψ

/-- Löb's scheme: `□(□φ → φ) → □φ`. -/
theorem loeb (φ : Formula Atom) : Proves (loeb φ) := KProves.ax ⟨φ, rfl⟩

/-- The box and the diamond are dual: `◇φ ↔ ¬□¬φ`. -/
theorem dual (φ : Formula Atom) : Proves (biimp (.diamond φ) (neg (.box (neg φ)))) :=
  KProves.dual φ

/-- Modus ponens. -/
theorem mp (h : Proves (.imp φ ψ)) (hφ : Proves φ) : Proves ψ := KProves.mp h hφ

/-- Necessitation. -/
theorem nec (h : Proves φ) : Proves (.box φ) := KProves.nec h

/-- **Soundness of GL.** Theorems of GL are valid on every transitive and conversely well-founded
frame. -/
theorem sound (h : Proves φ) {F : Frame World} (hF : IsGL F) : Valid F φ :=
  KProves.sound h fun _ ⟨φ, hφ⟩ => hφ ▸ hF.valid_loeb φ

/-- **4 is a theorem of GL**: `□φ → □□φ`. The proof applies Löb's axiom to `□φ ∧ φ`. -/
theorem axiom4 (φ : Formula Atom) : Proves (.imp (.box φ) (.box (.box φ))) := by
  let ψ : Formula Atom := conj (.box φ) φ
  have hψ := KProves.box_conj_iff (Ax := Set.range ProvabilityLogic.loeb) (.box φ) φ
  have h₁ : Proves (.imp φ (.imp (.box ψ) ψ)) := hψ.of₁ fun v hv => by
    simp only [ψ, hv.imp_iff, hv.biimp_iff, hv.conj_iff]
    tauto
  exact (h₁.box_mono.trans (loeb ψ)).trans <| hψ.of₁ fun v hv => by
    simp only [hv.imp_iff, hv.biimp_iff, hv.conj_iff]
    tauto

/-- **Löb's rule**: if `□φ → φ` is a theorem, so is `φ`. -/
theorem loeb_rule (h : Proves (.imp (.box φ) φ)) : Proves φ :=
  .mp h (.mp (.loeb φ) (.nec h))

/-- The converse of Löb's scheme, so that `□(□φ → φ)` and `□φ` are equivalent. -/
theorem box_loeb_iff (φ : Formula Atom) :
    Proves (biimp (.box (.imp (.box φ) φ)) (.box φ)) :=
  (Proves.loeb φ).of₂ (KProves.box_mono (φ := φ) (ψ := .imp (.box φ) φ)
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

/-- The theorems of GL are closed under substitution. -/
theorem Proves.subst {Atom' : Type*} (σ : Atom → Formula Atom') {φ : Formula Atom}
    (h : Proves φ) : Proves (φ.subst σ) :=
  KProves.subst h σ fun _ ⟨φ, hφ⟩ => hφ ▸ Proves.loeb (φ.subst σ)

/-! ### What GL does not prove -/

/-- The frame with a single world that sees nothing. -/
def deadEnd : Frame Unit := ⟨fun _ _ => False⟩

/-- The frame `deadEnd` is a GL frame. -/
theorem isGL_deadEnd : IsGL deadEnd :=
  isGL_of_finite (fun _ _ _ h => h.elim) fun _ h => h

/-- The frame with two worlds, of which the first sees the second. -/
def twoStep : Frame Bool := ⟨fun w v => w = false ∧ v = true⟩

/-- The frame `twoStep` is a GL frame. -/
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
