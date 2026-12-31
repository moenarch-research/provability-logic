/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ProvabilityLogic.Hilbert
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Finite.Sum

/-!
# Completeness and decidability of GL

GL proves exactly the formulas that are valid on all finite transitive irreflexive frames
(Segerberg). The proof builds one finite countermodel for each unprovable formula `φ`. Its worlds
are truth-value assignments to the atoms and boxes that occur in `φ`. An assignment is kept if
every box it makes false is refuted at an assignment above it. Which assignments are kept can be
computed, so the proof also gives a decision procedure for theoremhood.

GL is not complete for infinite sets of premises. The last section gives a set of formulas of which
every finite part is satisfiable in a finite GL frame, but which is not satisfiable in any GL frame.

## Main definitions

* `ProvabilityLogic.base`: the atoms and boxes that decide the truth value of a formula.
* `ProvabilityLogic.layer`: the assignments that are kept.
* `ProvabilityLogic.decidableProves`: the decision procedure.

## Main statements

* `ProvabilityLogic.proves_iff_valid_finite`: soundness and completeness for finite frames.
* `ProvabilityLogic.proves_iff_valid`: soundness and completeness for all GL frames.
* `ProvabilityLogic.proves_box_iff`: `□φ` is a theorem only if `φ` is.
* `ProvabilityLogic.proves_or_of_proves_box_disj_box`: the modal disjunction property.
* `ProvabilityLogic.finite_satisfiable_chainTheory`,
  `ProvabilityLogic.not_satisfiable_chainTheory`: GL is not compact.

## References

* K. Segerberg, *An Essay in Classical Modal Logic*, 1971
* G. Boolos, *The Logic of Provability*, 1993
-/

@[expose] public section

universe u v

namespace ProvabilityLogic

open ModalLogic Formula

variable {World : Type u} {Atom : Type v}

/-! ### Finite sets of theorems -/

/-- What follows propositionally from finitely many theorems is a theorem. -/
theorem Proves.of_list {φ : Formula Atom} (H : List (Formula Atom)) (hH : ∀ ψ ∈ H, Proves ψ)
    (h : ∀ v, BoolVal v → (∀ ψ ∈ H, v ψ) → v φ) : Proves φ := by
  induction H generalizing φ with
  | nil => exact .taut fun v hv => h v hv (by simp)
  | cons ψ H ih =>
    refine .mp (ih (fun χ hχ => hH χ (List.mem_cons_of_mem _ hχ)) fun v hv hvH => ?_)
      (hH ψ List.mem_cons_self)
    exact (hv.imp_iff _ _).mpr fun hψ => h v hv (List.forall_mem_cons.mpr ⟨hψ, hvH⟩)

/-- The implication from the formulas of a list to `φ`. -/
def impList (L : List (Formula Atom)) (φ : Formula Atom) : Formula Atom :=
  L.foldr .imp φ

theorem IsBoolean.impList_iff {v : Formula Atom → Prop} (hv : BoolVal v) (L : List (Formula Atom))
    (φ : Formula Atom) : v (impList L φ) ↔ ((∀ ψ ∈ L, v ψ) → v φ) := by
  induction L with
  | nil => simp [impList]
  | cons ψ L ih =>
    change v (.imp ψ (impList L φ)) ↔ _
    rw [hv.imp_iff, ih, List.forall_mem_cons, and_imp]

/-- If `φ` follows from formulas together with their boxes, then `□φ` follows from the boxes. -/
theorem Proves.box_impList {L : List (Formula Atom)} {φ : Formula Atom}
    (h : Proves (impList (L.map fun ψ => conj (.box ψ) ψ) φ)) :
    Proves (impList (L.map .box) (.box φ)) := by
  induction L generalizing φ with
  | nil => exact h.nec
  | cons ψ L ih =>
    have h₁ := ih (φ := .imp (conj (.box ψ) ψ) φ) <| h.of₁ fun v hv => by
      simp only [List.map_cons, hv.impList_iff, hv.imp_iff, List.forall_mem_cons]
      tauto
    have h₂ : Proves (.imp (.box ψ) (.box (conj (.box ψ) ψ))) :=
      (Proves.axiom4 ψ).of₂ (.box_conj (.box ψ) ψ) fun v hv => by
        simp only [hv.imp_iff]
        tauto
    refine h₁.of₃ h₂ (.axiomK (conj (.box ψ) ψ) φ) fun v hv => ?_
    simp only [List.map_cons, hv.impList_iff, hv.imp_iff, List.forall_mem_cons]
    tauto

/-! ### Assignments -/

section Assignments

variable [DecidableEq Atom]

/-- The atoms and the boxes on which the truth value of a formula depends propositionally, and
those on which the formulas under these boxes depend. A diamond `◇φ` counts as `¬□¬φ`. -/
def base : Formula Atom → Finset (Formula Atom)
  | .atom a => {.atom a}
  | .falsum => ∅
  | .imp φ ψ => base φ ∪ base ψ
  | .box φ => insert (.box φ) (base φ)
  | .diamond φ => insert (.box (neg φ)) (base φ)

/-- The formulas `ψ` for which `□ψ` belongs to `base φ`. -/
def boxed : Formula Atom → Finset (Formula Atom)
  | .atom _ => ∅
  | .falsum => ∅
  | .imp φ ψ => boxed φ ∪ boxed ψ
  | .box φ => insert φ (boxed φ)
  | .diamond φ => insert (neg φ) (boxed φ)

theorem mem_boxed {φ ψ : Formula Atom} : ψ ∈ boxed φ ↔ .box ψ ∈ base φ := by
  induction φ <;> simp_all [boxed, base]

theorem base_subset_of_mem_boxed {φ ψ : Formula Atom} (h : ψ ∈ boxed φ) : base ψ ⊆ base φ := by
  induction φ with
  | atom a => simp [boxed] at h
  | falsum => simp [boxed] at h
  | imp φ χ ihφ ihχ =>
    rcases Finset.mem_union.mp h with h | h
    · exact (ihφ h).trans Finset.subset_union_left
    · exact (ihχ h).trans Finset.subset_union_right
  | box φ ih =>
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.subset_insert _ _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | diamond φ ih =>
    rcases Finset.mem_insert.mp h with rfl | h
    · simp [base, neg]
    · exact (ih h).trans (Finset.subset_insert _ _)

/-- The truth value of a formula when exactly the atoms and boxes in `X` are true. -/
def peval (X : Finset (Formula Atom)) : Formula Atom → Bool
  | .atom a => decide (.atom a ∈ X)
  | .falsum => false
  | .imp φ ψ => !peval X φ || peval X ψ
  | .box φ => decide (.box φ ∈ X)
  | .diamond φ => decide (.box (neg φ) ∉ X)

theorem peval_neg (X : Finset (Formula Atom)) (φ : Formula Atom) :
    peval X (neg φ) = !peval X φ := by
  simp [neg, peval]

/-- The instances of `◇ψ ↔ ¬□¬ψ` for the diamonds in a formula. -/
def duals : Formula Atom → List (Formula Atom)
  | .atom _ => []
  | .falsum => []
  | .imp φ ψ => duals φ ++ duals ψ
  | .box φ => duals φ
  | .diamond φ => biimp (.diamond φ) (neg (.box (neg φ))) :: duals φ

omit [DecidableEq Atom] in
theorem proves_of_mem_duals {φ ψ : Formula Atom} (h : ψ ∈ duals φ) : Proves ψ := by
  induction φ with
  | atom a => simp [duals] at h
  | falsum => simp [duals] at h
  | imp φ χ ihφ ihχ => exact (List.mem_append.mp h).elim ihφ ihχ
  | box φ ih => exact ih h
  | diamond φ ih =>
    rcases List.mem_cons.mp h with rfl | h
    exacts [.dual φ, ih h]

theorem duals_subset_of_mem_boxed {φ ψ : Formula Atom} (h : ψ ∈ boxed φ) :
    duals ψ ⊆ duals φ := by
  induction φ with
  | atom a => simp [boxed] at h
  | falsum => simp [boxed] at h
  | imp φ χ ihφ ihχ =>
    rcases Finset.mem_union.mp h with h | h
    · exact fun _ hx => List.mem_append_left _ (ihφ h hx)
    · exact fun _ hx => List.mem_append_right _ (ihχ h hx)
  | box φ ih =>
    rcases Finset.mem_insert.mp h with rfl | h
    exacts [fun _ hx => hx, ih h]
  | diamond φ ih =>
    rcases Finset.mem_insert.mp h with rfl | h
    · exact fun _ hx => List.mem_cons_of_mem _ (by simpa [neg, duals] using hx)
    · exact fun _ hx => List.mem_cons_of_mem _ (ih h hx)

open Classical in
/-- An assignment of truth values that respects the duality of box and diamond is determined by
the atoms and boxes that it makes true. -/
theorem peval_filter_iff {v : Formula Atom → Prop} (hv : BoolVal v) {B : Finset (Formula Atom)}
    {φ : Formula Atom} (hB : base φ ⊆ B) (hd : ∀ ψ ∈ duals φ, v ψ) :
    peval (B.filter v) φ = true ↔ v φ := by
  induction φ with
  | atom a => simpa [peval] using fun _ => hB (by simp [base])
  | falsum => simpa [peval] using hv.not_bot
  | imp φ ψ ihφ ihψ =>
    have hφ := ihφ (Finset.union_subset_left hB) fun ψ h => hd ψ (List.mem_append_left _ h)
    have hψ := ihψ (Finset.union_subset_right hB) fun ψ h => hd ψ (List.mem_append_right _ h)
    rw [hv.imp_iff, ← hφ, ← hψ]
    simp [peval, imp_iff_not_or]
  | box φ _ => simpa [peval] using fun _ => hB (by simp [base])
  | diamond φ _ =>
    have h₁ := (hv.biimp_iff _ _).mp (hd _ List.mem_cons_self)
    have h₂ : .box (neg φ) ∈ B := hB (by simp [base])
    rw [h₁, hv.neg_iff]
    simp [peval, h₂]

/-! ### The countermodel -/

/-- `Sees φ X Y`: the boxes that are true in `X` are true in `Y`, and so are the formulas under
them; and some box is true in `Y` but not in `X`. -/
def Sees (φ : Formula Atom) (X Y : Finset (Formula Atom)) : Prop :=
  (∀ ψ ∈ boxed φ, .box ψ ∈ X → .box ψ ∈ Y ∧ peval Y ψ = true) ∧
    ∃ ψ ∈ boxed φ, .box ψ ∈ Y ∧ .box ψ ∉ X

instance (φ : Formula Atom) (X Y : Finset (Formula Atom)) : Decidable (Sees φ X Y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The assignments in which every false box is refuted at an assignment that is seen and that
belongs to `P`. -/
def keep (φ : Formula Atom) (P : Finset (Finset (Formula Atom))) : Finset (Finset (Formula Atom)) :=
  (base φ).powerset.filter fun X => ∀ ψ ∈ boxed φ, .box ψ ∉ X →
    ∃ Y ∈ P, Sees φ X Y ∧ peval Y ψ = false

/-- The assignments built up from above in `n` steps. In the first layer no box is false. In the
next layers every false box is refuted at an assignment of the previous layer. -/
def layer (φ : Formula Atom) : ℕ → Finset (Finset (Formula Atom))
  | 0 => (base φ).powerset.filter fun X => ∀ ψ ∈ boxed φ, .box ψ ∈ X
  | n + 1 => keep φ (layer φ n)

/-- The number of boxes that are false in `X`. -/
def missing (φ : Formula Atom) (X : Finset (Formula Atom)) : ℕ :=
  ((boxed φ).filter fun ψ => .box ψ ∉ X).card

theorem Sees.missing_lt {φ : Formula Atom} {X Y : Finset (Formula Atom)} (h : Sees φ X Y) :
    missing φ Y < missing φ X := by
  obtain ⟨h, ψ, hψ, hY, hX⟩ := h
  refine Finset.card_lt_card ⟨fun χ hχ => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hχ ⊢
    exact ⟨hχ.1, fun hX => hχ.2 (h χ hχ.1 hX).1⟩
  · exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hψ, hX⟩))).2 hY

theorem missing_eq_zero {φ : Formula Atom} {X : Finset (Formula Atom)} :
    missing φ X = 0 ↔ ∀ ψ ∈ boxed φ, .box ψ ∈ X := by
  simp [missing, Finset.filter_eq_empty_iff]

theorem subset_base_of_mem_layer {φ : Formula Atom} {n : ℕ} {X : Finset (Formula Atom)}
    (h : X ∈ layer φ n) : X ⊆ base φ := by
  cases n <;> exact Finset.mem_powerset.mp (Finset.mem_filter.mp h).1

theorem exists_of_mem_layer {φ : Formula Atom} {n : ℕ} {X : Finset (Formula Atom)}
    (h : X ∈ layer φ n) {ψ : Formula Atom} (hψ : ψ ∈ boxed φ) (hX : .box ψ ∉ X) :
    ∃ m, ∃ Y ∈ layer φ m, Sees φ X Y ∧ peval Y ψ = false := by
  cases n with
  | zero => exact absurd ((Finset.mem_filter.mp h).2 ψ hψ) hX
  | succ n => exact ⟨n, (Finset.mem_filter.mp h).2 ψ hψ hX⟩

/-- An assignment that lies in some layer lies in every layer from the number of its false boxes
on. -/
theorem mem_layer_of_missing_le {φ : Formula Atom} {n m : ℕ} {X : Finset (Formula Atom)}
    (h : X ∈ layer φ n) (hm : missing φ X ≤ m) : X ∈ layer φ m := by
  induction m generalizing n X with
  | zero =>
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (subset_base_of_mem_layer h),
      missing_eq_zero.mp (Nat.le_zero.mp hm)⟩
  | succ m ih =>
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (subset_base_of_mem_layer h),
      fun ψ hψ hX => ?_⟩
    obtain ⟨k, Y, hY, hXY, hψY⟩ := exists_of_mem_layer h hψ hX
    exact ⟨Y, ih hY (Nat.le_of_lt_succ (hXY.missing_lt.trans_le hm)), hXY, hψY⟩

/-- The worlds of the countermodel for `φ`. -/
def worlds (φ : Formula Atom) : Finset (Finset (Formula Atom)) :=
  layer φ (boxed φ).card

theorem mem_worlds_iff {φ : Formula Atom} {X : Finset (Formula Atom)} :
    X ∈ worlds φ ↔ ∃ n, X ∈ layer φ n :=
  ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => mem_layer_of_missing_le h (Finset.card_filter_le _ _)⟩

/-- The frame of the countermodel for `φ`. -/
def counterFrame (φ : Formula Atom) : Frame (worlds φ) := ⟨fun X Y => Sees φ X.1 Y.1⟩

theorem transitive_counterFrame (φ : Formula Atom) : (counterFrame φ).Transitive :=
  fun _ _ _ hXY hYZ => ⟨fun ψ hψ hX => hYZ.1 ψ hψ (hXY.1 ψ hψ hX).1,
    let ⟨ψ, hψ, hY, hX⟩ := hXY.2
    ⟨ψ, hψ, (hYZ.1 ψ hψ hY).1, hX⟩⟩

theorem irreflexive_counterFrame (φ : Formula Atom) : Irreflexive (counterFrame φ) :=
  fun _ h => lt_irrefl _ h.missing_lt

/-- In the countermodel, truth at a world is what the world says. -/
theorem holds_counterFrame_iff {φ ψ : Formula Atom} (hbase : base ψ ⊆ base φ)
    (X : worlds φ) :
    Holds (counterFrame φ) (fun X a => .atom a ∈ X.1) X ψ ↔ peval X.1 ψ = true := by
  have hbox : ∀ (χ : Formula Atom) (X : worlds φ), χ ∈ boxed φ →
      (.box χ ∈ X.1 ↔ ∀ Y, (counterFrame φ).access X Y → peval Y.1 χ = true) := by
    refine fun χ X hχ => ⟨fun hX Y hXY => (hXY.1 χ hχ hX).2, fun h => by_contra fun hX => ?_⟩
    obtain ⟨n, Y, hY, hXY, hχY⟩ := exists_of_mem_layer X.2 hχ hX
    have := h ⟨Y, mem_worlds_iff.mpr ⟨n, hY⟩⟩ hXY
    exact Bool.false_ne_true (hχY.symm.trans this)
  induction ψ generalizing X with
  | atom a => simp [Holds, peval]
  | falsum => simp [Holds, peval]
  | imp ψ χ ihψ ihχ =>
    refine (imp_congr (ihψ (Finset.union_subset_left hbase) X)
      (ihχ (Finset.union_subset_right hbase) X)).trans ?_
    simp [peval, imp_iff_not_or]
  | box ψ ih =>
    have hψ : ψ ∈ boxed φ := mem_boxed.mpr (hbase (Finset.mem_insert_self _ _))
    have := ih (base_subset_of_mem_boxed hψ)
    simp only [Holds, this, peval, decide_eq_true_iff, hbox ψ X hψ]
  | diamond ψ ih =>
    have hψ : neg ψ ∈ boxed φ := mem_boxed.mpr (hbase (Finset.mem_insert_self _ _))
    have := ih ((Finset.subset_insert _ _).trans hbase)
    simp only [Holds, this, peval, decide_eq_true_iff, hbox (neg ψ) X hψ, peval_neg]
    simp

/-! ### Derivations from failure of the construction -/

/-- An assignment that lies in no layer is refuted by a theorem of GL. -/
theorem exists_proves_of_notMem_layer {φ : Formula Atom} {n : ℕ} {X : Finset (Formula Atom)}
    (hX : X ⊆ base φ) (hn : missing φ X ≤ n) (h : X ∉ layer φ n) :
    ∃ θ, Proves θ ∧ ∀ v, BoolVal v → v θ → ¬ ∀ ξ ∈ base φ, v ξ ↔ ξ ∈ X := by
  classical
  induction n generalizing X with
  | zero =>
    exact absurd (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hX, missing_eq_zero.mp (Nat.le_zero.mp hn)⟩) h
  | succ n ih =>
    -- A false box `□χ` that no world of the previous layer refutes.
    obtain ⟨χ, hχ, hχX, hall⟩ : ∃ χ ∈ boxed φ, .box χ ∉ X ∧
        ∀ Y ∈ layer φ n, Sees φ X Y → peval Y χ = true := by
      by_contra hno
      push Not at hno
      refine h (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hX, fun χ hχ hχX => ?_⟩)
      obtain ⟨Y, hY, hXY, hne⟩ := hno χ hχ hχX
      exact ⟨Y, hY, hXY, Bool.not_eq_true _ ▸ hne⟩
    have : Nonempty (Formula Atom) := ⟨.falsum⟩
    choose! θ hθ hθ' using fun Y (hY : Y ⊆ base φ ∧ missing φ Y ≤ n ∧ Y ∉ layer φ n) =>
      ih hY.1 hY.2.1 hY.2.2
    let L := ((boxed φ).filter fun ψ => .box ψ ∈ X).toList
    have hL : ∀ ψ, ψ ∈ L ↔ ψ ∈ boxed φ ∧ .box ψ ∈ X := by simp [L]
    let bad := (base φ).powerset.filter fun Y => missing φ Y ≤ n ∧ Y ∉ layer φ n
    have hbad : ∀ Y, Y ∈ bad ↔ Y ⊆ base φ ∧ missing φ Y ≤ n ∧ Y ∉ layer φ n := by simp [bad]
    have key : Proves (impList (L.map fun ψ => conj (.box ψ) ψ) (.imp (.box χ) χ)) := by
      refine .of_list (bad.toList.map θ ++ duals φ) ?_ fun v hv hH => ?_
      · intro ψ hψ
        rcases List.mem_append.mp hψ with hψ | hψ
        · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hψ
          exact hθ Y ((hbad Y).mp (Finset.mem_toList.mp hY))
        · exact proves_of_mem_duals hψ
      rw [List.forall_mem_append] at hH
      rw [hv.impList_iff, hv.imp_iff]
      intro hvL hvχ
      -- `Y` is the assignment that `v` gives.
      let Y := (base φ).filter v
      have hpeval : ∀ ψ ∈ boxed φ, (peval Y ψ = true ↔ v ψ) := fun ψ hψ =>
        peval_filter_iff hv (base_subset_of_mem_boxed hψ) fun ξ hξ =>
          hH.2 ξ (duals_subset_of_mem_boxed hψ hξ)
      have hXY : Sees φ X Y := by
        refine ⟨fun ψ hψ hψX => ?_,
          χ, hχ, Finset.mem_filter.mpr ⟨mem_boxed.mp hχ, hvχ⟩, hχX⟩
        have := (hv.conj_iff _ _).mp (hvL _ (List.mem_map.mpr ⟨ψ, (hL ψ).mpr ⟨hψ, hψX⟩, rfl⟩))
        exact ⟨Finset.mem_filter.mpr ⟨mem_boxed.mp hψ, this.1⟩, (hpeval ψ hψ).mpr this.2⟩
      by_cases hY : Y ∈ layer φ n
      · exact (hpeval χ hχ).mp (hall Y hY hXY)
      · have hY' : Y ⊆ base φ ∧ missing φ Y ≤ n ∧ Y ∉ layer φ n :=
          ⟨Finset.filter_subset _ _, Nat.le_of_lt_succ (hXY.missing_lt.trans_le hn), hY⟩
        refine absurd (fun ξ hξ => ?_) (hθ' Y hY' v hv (hH.1 _ (List.mem_map.mpr
          ⟨Y, Finset.mem_toList.mpr ((hbad Y).mpr hY'), rfl⟩)))
        simp [Y, hξ]
    refine ⟨impList (L.map .box) (.box χ), key.box_impList.of₂ (.loeb χ) fun v hv h₁ h₂ => ?_,
      fun v hv hθv hvX => hχX ?_⟩
    · rw [hv.impList_iff] at h₁ ⊢
      exact fun h => (hv.imp_iff _ _).mp h₂ (h₁ h)
    · refine (hvX _ (mem_boxed.mp hχ)).mp ((hv.impList_iff _ _).mp hθv fun ψ hψ => ?_)
      obtain ⟨ψ, hψL, rfl⟩ := List.mem_map.mp hψ
      have := (hL ψ).mp hψL
      exact (hvX _ (mem_boxed.mp this.1)).mpr this.2

/-- A formula is a theorem of GL if and only if it is true at all worlds of its countermodel
construction. -/
theorem proves_iff_forall_worlds {φ : Formula Atom} :
    Proves φ ↔ ∀ X ∈ worlds φ, peval X φ = true := by
  classical
  constructor
  · intro h X hX
    have hGL := isGL_of_finite (transitive_counterFrame φ) (irreflexive_counterFrame φ)
    exact (holds_counterFrame_iff subset_rfl ⟨X, hX⟩).mp (h.sound hGL _ _)
  · intro h
    have : Nonempty (Formula Atom) := ⟨.falsum⟩
    choose! θ hθ hθ' using fun X (hX : X ⊆ base φ ∧ X ∉ worlds φ) =>
      exists_proves_of_notMem_layer hX.1 (Finset.card_filter_le _ _) hX.2
    let bad := (base φ).powerset.filter fun Y => Y ∉ worlds φ
    have hbad : ∀ Y, Y ∈ bad ↔ Y ⊆ base φ ∧ Y ∉ worlds φ := by simp [bad]
    refine .of_list (bad.toList.map θ ++ duals φ) ?_ fun v hv hH => ?_
    · intro ψ hψ
      rcases List.mem_append.mp hψ with hψ | hψ
      · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hψ
        exact hθ Y ((hbad Y).mp (Finset.mem_toList.mp hY))
      · exact proves_of_mem_duals hψ
    rw [List.forall_mem_append] at hH
    let Y := (base φ).filter v
    rw [← peval_filter_iff hv subset_rfl hH.2]
    refine h Y (by_contra fun hY => ?_)
    have hY' : Y ⊆ base φ ∧ Y ∉ worlds φ := ⟨Finset.filter_subset _ _, hY⟩
    refine absurd (fun ξ hξ => ?_) (hθ' Y hY' v hv (hH.1 _ (List.mem_map.mpr
      ⟨Y, Finset.mem_toList.mpr ((hbad Y).mpr hY'), rfl⟩)))
    simp [Y, hξ]

/-- **Theoremhood in GL is decidable.** -/
instance decidableProves (φ : Formula Atom) : Decidable (Proves φ) :=
  decidable_of_iff _ proves_iff_forall_worlds.symm

end Assignments

/-! ### Completeness -/

/-- Validity is carried along an equivalence of worlds. -/
theorem valid_of_equiv {World' : Type*} (e : World ≃ World') {F : Frame World} {φ : Formula Atom}
    (h : Valid (⟨fun a b => F.access (e.symm a) (e.symm b)⟩ : Frame World') φ) : Valid F φ := by
  intro V w
  have key : ∀ (ψ : Formula Atom) (a : World'),
      Holds ⟨fun a b => F.access (e.symm a) (e.symm b)⟩ (fun a => V (e.symm a)) a ψ ↔
        Holds F V (e.symm a) ψ := by
    intro ψ
    induction ψ with
    | atom a => exact fun _ => Iff.rfl
    | falsum => exact fun _ => Iff.rfl
    | imp ψ χ ih₁ ih₂ => exact fun a => imp_congr (ih₁ a) (ih₂ a)
    | box ψ ih => exact fun a => e.symm.forall_congr fun b => imp_congr Iff.rfl (ih b)
    | diamond ψ ih => exact fun a => e.symm.exists_congr fun b => and_congr Iff.rfl (ih b)
  simpa using (key φ (e w)).mp (h _ (e w))

/-- **Completeness of GL for finite frames** (Segerberg). A formula is a theorem of GL if and only
if it is valid on all finite transitive irreflexive frames. -/
theorem proves_iff_valid_finite {φ : Formula Atom} :
    Proves φ ↔ ∀ (n : ℕ) (F : Frame (Fin n)), F.Transitive → Irreflexive F → Valid F φ := by
  classical
  refine ⟨fun h n F ht hi => h.sound (isGL_of_finite ht hi), fun h => ?_⟩
  refine proves_iff_forall_worlds.mpr fun X hX => ?_
  refine (holds_counterFrame_iff subset_rfl ⟨X, hX⟩).mp (valid_of_equiv
    (Fintype.equivFin (worlds φ)) (h _ _ ?_ ?_) _ _)
  · exact fun a b c hab hbc => transitive_counterFrame φ _ _ _ hab hbc
  · exact fun a ha => irreflexive_counterFrame φ _ ha

/-- **Completeness of GL.** A formula is a theorem of GL if and only if it is valid on all GL
frames. The worlds may be taken from any universe. -/
theorem proves_iff_valid {φ : Formula Atom} :
    Proves φ ↔ ∀ (World : Type u) (F : Frame World), IsGL F → Valid F φ := by
  refine ⟨fun h World F hF => h.sound hF, fun h => proves_iff_valid_finite.mpr fun n F ht hi => ?_⟩
  refine valid_of_equiv Equiv.ulift.{u}.symm (h _ _ (isGL_of_finite ?_ ?_))
  · exact fun a b c hab hbc => ht _ _ _ hab hbc
  · exact fun a ha => hi _ ha

/-! ### Rules that completeness makes available -/

/-- A frame with a new world below it, which sees all the others. -/
def addRoot (F : Frame World) : Frame (Option World) where
  access
    | none, some _ => True
    | some w, some v => F.access w v
    | _, none => False

theorem isGL_addRoot [Finite World] {F : Frame World} (h : IsGL F) : IsGL (addRoot F) := by
  refine isGL_of_finite ?_ ?_
  · rintro (_ | w) (_ | v) (_ | u) h₁ h₂
    all_goals first
      | exact False.elim h₁
      | exact False.elim h₂
      | trivial
      | exact h.transitive w v u h₁ h₂
  · rintro (_ | w) hw
    exacts [hw, h.not_access_self w hw]

/-- Two frames side by side. -/
def sumFrame {World' : Type*} (F : Frame World) (G : Frame World') : Frame (World ⊕ World') where
  access
    | .inl w, .inl v => F.access w v
    | .inr w, .inr v => G.access w v
    | _, _ => False

theorem isGL_sumFrame {World' : Type*} [Finite World] [Finite World'] {F : Frame World}
    {G : Frame World'} (hF : IsGL F) (hG : IsGL G) : IsGL (sumFrame F G) := by
  refine isGL_of_finite ?_ ?_
  · rintro (w | w) (v | v) (u | u) h₁ h₂
    all_goals first
      | exact False.elim h₁
      | exact False.elim h₂
      | exact hF.transitive w v u h₁ h₂
      | exact hG.transitive w v u h₁ h₂
  · rintro (w | w) hw
    exacts [hF.not_access_self w hw, hG.not_access_self w hw]

/-- If `f` maps the worlds of `F` into `G` such that `f w` sees exactly the images of the worlds
that `w` sees, then truth at `f w` in `G` is truth at `w` in `F`. -/
theorem holds_comp_iff {World' : Type*} {F : Frame World} {G : Frame World'} (f : World → World')
    (hf : ∀ w v', G.access (f w) v' ↔ ∃ v, F.access w v ∧ f v = v')
    (V : Valuation World' Atom) (w : World) (φ : Formula Atom) :
    Holds G V (f w) φ ↔ Holds F (fun w => V (f w)) w φ := by
  induction φ generalizing w with
  | atom a => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | box φ ih => simp only [Holds, hf, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ih]
  | diamond φ ih =>
    simp only [Holds, hf]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hφ⟩
      exact ⟨v, hv, (ih v).mp hφ⟩
    · exact fun ⟨v, hv, hφ⟩ => ⟨f v, ⟨v, hv, rfl⟩, (ih v).mpr hφ⟩

/-- **The modal disjunction property** of GL: if `□φ ∨ □ψ` is a theorem, then `φ` or `ψ` is. The
proof puts a common root below two countermodels. -/
theorem proves_or_of_proves_box_disj_box {φ ψ : Formula Atom}
    (h : Proves (disj (.box φ) (.box ψ))) : Proves φ ∨ Proves ψ := by
  by_contra hno
  rw [not_or, proves_iff_valid_finite, proves_iff_valid_finite] at hno
  simp only [Valid, not_forall] at hno
  obtain ⟨⟨n, F, htF, hiF, V, w, hw⟩, m, G, htG, hiG, V', w', hw'⟩ := hno
  let H := addRoot (sumFrame F G)
  let U : Valuation (Option (Fin n ⊕ Fin m)) Atom := fun
    | none => fun _ => False
    | some (.inl w) => V w
    | some (.inr w) => V' w
  have hF : ∀ v, Holds H U (some (.inl v)) φ ↔ Holds F V v φ := fun v =>
    holds_comp_iff (F := F) (G := H) (fun v => some (.inl v)) (by
      rintro a (_ | b | b) <;> simp [H, addRoot, sumFrame]) U v φ
  have hG : ∀ v, Holds H U (some (.inr v)) ψ ↔ Holds G V' v ψ := fun v =>
    holds_comp_iff (F := G) (G := H) (fun v => some (.inr v)) (by
      rintro a (_ | b | b) <;> simp [H, addRoot, sumFrame]) U v ψ
  have hH : IsGL H := isGL_addRoot (isGL_sumFrame (isGL_of_finite htF hiF) (isGL_of_finite htG hiG))
  have := h.sound hH U none
  rw [(boolVal_holds H U none).disj_iff] at this
  rcases this with this | this
  · exact hw ((hF w).mp (this _ trivial))
  · exact hw' ((hG w').mp (this _ trivial))

/-- `□φ` is a theorem of GL if and only if `φ` is. -/
theorem proves_box_iff {φ : Formula Atom} : Proves (.box φ) ↔ Proves φ :=
  ⟨fun h => (proves_or_of_proves_box_disj_box (h.of₁ (ψ := disj (.box φ) (.box φ)) fun v hv => by
    rw [hv.disj_iff]; tauto)).elim id id, .nec⟩

/-! ### Failure of compactness -/

/-- The formulas `◇p₀` and `□(pₙ → ◇pₙ₊₁)` for all `n`. Together they describe an infinite chain. -/
def chainTheory : Set (Formula ℕ) :=
  {φ | φ = .diamond (.atom 0) ∨ ∃ n, φ = .box (.imp (.atom n) (.diamond (.atom (n + 1))))}

/-- The first `n` formulas of the chain, with `◇p₀`, are true at the first world of a finite
strict linear order. -/
theorem holds_chain (n : ℕ) :
    let F : Frame (Fin (n + 2)) := ⟨fun w v => w < v⟩
    let V : Valuation (Fin (n + 2)) ℕ := fun w a => w.val = a + 1
    Holds F V 0 (.diamond (.atom 0)) ∧
      ∀ k < n, Holds F V 0 (.box (.imp (.atom k) (.diamond (.atom (k + 1))))) := by
  refine ⟨⟨1, Fin.lt_def.mpr (by simp), by simp [Holds]⟩, fun k hk v _ hv => ?_⟩
  exact ⟨⟨k + 2, by omega⟩, Fin.lt_def.mpr (by have : v.val = k + 1 := hv; simp; omega), rfl⟩

/-- **GL is not compact.** Every finite part of `chainTheory` is true at a world of a finite GL
frame. -/
theorem finite_satisfiable_chainTheory (Δ : Set (Formula ℕ)) (hΔ : Δ ⊆ chainTheory)
    (hfin : Δ.Finite) :
    ∃ (n : ℕ) (F : Frame (Fin n)) (V : Valuation (Fin n) ℕ) (w : Fin n),
      IsGL F ∧ ∀ φ ∈ Δ, Holds F V w φ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ φ ∈ Δ, φ = .diamond (.atom 0) ∨
      ∃ k < n, φ = .box (.imp (.atom k) (.diamond (.atom (k + 1)))) := by
    induction Δ, hfin using Set.Finite.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert φ Δ _ _ ih =>
      obtain ⟨n, hn⟩ := ih ((Set.subset_insert _ _).trans hΔ)
      rcases hΔ (Set.mem_insert φ Δ) with h | ⟨k, h⟩
      · refine ⟨n, fun ψ hψ => ?_⟩
        rcases hψ with rfl | hψ
        exacts [.inl h, hn ψ hψ]
      · refine ⟨max n (k + 1), fun ψ hψ => ?_⟩
        rcases hψ with rfl | hψ
        · exact .inr ⟨k, by omega, h⟩
        · exact (hn ψ hψ).imp_right fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩
  refine ⟨n + 2, ⟨fun w v => w < v⟩, fun w a => w.val = a + 1, 0,
    isGL_of_finite (fun _ _ _ => lt_trans) fun w => lt_irrefl w, fun φ hφ => ?_⟩
  rcases hn φ hφ with rfl | ⟨k, hk, rfl⟩
  exacts [(holds_chain n).1, (holds_chain n).2 k hk]

/-- The whole of `chainTheory` is not true at any world of any GL frame. -/
theorem not_satisfiable_chainTheory {F : Frame World} (hF : IsGL F) (V : Valuation World ℕ)
    (w : World) : ¬ ∀ φ ∈ chainTheory, Holds F V w φ := by
  intro h
  obtain ⟨v, ⟨hwv, n, hn⟩, hlast⟩ := hF.converselyWellFounded.exists_last
    (P := fun v => F.access w v ∧ ∃ n, V v n)
    (let ⟨v, hwv, hv⟩ := h _ (.inl rfl); ⟨v, hwv, 0, hv⟩)
  obtain ⟨u, hvu, hu⟩ := h _ (.inr ⟨n, rfl⟩) v hwv hn
  exact hlast u hvu ⟨hF.transitive w v u hwv hvu, n + 1, hu⟩

end ProvabilityLogic
