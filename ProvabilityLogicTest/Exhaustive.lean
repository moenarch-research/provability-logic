/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ProvabilityLogic

/-! The decision procedure for GL against a search through finite frames, for all formulas of small
size. -/

namespace ProvabilityLogicTest.Exhaustive

open ProvabilityLogic ModalLogic Formula

/-- The frame given by a relation with values in `Bool`. -/
def frameOf {n : ℕ} (r : Fin n → Fin n → Bool) : Frame (Fin n) := ⟨fun w v => r w v = true⟩

instance {n : ℕ} (r : Fin n → Fin n → Bool) : DecidableRel (frameOf r).access :=
  fun w v => inferInstanceAs (Decidable (r w v = true))

/-- The relation on `Fin n` whose graph is given by the bits of a number. -/
def rel (n code : ℕ) (w v : Fin n) : Bool := code.testBit (w.val * n + v.val)

/-- The transitive relations on `Fin n` that go from smaller to larger numbers. Every finite
transitive irreflexive frame is isomorphic to one of these. -/
def strictOrders (n : ℕ) : List (Fin n → Fin n → Bool) :=
  let pairs := (List.range (n * n)).filter fun k => k / n < k % n
  let codes := pairs.foldl (fun cs k => cs ++ cs.map (· + 2 ^ k)) [0]
  (codes.map (rel n)).filter fun r => decide (∀ w v u : Fin n, r w v → r v u → r w u)

/-- Validity of a formula with one atom on each of the given frames. The valuations are the subsets
of the worlds, given by the bits of a number. -/
def validOn (frames : List ((n : ℕ) × (Fin n → Fin n → Bool))) (φ : Formula Unit) : Bool :=
  frames.all fun ⟨n, r⟩ => (List.range (2 ^ n)).all fun c =>
    decide (∀ w : Fin n, Holds (frameOf r) (fun w _ => c.testBit w.val = true) w φ)

/-- Formulas with one atom and at most the given depth. -/
def formulas : ℕ → List (Formula Unit)
  | 0 => [.atom (), .falsum]
  | n + 1 => formulas n ++ (formulas n).flatMap (fun φ => [.box φ, .diamond φ]) ++
      (formulas n).flatMap fun φ => (formulas n).map (.imp φ)

#guard (formulas 1).length = 10
#guard (formulas 2).length = 130

/-- All the frames for the search. -/
def frames : List ((n : ℕ) × (Fin n → Fin n → Bool)) :=
  [1, 2, 3, 4].flatMap fun n => (strictOrders n).map fun r => ⟨n, r⟩

#guard frames.length = 1 + 2 + 7 + 40

/-- The decision procedure agrees with the search. -/
def agrees (φ : Formula Unit) : Bool := decide (Proves φ) == validOn frames φ

/-! All formulas of depth two, Löb's scheme for them, and their implications to formulas of depth
one. -/

#guard (formulas 2).all agrees
#guard (formulas 2).all fun φ => agrees (loeb φ)
#guard (formulas 2).all fun φ => (formulas 1).all fun ψ => agrees (.imp φ ψ)
#guard (formulas 1).all fun φ => (formulas 1).all fun ψ =>
  agrees (.box (.imp (.box φ) (.box ψ))) && agrees (disj (.box φ) (.box ψ))

/-- Neither answer is constant. -/
example : (formulas 1).map (fun φ => decide (Proves φ)) =
    [false, false, false, false, false, false, true, false, true, true] := by decide +kernel

/-- Löb's scheme is a theorem for all formulas of depth at most one, and the reflection scheme only
for those that are theorems themselves. -/
example : ((formulas 1).all fun φ => decide (Proves (loeb φ)) &&
    (decide (Proves (.imp (.box φ) φ)) == decide (Proves φ))) = true := by decide +kernel

end ProvabilityLogicTest.Exhaustive
