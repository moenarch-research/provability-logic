/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ModalLogic.Decide
import ProvabilityLogic

/-!
# This sentence is provable

Mathematics can talk about its own proofs. In a theory such as Peano arithmetic there are formulas
that say “this statement has a proof in Peano arithmetic”, and there are even sentences that speak
about themselves. Here are three of them:

* **G**: “I am not provable.”
* **H**: “I am provable.”
* **L**: “If I am provable, then Santa Claus exists.”

Is H provable? It sounds harmless, and it could be right or wrong. Does L prove that Santa Claus
exists? These questions look like riddles, but they have definite answers. **Provability logic**
finds them with a few rules, and with a computer if one likes.

It uses the language of modal logic. `□ p` is read as “`p` is provable”. So G satisfies
`p ↔ ¬□p`, H satisfies `p ↔ □p`, and L satisfies `p ↔ (□p → q)`, where `q` is about Santa Claus.
-/

namespace ProvabilityLogicTest.Tour

open ProvabilityLogic ModalLogic Formula

abbrev p : Formula (Fin 2) := .atom 0

abbrev q : Formula (Fin 2) := .atom 1

/-!
# Provable does not provably mean true

The logic is called **GL**, after Gödel and Löb. Besides the laws of propositional logic it has
two axioms and one rule for the box:

* `□(p → q) → (□p → □q)`: what follows from provable statements is provable;
* `□(□p → p) → □p`: Löb's axiom, to which we come back;
* from a theorem `p` infer `□p`: what has been proved is provable.

One would expect a third axiom, `□p → p`: “what is provable is true”. It is missing on purpose. In
GL one cannot derive it. We shall see that under two assumptions a consistent theory cannot prove it
about itself.

`Proves φ` says that `φ` is a theorem of GL. The library contains a decision procedure for it, so
Lean can answer such questions with `decide`.
-/

/-- What is provable is provably provable. This follows from the axioms. -/
example : Proves (.imp (.box p) (.box (.box p))) := by decide +kernel

/-- “What is provable is true” is not a theorem. -/
example : ¬ Proves (.imp (.box p) p) := by decide +kernel

/-!
# The three riddles, decided

A self-referential sentence comes with a premise: it is provable that the sentence is equivalent
to what it says about itself. So “H is provable” becomes the formula `□(p ↔ □p) → □p`.
-/

/-- H, “I am provable”, is provable, whatever the sentence looks like in detail. -/
example : Proves (.imp (.box (biimp p (.box p))) (.box p)) := by decide +kernel

/-- G, “I am not provable”, is provably equivalent to “falsity is not provable”. So G states that
the theory is consistent. -/
example : Proves (.imp (.box (biimp p (neg (.box p))))
    (.box (biimp p (neg (.box .falsum))))) := by decide +kernel

/-- L, “If I am provable, then `q`”, is provably equivalent to “if `q` is provable, then `q`”. -/
example : Proves (.imp (.box (biimp p (.imp (.box p) q)))
    (.box (biimp p (.imp (.box q) q)))) := by decide +kernel

/-- One cannot conclude that `q` is provable. Santa Claus gains nothing. -/
example : ¬ Proves (.imp (.box (biimp p (.imp (.box p) q))) (.box q)) := by
  decide +kernel

/-!
In all three cases the self-reference can be removed. H is equivalent to any theorem, G to `¬□⊥`,
and L to `□q → q`, and none of these mentions `p`.

# A staircase explains the laws

Why these laws? As in all modal logic there is a picture with worlds and arrows. Here the picture is
a staircase that one can only walk down. A statement is “provable” on a step if it is true on all
lower steps.

```figure
s3 (0,0) "3" "G true"
s2 (1.2,0.5) "2" "G true"
s1 (2.4,1) "1" "G true"
s0 (3.6,1.5) "0" "G false" .mark
s3 -> s2
s2 -> s1
s1 -> s0
caption: Each step sees all lower steps; only the arrows to the next one are drawn. On step 0
everything counts as provable, even falsity, because there are no lower steps.
```

Now the sentence G can be computed from below. On step 0 it is provable for want of lower steps,
so what it says is false. On step 1 it is not provable, because it is false on step 0. So it is
true on step 1, and by the same argument on all higher ones. For H one finds “true” everywhere.
-/

def staircase : Frame (Fin 4) := ⟨fun n m => m < n⟩

instance : DecidableRel staircase.access :=
  fun n m => inferInstanceAs (Decidable (m < n))

/-- With G true everywhere except on step 0, `p ↔ ¬□p` holds on every step. -/
example : ∀ n, Holds staircase (fun n _ => n ≠ 0) n (biimp p (neg (.box p))) := by
  decide

/-- With H true everywhere, `p ↔ □p` holds on every step. -/
example : ∀ n, Holds staircase (fun _ _ => True) n (biimp p (.box p)) := by decide

/-!
There are no other solutions. That is `fixedPoint_unique`: if `p` occurs in `φ` only inside boxes
and diamonds, then on such a frame at most one choice for `p` makes `p ↔ φ` true everywhere.

Which frames are “such frames”? Those in which one can go two steps at once (transitive), and in
which no walk goes on forever. They are exactly the frames on which Löb's axiom is valid:
-/

example {World : Type} (F : Frame World) : IsGL F ↔ Valid F (loeb (.atom ())) :=
  isGL_iff_valid_loeb F

example {World : Type} (F : Frame World) :
    ConverselyWellFounded F ↔ ¬ ∃ s : ℕ → World, ∀ n, F.access (s n) (s (n + 1)) :=
  converselyWellFounded_iff_no_ascending

/-!
And GL proves every formula that is valid on all of these frames. This is the **completeness
theorem**. It
is enough to look at finite frames, where the condition is easier to state: transitive, and no
world sees itself. The decision procedure rests on the same proof.
-/

example (φ : Formula (Fin 2)) :
    Proves φ ↔
      ∀ (n : ℕ) (F : Frame (Fin n)), F.Transitive → Irreflexive F → Valid F φ :=
  proves_iff_valid_finite

/-!
# From the box back to a theory

So far `□` obeyed rules that we laid down. What do they say about a real theory? Let `T` be a theory
in classical logic, and let `box A` be its sentence “`A` is provable”. The library assumes two
things:

* `HBL`, the three **derivability conditions**: what `T` proves, it proves to be provable; it knows
  that provability is closed under modus ponens; and it knows the first condition.
* `HasLoebSentences`: for every `A` there is a sentence L as above, “if I am provable, then `A`”.

Then **Löb's theorem** holds. If `T` proves “if `A` is provable, then `A`”, it proves `A`.
-/

example {S : Type} {T : Theory S} {box : S → S}
    (h : T.HBL box) (l : T.HasLoebSentences box)
    {A : S} (hA : T.Provable (T.imp (box A) A)) : T.Provable A :=
  Theory.loeb_theorem h l hA

/-!
So a theory vouches for its own proof of `A` only where it proves `A` anyway. Take falsity for `A`.
“If falsity is provable, then falsity” is the same as “falsity is not provable”, the consistency of
`T`. If `T` proved that, it would prove falsity. This is **Gödel's second incompleteness theorem**:
-/

example {S : Type} {T : Theory S} {box : S → S}
    (h : T.HBL box) (l : T.HasLoebSentences box)
    (consistent : T.Consistent) : ¬ T.Provable (T.con box) :=
  Theory.second_incompleteness h l consistent

/-!
Moreover, everything that GL proves holds in every such theory, whatever sentences one puts for `p`
and `q`: `Proves.arithmetical_soundness`. So what GL has just derived about G,
H and L holds there too.

Two things are not proved here. That Peano arithmetic satisfies the two assumptions is a long and
well-known piece of work about coding proofs by numbers. And Solovay's theorem says that GL is
complete for Peano arithmetic, so that no law of provability is missing. The section “Related work”
names a project that has proved both.
-/

end ProvabilityLogicTest.Tour
