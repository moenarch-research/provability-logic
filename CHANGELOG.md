# Changelog

## 0.2.0

* Uses modal-logic 0.2.0. What this library had a second time is gone.
* `Proves φ` is an abbreviation of `ModalLogic.KProves (Set.range loeb) φ`: derivability in K with the instances of Löb's scheme as additional axioms. The theorems are the same as before.
  * `Proves.taut`, `Proves.axiomK`, `Proves.loeb`, `Proves.dual`, `Proves.mp` and `Proves.nec` are now theorems. An `induction` or `cases` on a derivation has the cases of `KProves`: `ax` takes the place of `loeb`, and its hypothesis is `φ ∈ Set.range loeb`.
  * `Proves.of₁`, `of₂`, `of₃`, `trans`, `box_mono` and `box_congr` are those of `KProves`. With `h : Proves φ`, `h.of₁` still works. The full names are now `ModalLogic.KProves.of₁` and so on, and the results have the type `KProves (Set.range loeb) _`. To apply a theorem in the namespace `Proves` to them with a dot, state the type `Proves _` first.
  * Instead of `Proves.box_conj_left`, `Proves.box_conj_right` and `Proves.box_conj` there is the equivalence `ModalLogic.KProves.box_conj_iff`.
* Moved to the namespace `ModalLogic`: `IsBoolean`, `IsTautology`, `BoolVal`, `Tautology`, `boolVal_holds`, and `decidableHolds`, `valid_iff_forall_bool`, `decidableValid`.
* Moved to the namespace `ModalLogic.Formula`: `verum`, `disj`, `biimp`, `impList`, `subst`.
* The module `ProvabilityLogic.Decide` is gone. Import `ModalLogic.Decide`; `import ProvabilityLogic` does not include it.
* `valid_of_equiv` states its hypothesis with `ModalLogic.Frame.comap`.
* Tests for every definition, and docstrings for the theorems.

## 0.1.0

First version.
