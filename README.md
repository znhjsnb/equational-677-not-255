# Equation 677 Does Not Imply Equation 255 in General Magmas

A standalone, zero-dependency Lean 4 (`v4.36.0`, core `Init` only) formalization proving that
magma **Equation 677** does not imply **Equation 255** in general (unrestricted) magmas,
witnessed by an explicit infinite counterexample on `Nat`:

- **Equation 677**: $\forall x\, y,\; x = y \diamond (x \diamond ((y \diamond x) \diamond y))$
- **Equation 255**: $\forall x,\; x = ((x \diamond x) \diamond x) \diamond x$

The declarations in `Challenge.lean` match the theorem type and defining expressions of
`EquationalTheories_677_255.Equation677_not_implies_Equation255` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Other/EquationalTheories_677_255.lean`,
commit `599cfdfc8758de33186b134b3da34563305b7e9c`), differing only in documentation comments,
whitespace, and upstream project attributes.

> **Scope note:** This formalization establishes the unrestricted non-implication via an
> **infinite counterexample witnessed on `Nat`** only. It does **not** address the open
> finite-magma problem (`Finite.Equation677_implies_Equation255`, Equational Theories Project
> Problem 8.1).

## Proof Overview

`Solution.lean` builds a classical well-founded recursive countermodel `(Nat, f)` using `Classical.em` and `Classical.choose` without Mathlib dependencies:

1. **Strictly increasing pairing function `p : Nat → Nat → Nat`**:
   `p a b = (a + b) * (a + b) + (a + b) + a + 1`, proved injective and strictly larger than both arguments (`a < p a b` and `b < p a b`).
2. **Well-founded recursive operation `f : Nat → Nat → Nat`**:
   Defined by strong recursion on the second argument `b` (`WellFounded.fix Nat.lt_wfRel.wf`).
   At `(a, b)`, if there exists `t < b` with `a < b` such that `b = p t (f (f a t) a)`, then `f a b` decodes to `t`; otherwise `f a b = p a b`.
3. **Verification of Equation 677 and Refutation of Equation 255**:
   - Case analysis on the ordering invariants shows that `f x (f (f y x) y)` always falls in the default pairing branch `p x (f (f y x) y)`, so `f y (f x (f (f y x) y))` decodes directly back to `x`.
   - For `Equation255`, if `f (f (f 0 0) 0) 0 = 0`, either branch of `f _ 0 = 0` forces `0 < 0`, contradiction.

## Local & Palomar Verification

```bash
python3 scripts/check-lean-sources.py
lake --wfail build
./scripts/verify-comparator.sh
```

Prepared for submission to the [Palomar Registry](https://submit.palomar-registry.org/).

## License

Apache-2.0 (see `LICENSE`).
