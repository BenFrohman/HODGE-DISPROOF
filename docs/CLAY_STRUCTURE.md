<!-- Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0. -->
# ClayStructure typeclass

**Author:** Benjamin Stanley Frohman (@BenFrohman)
**License:** Apache-2.0
The rational Hodge conjecture remains open.

Abstract `Datum` parameters are constrained by a typeclass that admits only
smooth complex projective varieties with a geometric cycle-class map.

```lean
class ClayStructure (X : Variety) (k : Nat) where
  CH : Type
  H2k : Type
  OffDiag : Type
  cl : CH → H2k
  obstruction : H2k → OffDiag
  isHodge : H2k → Prop
  cl_lands_in_Hodge : ∀ z, isHodge (cl z)
```

Effects:

- `zeroCycle` is a `Datum`, not a `ClayStructure`, and no instance of `ClayStructure` is declared.
- A Clay disproof term must be `ClayDisproofTermOn`, which demands `[ClayStructure X k]`.
- The fields of `ClayStructure` carry no laws tying them to `Variety`, so the class does not by itself
  exclude mock data: a structure with `CH`, `H2k` chosen freely can be written. The class is a naming
  convention, not a proof that mock data is rejected. (`Hodge/ClayStructure.lean` is a legacy module
  that lake does not build.)

What this does not do:

- It does not construct `X`, `CH`, or `cl_X`.
- It does not inhabit `ClayDisproofTermOn`.
- Mathlib 4.22 still has no schemes, Chow groups, or Hodge decomposition over `C`.

The typeclass is a compile-time firewall, not a Millennium close.
