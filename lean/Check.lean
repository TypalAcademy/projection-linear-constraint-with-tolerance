/-
A final check of the two main results. After `lake build`, run

  lake env lean Check.lean

Lean lists the axioms that each result rests on. You should see only `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms used throughout Mathlib.
A proof with a gap would list `sorryAx` instead.
-/
import ProjectionTolerance

#print axioms ProjectionTolerance.lemma1
#print axioms ProjectionTolerance.proposition1
