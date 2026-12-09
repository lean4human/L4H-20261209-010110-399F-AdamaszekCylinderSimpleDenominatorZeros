import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-- The signed sum over all independent vertex sets of the Cartesian cylinder,
including the empty set. -/
noncomputable def AdamaszekCylinder.wittenIndex (m c : ℕ) : ℤ := by
  classical
  let G := (SimpleGraph.pathGraph m).boxProd (SimpleGraph.cycleGraph c)
  let independentSets := Finset.univ.filter
    (fun s : Finset (Fin m × Fin c) => G.IsIndepSet (s : Set (Fin m × Fin c)))
  exact ∑ s ∈ independentSets, (-1 : ℤ) ^ s.card

/-- The ordinary generating series starts at the empty path. -/
noncomputable def AdamaszekCylinder.series (c : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => (AdamaszekCylinder.wittenIndex m c : ℂ)

/-- Adamaszek's Conjecture 1.5, first bullet. A coprime numerator and denominator
represent the series, and every complex zero of the denominator is simple. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ∃ p q : Polynomial ℂ,
    q.coeff 0 ≠ 0 ∧
    IsCoprime p q ∧
    q.toPowerSeries * AdamaszekCylinder.series (4 * n + 2) = p.toPowerSeries ∧
    ∀ z : ℂ, q.eval z = 0 → q.derivative.eval z ≠ 0
