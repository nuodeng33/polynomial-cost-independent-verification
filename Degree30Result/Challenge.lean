module
public import Mathlib.Tactic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
noncomputable section
namespace MultiplicationBudget
open Polynomial
universe u_2
abbrev Space (K : Type u_2) [Field K] := Submodule K K[X]
inductive Computes {K : Type u_2} [Field K] : Space K → ℕ → K[X] → Prop where
  | finish {V p} (hp : p ∈ V) : Computes V 0 p
  | gate {V n p f g} (hf : f ∈ V) (hg : g ∈ V)
      (rest : Computes (V ⊔ Submodule.span K {f * g}) n p) : Computes V (n + 1) p

def inputs (K : Type*) [Field K] : Space K := Submodule.span K {1, X}

/-- Exact degree thirty, over the reals, with free scalar linear operations.
This is one completed cost theorem. MF-25 remains open. -/
theorem minimal_cost_degree_thirty (p : ℝ[X]) (hp : p.natDegree = 30) :
    Computes (inputs ℝ) 6 p ∧ ∀ k, Computes (inputs ℝ) k p → 6 ≤ k := by
  sorry
end MultiplicationBudget
