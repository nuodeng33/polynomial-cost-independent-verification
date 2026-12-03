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

namespace Taylor32
noncomputable def expPoly : ℝ[X] := ∑ k ∈ Finset.range 33, C (1 / (k.factorial : ℝ)) * X^k
/-- Exact six-product optimum for the degree-32 Taylor polynomial of exp.
Numerical stability and engineering performance are outside this theorem. -/
theorem exact_cost :
    Computes (inputs ℝ) 6 expPoly ∧
      ∀ n, Computes (inputs ℝ) n expPoly → 6 ≤ n := by
  sorry
end Taylor32
end MultiplicationBudget
