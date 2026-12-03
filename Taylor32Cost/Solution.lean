module
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section



-- Source MatrixCertificates.MultiplicationDegree

/-! Degree certificates for univariate polynomials computed with free linear
combinations and a bounded number of products. All degrees below are natural
degrees, so zero is safely treated as having degree zero. -/
namespace MultiplicationBudget

open Polynomial

variable {K : Type*} [Field K]

abbrev Space (K : Type*) [Field K] := Submodule K K[X]

/-- Exactly n further multiplication gates; a gate can be redundant. -/
inductive Computes {K : Type*} [Field K] : Space K → ℕ → K[X] → Prop where
  | finish {V p} (hp : p ∈ V) : Computes V 0 p
  | gate {V n p f g} (hf : f ∈ V) (hg : g ∈ V)
      (rest : Computes (V ⊔ Submodule.span K {f * g}) n p) : Computes V (n + 1) p

private theorem split_gate {V : Space K} {u y : K[X]}
    (h : y ∈ V ⊔ Submodule.span K {u}) :
    ∃ v ∈ V, ∃ c : K, y = v + c • u := by
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨v, hv, c, rfl⟩

private theorem gate_bound {V : Space K} {f g : K[X]} {B : ℕ}
    (h : ∀ p ∈ V, p.natDegree ≤ B) (hf : f ∈ V) (hg : g ∈ V) :
    ∀ p ∈ V ⊔ Submodule.span K {f*g}, p.natDegree ≤ 2*B := by
  intro p hp
  obtain ⟨v,hv,c,rfl⟩ := split_gate hp
  have hsum := natDegree_add_le v (c • (f*g))
  have hprod := natDegree_mul_le (p := f) (q := g)
  have hsmul := natDegree_smul_le c (f*g)
  have := h f hf
  have := h g hg
  have := h v hv
  omega

private theorem computes_bound {V : Space K} {n : ℕ} {p : K[X]} (h : Computes V n p)
    (B : ℕ) (hb : ∀ v ∈ V, v.natDegree ≤ B) : p.natDegree ≤ 2^n * B := by
  induction h generalizing B with
  | finish hp => simpa using hb _ hp
  | gate hf hg _ ih =>
    have hd := ih (2*B) (gate_bound hb hf hg)
    simpa only [pow_succ, Nat.mul_assoc] using hd

private def prev (s : Finset ℕ) (a : ℕ) : ℕ :=
  (s.filter (· < a)).sup id

private theorem le_prev {s : Finset ℕ} {i a : ℕ} (hi : i ∈ s) (hlt : i < a) :
    i ≤ prev s a := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hi,hlt⟩)

/-- Eliminate the leading coefficient of one polynomial by another of the
same positive degree. The remainder is still in the same available space. -/
private theorem cancel_lead {V : Space K} {s : Finset ℕ} (cover : ∀ p ∈ V, p.natDegree ∈ s)
    {f g : K[X]} (hf : f ∈ V) (hg : g ∈ V) (hd : f.natDegree = g.natDegree)
    (hpos : 0 < f.natDegree) :
    ∃ c : K, ∃ u : K[X], u.natDegree ≤ prev s f.natDegree ∧ f = c • g + u := by
  have f0 : f ≠ 0 := by intro e; simp [e] at hpos
  have g0 : g ≠ 0 := by intro e; simp [e] at hd; omega
  let c : K := f.leadingCoeff / g.leadingCoeff
  have c0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr f0) (leadingCoeff_ne_zero.mpr g0)
  have hc : (c • g).natDegree = g.natDegree := by rw [smul_eq_C_mul, natDegree_C_mul c0]
  have deg : f.degree = (c • g).degree := by
    rw [degree_eq_natDegree f0, degree_eq_natDegree (smul_ne_zero c0 g0), hc, hd]
  have lc : f.leadingCoeff = (c • g).leadingCoeff := by
    simp [smul_eq_C_mul, leadingCoeff_mul, c, g0]
  have hlt := degree_sub_lt deg f0 lc
  let u := f - c • g
  refine ⟨c,u,?_,by dsimp [u]; abel⟩
  by_cases e : u = 0
  · simp [e]
  apply le_prev (cover _ (V.sub_mem hf (V.smul_mem c hg)))
  apply (natDegree_lt_iff_degree_lt e).mpr
  simpa only [degree_eq_natDegree f0] using hlt

private def extend (s : Finset ℕ) (hist : Finset (ℕ × ℕ)) (a b : ℕ) : Finset ℕ :=
  if a = 0 ∨ b = 0 then s
  else if (a,b) ∈ hist then
    s ∪ Finset.range (max (prev s a + b) (a + prev s b) + 1)
  else if a + b ∈ s then s ∪ Finset.range (a + b + 1)
  else insert (a+b) s

private def HValid (V : Space K) (hist : Finset (ℕ × ℕ)) :=
  ∀ ab ∈ hist, ∃ f ∈ V, ∃ g ∈ V, f.natDegree = ab.1 ∧ g.natDegree = ab.2 ∧ f*g ∈ V

private theorem append_valid {V : Space K} {history : Finset (ℕ × ℕ)}
    (h : HValid V history) {f g : K[X]} (hf : f ∈ V) (hg : g ∈ V) :
    HValid (V ⊔ Submodule.span K {f*g}) (insert (f.natDegree,g.natDegree) history) := by
  intro ab hab
  have lift : V ≤ V ⊔ Submodule.span K {f*g} := le_sup_left
  have liftG : Submodule.span K {f*g} ≤ V ⊔ Submodule.span K {f*g} := le_sup_right
  rcases Finset.mem_insert.mp hab with rfl | hold
  · exact ⟨f,lift hf,g,lift hg,rfl,rfl,liftG (Submodule.mem_span_singleton_self _)⟩
  · obtain ⟨u,hu,v,hv,h1,h2,h3⟩ := h ab hold
    exact ⟨u,lift hu,v,lift hv,h1,h2,lift h3⟩

private theorem covered_small_add {V : Space K} {s : Finset ℕ}
    (cover : ∀ p ∈ V, p.natDegree ∈ s) {k : ℕ} {v w : K[X]}
    (hv : v ∈ V) (hw : w.natDegree ≤ k) :
    (v+w).natDegree ∈ s ∪ Finset.range (k+1) := by
  by_cases h : w.natDegree < v.natDegree
  · exact Finset.mem_union_left _ ((natDegree_add_eq_left_of_natDegree_lt h).symm ▸ cover _ hv)
  · apply Finset.mem_union_right
    exact Finset.mem_range.mpr (by have := natDegree_add_le v w; omega)

private theorem step_cover {V : Space K} {s : Finset ℕ} {H : Finset (ℕ × ℕ)}
    (cover : ∀ p ∈ V, p.natDegree ∈ s) (old : HValid V H)
    {f g : K[X]} (hf : f ∈ V) (hg : g ∈ V) :
    ∀ p ∈ V ⊔ Submodule.span K {f*g}, p.natDegree ∈ extend s H f.natDegree g.natDegree := by
  intro p hp
  obtain ⟨v,hv,c,rfl⟩ := split_gate hp
  by_cases hconst : f.natDegree = 0 ∨ g.natDegree = 0
  · rw [extend,if_pos hconst]
    apply cover _ (V.add_mem hv (V.smul_mem c ?_))
    rcases hconst with h | h
    · rw [eq_C_of_natDegree_eq_zero h, ← smul_eq_C_mul]; exact V.smul_mem _ hg
    · rw [mul_comm, eq_C_of_natDegree_eq_zero h, ← smul_eq_C_mul]; exact V.smul_mem _ hf
  have fpos : 0 < f.natDegree := by omega
  have gpos : 0 < g.natDegree := by omega
  have f0 : f ≠ 0 := by intro e; simp [e] at fpos
  have g0 : g ≠ 0 := by intro e; simp [e] at gpos
  have hdeg := natDegree_mul f0 g0
  rw [extend, if_neg hconst]
  by_cases seen : (f.natDegree,g.natDegree) ∈ H
  · rw [if_pos seen]
    obtain ⟨F,hF,G,hG,df,dg,hFG⟩ := old _ seen
    change F.natDegree = f.natDegree at df
    change G.natDegree = g.natDegree at dg
    obtain ⟨a,u,hu,fu⟩ := cancel_lead cover hf hF df.symm fpos
    obtain ⟨b,w,hw,gw⟩ := cancel_lead cover hg hG dg.symm gpos
    let err := u*g + (a • F)*w
    have herr : err.natDegree ≤ max (prev s f.natDegree + g.natDegree)
        (f.natDegree + prev s g.natDegree) := by
      dsimp only [err]
      apply (natDegree_add_le ..).trans
      exact max_le_max (natDegree_mul_le.trans (add_le_add_right hu _))
        (natDegree_mul_le.trans (add_le_add ((natDegree_smul_le a F).trans df.le) hw))
    have eq : v + c • (f*g) = (v + (c*(a*b)) • (F*G)) + c • err := by
      dsimp [err]
      rw [fu, gw]
      simp only [smul_eq_C_mul, map_mul]
      ring
    rw [eq]
    exact covered_small_add cover (V.add_mem hv (V.smul_mem _ hFG))
      ((natDegree_smul_le c err).trans herr)
  rw [if_neg seen]
  by_cases hold : f.natDegree + g.natDegree ∈ s
  · rw [if_pos hold]
    exact covered_small_add cover hv ((natDegree_smul_le c (f*g)).trans hdeg.le)
  rw [if_neg hold]
  by_cases cz : c = 0
  · rw [cz, zero_smul, add_zero]
    exact Finset.mem_insert_of_mem (cover _ hv)
  have dc : (c • (f*g)).natDegree = f.natDegree + g.natDegree := by
    rw [smul_eq_C_mul, natDegree_C_mul cz, hdeg]
  rcases lt_or_gt_of_ne (show v.natDegree ≠ (c • (f*g)).natDegree by
    intro e; exact hold (dc ▸ e ▸ cover _ hv)) with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt h, dc]; simp
  · rw [natDegree_add_eq_left_of_natDegree_lt h]; exact Finset.mem_insert_of_mem (cover _ hv)

def allowedSix (d : ℕ) : Prop := d ≤ 28 ∨ d ∈ ([30,32,33,34,36,40,48,64] : List ℕ)
instance (d : ℕ) : Decidable (allowedSix d) := by unfold allowedSix; infer_instance

private def safe (n : ℕ) (s : Finset ℕ) (hist : Finset (ℕ × ℕ)) : Bool :=
  match n with
  | 0 => decide (∀ a ∈ s, allowedSix a)
  | n+1 =>
    if 2^(n+1) * s.sup id ≤ 28 then true
    else decide (∀ a ∈ s, ∀ b ∈ s,
      safe n (extend s hist a b) (insert (a,b) hist) = true)

private theorem safe_sound {V : Space K} {n : ℕ} {p : K[X]} (prog : Computes V n p)
    (s : Finset ℕ) (hist : Finset (ℕ×ℕ))
    (cover : ∀ v ∈ V, v.natDegree ∈ s) (old : HValid V hist)
    (checked : safe n s hist = true) : allowedSix p.natDegree := by
  induction prog generalizing s hist with
  | finish hp =>
    exact (of_decide_eq_true checked) _ (cover _ hp)
  | @gate V n p f g hf hg rest ih =>
    by_cases cap : 2^(n+1) * s.sup id ≤ 28
    · apply Or.inl
      exact (computes_bound (Computes.gate hf hg rest) (s.sup id)
        (fun v hv => Finset.le_sup (f := id) (cover v hv))).trans cap
    rw [safe,if_neg cap] at checked
    apply ih _ _ (step_cover cover old hf hg) (append_valid old hf hg)
    exact (of_decide_eq_true checked) _ (cover _ hf) _ (cover _ hg)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Starting with arbitrary linear polynomials is exactly the free-linear
initial stage span{1,X}; allowing all of them only strengthens the exclusion. -/
theorem degree_allowed_at_most_six {V : Space K} {p : K[X]} {n : ℕ}
    (nle : n ≤ 6) (linear : ∀ v ∈ V, v.natDegree ≤ 1)
    (prog : Computes V n p) : allowedSix p.natDegree := by
  have cover : ∀ v ∈ V, v.natDegree ∈ ({0,1} : Finset ℕ) := by
    intro v hv
    have h := linear v hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  apply safe_sound prog {0,1} ∅ cover (by intro a h; simp at h)
  interval_cases n <;> decide

theorem no_degree_31_at_most_six {V : Space K} {p : K[X]} {n : ℕ}
    (nle : n ≤ 6) (linear : ∀ v ∈ V, v.natDegree ≤ 1)
    (prog : Computes V n p) : p.natDegree ≠ 31 := by
  intro h
  have bad := degree_allowed_at_most_six nle linear prog
  rw [h] at bad
  exact (by decide : ¬ allowedSix 31) bad

theorem no_degree_29_at_most_six {V : Space K} {p : K[X]} {n : ℕ}
    (nle : n ≤ 6) (linear : ∀ v ∈ V, v.natDegree ≤ 1)
    (prog : Computes V n p) : p.natDegree ≠ 29 := by
  intro h
  have bad := degree_allowed_at_most_six nle linear prog
  rw [h] at bad
  exact (by decide : ¬ allowedSix 29) bad

end MultiplicationBudget
#print axioms MultiplicationBudget.degree_allowed_at_most_six


-- Source MatrixCertificates.MultiplicationScaling

namespace MultiplicationBudget
open Polynomial

def inputs (K : Type*) [Field K] : Space K := Submodule.span K {1, X}

theorem Computes.linearImage {K : Type*} [Field K] {V : Space K} {n : ℕ} {p : K[X]}
    (prog : Computes V n p) (T : K[X] →ₐ[K] K[X]) :
    ∀ (W : Space K), (∀ v ∈ V, T v ∈ W) → Computes W n (T p) := by
  induction prog with
  | finish hp => exact fun W h => .finish (h _ hp)
  | @gate V n p f g hf hg rest ih =>
    intro W incl
    apply Computes.gate (incl _ hf) (incl _ hg)
    apply ih
    intro u hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_add, map_smul, map_mul]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left (incl _ hv)
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ a
        (Submodule.subset_span (Set.mem_singleton _)))

theorem Computes.rescaleInput {K : Type*} [Field K] {n : ℕ} {p : K[X]}
    (prog : Computes (inputs K) n p) (s : K) :
    Computes (inputs K) n (p.comp (C s * X)) := by
  rw [comp_eq_aeval]
  apply prog.linearImage
  change inputs K ≤ Submodule.comap (aeval (C s * X)).toLinearMap (inputs K)
  apply Submodule.span_le.mpr
  intro v hv
  rcases hv with h | h
  · subst v
    change aeval (C s * X) 1 ∈ inputs K
    rw [map_one]
    exact Submodule.subset_span (by simp)
  · obtain rfl : v = X := h
    change aeval (C s * X) X ∈ inputs K
    rw [aeval_X, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ s (Submodule.subset_span (by simp))

theorem Computes.scaleOutput {K : Type*} [Field K] {V : Space K} {n : ℕ} {p : K[X]}
    (prog : Computes V n p) (s : K) : Computes V n (s • p) := by
  induction prog with
  | finish hp => exact .finish (Submodule.smul_mem _ s hp)
  | gate hf hg _ ih => exact .gate hf hg ih

/-- A coefficient neighborhood of the monomial yields *exact* coverage of all
real polynomials of the same degree with the identical multiplication budget.
The construction uses only a rescaling of the input and a scalar output. -/
theorem exact_coverage_of_local_monomial {degree gates : ℕ} {ε : ℝ} (hε : 0 < ε)
    (localCover : ∀ q : ℝ[X], q.natDegree ≤ degree →
      (∀ i ≤ degree, |q.coeff i - (X^degree : ℝ[X]).coeff i| ≤ ε) →
      Computes (inputs ℝ) gates q) (p : ℝ[X]) (hp : p.natDegree = degree) (hne : p ≠ 0) :
    Computes (inputs ℝ) gates p := by
  let L := p.leadingCoeff
  have hL : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  let M : ℝ := 1 + ∑ j ∈ Finset.range (degree+1), |p.coeff j / L|
  have hM : 0 < M := by dsimp [M]; positivity
  let t := min 1 (ε/M)
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε hM)
  have ht1 : t ≤ 1 := min_le_left ..
  have hεt : M*t ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_right ..)
  let q := (t^degree / L) • p.comp (C t⁻¹ * X)
  have cf (i : ℕ) : q.coeff i = (t^degree / L) * (p.coeff i * t⁻¹^i) := by
    simp [q, coeff_smul]
  have bound : q.natDegree ≤ degree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [cf, coeff_eq_zero_of_natDegree_lt (hp ▸ hi), zero_mul, mul_zero]
  have near : ∀ i ≤ degree, |q.coeff i - (X^degree : ℝ[X]).coeff i| ≤ ε := by
    intro i hi
    have normCf : q.coeff i = p.coeff i / L * t^(degree-i) := by
      have ex := Nat.sub_add_cancel hi
      have hpow : t^(degree-i) * t^i = t^degree := by rw [← pow_add, ex]
      rw [cf, inv_pow, ← hpow]
      field_simp
    rw [normCf]
    by_cases eqd : i = degree
    · subst i
      have lc : p.coeff degree = L := hp ▸ coeff_natDegree
      simp [lc, hL, hε.le]
    · have hpow : t^(degree-i) ≤ t := by
        simpa using (pow_le_pow_of_le_one ht.le ht1 (m:=1) (n:=degree-i) (by omega))
      have hM' : |p.coeff i / L| ≤ M := by
        have hmem : i ∈ Finset.range (degree+1) := Finset.mem_range.mpr (by omega)
        have hh := Finset.single_le_sum (s := Finset.range (degree+1))
          (f := fun j => |p.coeff j / L|) (fun j _ => abs_nonneg _) hmem
        dsimp [M]
        linarith
      simp only [coeff_X_pow, if_neg eqd, sub_zero, abs_mul,
        abs_of_nonneg (pow_nonneg ht.le _)]
      exact (mul_le_mul hM' hpow (pow_nonneg ht.le _) hM.le).trans hεt
  have full := ((localCover q bound near).rescaleInput t).scaleOutput (L/t^degree)
  have recover : (L/t^degree) • q.comp (C t * X) = p := by
    ext i
    simp only [coeff_smul, smul_eq_mul, comp_C_mul_X_coeff, cf, inv_pow]
    field_simp
  exact recover ▸ full

#print axioms exact_coverage_of_local_monomial
end MultiplicationBudget


-- Source MatrixCertificates.MultiplicationThirty

/-! The degree-30 chart. Lists store exact coefficients, constant term first.
Products use the standard untruncated convolution a·b + X·(tail a)·b. -/
namespace MultiplicationBudget.Degree30

def padd {R : Type*} [Add R] : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: padd as bs

def pscale {R : Type*} [Mul R] (a : R) (b : List R) := b.map (a * ·)

def pmul {R : Type*} [Zero R] [Add R] [Mul R] : List R → List R → List R
  | [], _ => []
  | a::as, b => padd (pscale a b) (0 :: pmul as b)

def chartList {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) : List R :=
  let q0 : List R := [1]
  let q1 : List R := [0,1]
  let q2 := pmul q1 q1
  let q4 := pmul (padd q2 (pscale (p 0) q1)) (padd q2 (pscale (p 1) q1))
  let q8 := pmul (padd (padd q4 (pscale (p 2) q1)) (pscale (p 3) q2)) (padd (padd q4 (pscale (p 4) q1)) (pscale (p 5) q2))
  let q10 := pmul (padd q2 (pscale (p 6) q1)) (padd (padd (padd q8 (pscale (p 7) q1)) (pscale (p 8) q2)) (pscale (p 9) q4))
  let q20 := pmul (padd (padd (padd (padd q10 (pscale (p 10) q1)) (pscale (p 11) q2)) (pscale (p 12) q4)) (pscale (p 13) q8)) (padd (padd (padd (padd q10 (pscale (p 14) q1)) (pscale (p 15) q2)) (pscale (p 16) q4)) (pscale (p 17) q8))
  let q30 := pmul (padd (padd (padd (padd q10 (pscale (p 18) q1)) (pscale (p 19) q2)) (pscale (p 20) q4)) (pscale (p 21) q8)) (padd (padd (padd (padd (padd q20 (pscale (p 22) q1)) (pscale (p 23) q2)) (pscale (p 24) q4)) (pscale (p 25) q8)) (pscale (p 26) q10))
  (padd (padd (padd (padd (padd (padd (padd (pscale (p 27) q0) (pscale (p 28) q1)) (pscale (p 29) q2)) (pscale (p 30) q4)) (pscale (p 31) q8)) (pscale (p 32) q10)) (pscale (p 33) q20)) (pscale (p 34) q30))

def chart {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) (i : Fin 31) : R :=
  (chartList p)[i.val]?.getD 0

end MultiplicationBudget.Degree30


-- Source MatrixCertificates.Degree30Membership

namespace MultiplicationBudget.Degree30
open Polynomial

noncomputable def readPoly : List ℝ → ℝ[X]
  | [] => 0
  | c::cs => C c + X * readPoly cs

theorem read_add (a b : List ℝ) : readPoly (padd a b) = readPoly a + readPoly b := by
  induction a generalizing b with
  | nil => simp [padd, readPoly]
  | cons a l ih => cases b <;> simp [padd, readPoly, ih] <;> ring

theorem read_scale (c : ℝ) (a : List ℝ) : readPoly (pscale c a) = c • readPoly a := by
  rw [smul_eq_C_mul]
  induction a with
  | nil => simp [pscale, readPoly]
  | cons a l ih =>
    change C (c*a) + X * readPoly (pscale c l) = C c * (C a + X * readPoly l)
    rw [ih, map_mul]
    ring

theorem read_mul (a b : List ℝ) : readPoly (pmul a b) = readPoly a * readPoly b := by
  induction a with
  | nil => simp [pmul, readPoly]
  | cons a l ih =>
    rw [pmul, read_add, read_scale]
    simp [readPoly, ih, smul_eq_C_mul]
    ring

theorem read_coeff (a : List ℝ) (i : ℕ) : (readPoly a).coeff i = a[i]?.getD 0 := by
  induction a generalizing i with
  | nil => simp [readPoly]
  | cons a l ih => cases i <;> simp [readPoly, coeff_X_mul, ih]

private theorem useProduct {V : Space ℝ} {a b p : ℝ[X]} {n : ℕ}
    (ha : a ∈ V) (hb : b ∈ V)
    (after : ∀ W : Space ℝ, V ≤ W → a*b ∈ W → Computes W n p) :
    Computes V (n+1) p :=
  .gate ha hb (after _ le_sup_left (Submodule.mem_sup_right
    (Submodule.subset_span (Set.mem_singleton _))))

local macro "avail" : tactic => `(tactic|
  repeat' first | assumption | apply Submodule.add_mem | apply Submodule.smul_mem)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4000 in
theorem chart_computes (p : Fin 35 → ℝ) : Computes (inputs ℝ) 6 (readPoly (chartList p)) := by
  let q2 : ℝ[X] := ((X : ℝ[X])) * ((X : ℝ[X]))
  let q4 : ℝ[X] := (q2 + p 0 • (X : ℝ[X])) * (q2 + p 1 • (X : ℝ[X]))
  let q8 : ℝ[X] := (q4 + p 2 • (X : ℝ[X]) + p 3 • q2) * (q4 + p 4 • (X : ℝ[X]) + p 5 • q2)
  let q10 : ℝ[X] := (q2 + p 6 • (X : ℝ[X])) * (q8 + p 7 • (X : ℝ[X]) + p 8 • q2 + p 9 • q4)
  let q20 : ℝ[X] := (q10 + p 10 • (X : ℝ[X]) + p 11 • q2 + p 12 • q4 + p 13 • q8) * (q10 + p 14 • (X : ℝ[X]) + p 15 • q2 + p 16 • q4 + p 17 • q8)
  let q30 : ℝ[X] := (q10 + p 18 • (X : ℝ[X]) + p 19 • q2 + p 20 • q4 + p 21 • q8) * (q20 + p 22 • (X : ℝ[X]) + p 23 • q2 + p 24 • q4 + p 25 • q8 + p 26 • q10)
  have output : readPoly (chartList p) = p 27 • (1 : ℝ[X]) + p 28 • (X : ℝ[X]) + p 29 • q2 + p 30 • q4 + p 31 • q8 + p 32 • q10 + p 33 • q20 + p 34 • q30 := by
    simp only [chartList, read_add, read_mul, read_scale, readPoly, C_0, C_1, mul_zero,
      add_zero, mul_one, zero_add]
    rfl
  rw [output]
  have mem0_0 : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have mem0_1 : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply useProduct (a := (X : ℝ[X])) (b := (X : ℝ[X])) (by avail) (by avail)
  intro W1 inc1 held1
  change q2 ∈ W1 at held1
  have mem1_0 : (1 : ℝ[X]) ∈ W1 := inc1 mem0_0
  have mem1_1 : (X : ℝ[X]) ∈ W1 := inc1 mem0_1
  apply useProduct (a := q2 + p 0 • (X : ℝ[X])) (b := q2 + p 1 • (X : ℝ[X])) (by avail) (by avail)
  intro W2 inc2 held2
  change q4 ∈ W2 at held2
  have mem2_0 : (1 : ℝ[X]) ∈ W2 := inc2 mem1_0
  have mem2_1 : (X : ℝ[X]) ∈ W2 := inc2 mem1_1
  have mem2_2 : q2 ∈ W2 := inc2 held1
  apply useProduct (a := q4 + p 2 • (X : ℝ[X]) + p 3 • q2) (b := q4 + p 4 • (X : ℝ[X]) + p 5 • q2) (by avail) (by avail)
  intro W3 inc3 held3
  change q8 ∈ W3 at held3
  have mem3_0 : (1 : ℝ[X]) ∈ W3 := inc3 mem2_0
  have mem3_1 : (X : ℝ[X]) ∈ W3 := inc3 mem2_1
  have mem3_2 : q2 ∈ W3 := inc3 mem2_2
  have mem3_3 : q4 ∈ W3 := inc3 held2
  apply useProduct (a := q2 + p 6 • (X : ℝ[X])) (b := q8 + p 7 • (X : ℝ[X]) + p 8 • q2 + p 9 • q4) (by avail) (by avail)
  intro W4 inc4 held4
  change q10 ∈ W4 at held4
  have mem4_0 : (1 : ℝ[X]) ∈ W4 := inc4 mem3_0
  have mem4_1 : (X : ℝ[X]) ∈ W4 := inc4 mem3_1
  have mem4_2 : q2 ∈ W4 := inc4 mem3_2
  have mem4_3 : q4 ∈ W4 := inc4 mem3_3
  have mem4_4 : q8 ∈ W4 := inc4 held3
  apply useProduct (a := q10 + p 10 • (X : ℝ[X]) + p 11 • q2 + p 12 • q4 + p 13 • q8) (b := q10 + p 14 • (X : ℝ[X]) + p 15 • q2 + p 16 • q4 + p 17 • q8) (by avail) (by avail)
  intro W5 inc5 held5
  change q20 ∈ W5 at held5
  have mem5_0 : (1 : ℝ[X]) ∈ W5 := inc5 mem4_0
  have mem5_1 : (X : ℝ[X]) ∈ W5 := inc5 mem4_1
  have mem5_2 : q2 ∈ W5 := inc5 mem4_2
  have mem5_3 : q4 ∈ W5 := inc5 mem4_3
  have mem5_4 : q8 ∈ W5 := inc5 mem4_4
  have mem5_5 : q10 ∈ W5 := inc5 held4
  apply useProduct (a := q10 + p 18 • (X : ℝ[X]) + p 19 • q2 + p 20 • q4 + p 21 • q8) (b := q20 + p 22 • (X : ℝ[X]) + p 23 • q2 + p 24 • q4 + p 25 • q8 + p 26 • q10) (by avail) (by avail)
  intro W6 inc6 held6
  change q30 ∈ W6 at held6
  have mem6_0 : (1 : ℝ[X]) ∈ W6 := inc6 mem5_0
  have mem6_1 : (X : ℝ[X]) ∈ W6 := inc6 mem5_1
  have mem6_2 : q2 ∈ W6 := inc6 mem5_2
  have mem6_3 : q4 ∈ W6 := inc6 mem5_3
  have mem6_4 : q8 ∈ W6 := inc6 mem5_4
  have mem6_5 : q10 ∈ W6 := inc6 mem5_5
  have mem6_6 : q20 ∈ W6 := inc6 held5
  exact .finish (by avail)

private theorem padd_length (a b : List ℝ) : (padd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [padd]
  | cons a l ih =>
    cases b with
    | nil => simp [padd]
    | cons b t => simp [padd, ih]

private def conLen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a+1, b => max b (conLen a b + 1)

private theorem pmul_length (a b : List ℝ) : (pmul a b).length = conLen a.length b.length := by
  induction a with
  | nil => rfl
  | cons a l ih => simp [pmul, padd_length, pscale, ih, conLen]

theorem chart_length (p : Fin 35 → ℝ) : (chartList p).length = 31 := by
  simp only [chartList, padd_length, pmul_length, pscale, List.length_map,
    List.length_cons, List.length_nil]
  decide

theorem chart_matches {p : Fin 35 → ℝ} {f : ℝ[X]} (hd : f.natDegree ≤ 30)
    (h : ∀ i : Fin 31, chart p i = f.coeff i.val) : readPoly (chartList p) = f := by
  ext i
  rw [read_coeff]
  by_cases hi : i < 31
  · exact h ⟨i,hi⟩
  · have hn : (chartList p).length ≤ i := by rw [chart_length]; omega
    simp [List.getElem?_eq_none hn, coeff_eq_zero_of_natDegree_lt (p := f) (by omega : f.natDegree < i)]

#print axioms chart_computes
end MultiplicationBudget.Degree30


-- Source MatrixCertificates.MultiplicationChart

/-! An explicit six-product real coefficient chart. The locations of the
nonzero parameters follow equation (4.14) of Jarlebring and Lorentzon.
The output term indexed 29 is held fixed for the square Jacobian minor. -/
namespace MultiplicationBudget.Chart

/-- Arithmetic of a value and one first variation. -/
structure Jet (K : Type*) where
  val : K
  slope : K
  deriving DecidableEq

instance {K} [One K] [Zero K] : One (Jet K) := ⟨⟨1,0⟩⟩
instance {K} [Add K] : Add (Jet K) := ⟨fun a b => ⟨a.val+b.val,a.slope+b.slope⟩⟩
instance {K} [Add K] [Mul K] : Mul (Jet K) :=
  ⟨fun a b => ⟨a.val*b.val,a.val*b.slope+a.slope*b.val⟩⟩

/-- Scalar evaluation; using a first-order jet in place of a scalar evaluates
the exact directional derivative by the product rule. -/
def circuit {K : Type*} [One K] [Add K] [Mul K] (p : Fin 34 → K) (x : K) : K :=
  let x2 := x*x
  let q4 := (x2 + p 0*x)*x2
  let q8 := (q4 + p 1*x + p 2*x2)*(q4 + p 3*x + p 4*x2)
  let q12 := (q8 + p 5*x + p 6*x2 + p 7*q4)*(q4 + p 8*x + p 9*x2)
  let q20 := (q12 + p 10*x + p 11*x2 + p 12*q4 + p 13*q8)*(q8 + p 14*x + p 15*x2 + p 16*q4)
  let q32 := (q20 + p 17*x + p 18*x2 + p 19*q4 + p 20*q8 + p 21*q12)*
     (q12 + p 22*x + p 23*x2 + p 24*q4 + p 25*q8)
  p 26 + p 27*x + p 28*x2 + p 29*q4 + p 30*q8 + p 31*q12 + p 32*q20 + p 33*q32

theorem circuit_map {R S : Type*} [One R] [Add R] [Mul R] [One S] [Add S] [Mul S]
    (φ : R → S) (add : ∀ a b, φ (a+b) = φ a + φ b)
    (mul : ∀ a b, φ (a*b) = φ a * φ b) (p : Fin 34 → R) (x : R) :
    φ (circuit p x) = circuit (φ ∘ p) (φ x) := by
  simp only [circuit, add, mul, Function.comp_apply]

def point : Fin 34 → ℕ :=
  ![3,4,5,8,3,6,8,8,5,2,5,7,5,8,1,7,5,6,4,2,1,6,5,4,2,6,2,6,4,5,6,1,6,5]

def active (j : Fin 33) : Fin 34 :=
  if h : j.val < 29 then ⟨j.val,by omega⟩ else ⟨j.val+1,by omega⟩

def paramJet (K : Type*) [Semiring K] (j : Fin 33) (i : Fin 34) : Jet K :=
  ⟨(point i : K), if i = active j then 1 else 0⟩

def sampleJac (K : Type*) [Semiring K] : Matrix (Fin 33) (Fin 33) K := fun i j =>
  (circuit (paramJet K j) ⟨(i.val : K),0⟩).slope

def mapJet {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L) (a : Jet K) : Jet L :=
  ⟨φ a.val, φ a.slope⟩

theorem sampleJac_map {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L) :
    φ.mapMatrix (sampleJac K) = sampleJac L := by
  ext i j
  have e := circuit_map (mapJet φ)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      exact ⟨map_add φ _ _,map_add φ _ _⟩)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul φ _ _,?_⟩
      change φ (a.val*b.slope + a.slope*b.val) = φ a.val * φ b.slope + φ a.slope * φ b.val
      simp)
    (paramJet K j) (⟨(i.val : K),0⟩ : Jet K)
  have par : mapJet φ ∘ paramJet K j = paramJet L j := by
    funext k
    by_cases h : k = active j <;> simp [mapJet, paramJet,h,Function.comp_apply]
  rw [par] at e
  simpa [sampleJac,mapJet] using congrArg Jet.slope e

end MultiplicationBudget.Chart


-- Source MatrixCertificates.MultiplicationLocal

set_option maxRecDepth 6000
namespace MultiplicationBudget.Chart

open Filter Topology
open scoped BigOperators
abbrev R33 := Fin 33 → ℝ

/-- A scalar function with its verified strict derivative at the zero offset. -/
structure Germ where
  f : R33 → ℝ
  diff : R33 →L[ℝ] ℝ
  ok : HasStrictFDerivAt f diff 0

noncomputable section

def cst (x : ℝ) : Germ := ⟨fun _ => x,0,hasStrictFDerivAt_const _ _⟩

instance : One Germ := ⟨cst 1⟩
instance : Add Germ := ⟨fun a b => ⟨a.f+b.f,a.diff+b.diff,a.ok.add b.ok⟩⟩
instance : Mul Germ := ⟨fun a b =>
  ⟨a.f*b.f, a.f 0 • b.diff + b.f 0 • a.diff, a.ok.mul b.ok⟩⟩

def inputD (i : Fin 34) : R33 →L[ℝ] ℝ :=
  ∑ j : Fin 33, if i = active j then ContinuousLinearMap.proj j else 0

theorem inputD_single (i : Fin 34) (j : Fin 33) :
    inputD i (Pi.single j 1) = if i = active j then 1 else 0 := by
  rw [inputD,ContinuousLinearMap.sum_apply,Finset.sum_eq_single j]
  · by_cases h : i = active j <;> simp [h]
  · intro k _ hk
    by_cases h : i = active k <;> simp [h,Pi.single_eq_of_ne hk]
  · simp

def pGerm (i : Fin 34) : Germ :=
  ⟨fun z => point i + inputD i z, inputD i, by
    simpa only [zero_add] using (hasStrictFDerivAt_const (x := (0 : R33)) ((point i : ℕ) : ℝ)).add
      (inputD i).hasStrictFDerivAt⟩

def readJet (j : Fin 33) (f : Germ) : Jet ℝ := ⟨f.f 0,f.diff (Pi.single j 1)⟩

theorem readJet_add (j : Fin 33) (a b : Germ) :
    readJet j (a+b) = readJet j a + readJet j b := by rfl

theorem readJet_mul (j : Fin 33) (a b : Germ) :
    readJet j (a*b) = readJet j a * readJet j b := by
  apply Jet.mk.injEq .. |>.mpr
  refine ⟨rfl,?_⟩
  change a.f 0 * b.diff (Pi.single j 1) + b.f 0 * a.diff (Pi.single j 1) =
    a.f 0 * b.diff (Pi.single j 1) + a.diff (Pi.single j 1) * b.f 0
  ring

def outGerm (i : Fin 33) : Germ := circuit pGerm (cst i.val)
def germMap (g : Fin 33 → Germ) (z : R33) (i : Fin 33) := (g i).f z
def sampleMap := germMap outGerm
def germD (g : Fin 33 → Germ) : R33 →L[ℝ] R33 := ContinuousLinearMap.pi fun i => (g i).diff
def sampleD := germD outGerm

theorem sampleD_matrix :
    LinearMap.toMatrix' (sampleD : R33 →ₗ[ℝ] R33) = sampleJac ℝ := by
  ext i j
  have h := circuit_map (readJet j) (readJet_add j) (readJet_mul j) pGerm (cst i.val)
  have par : readJet j ∘ pGerm = paramJet ℝ j := by
    funext k
    simp [readJet, pGerm, paramJet, inputD_single]
  rw [par] at h
  rw [LinearMap.toMatrix'_apply]
  have eu : (fun k : Fin 33 => if k = j then (1 : ℝ) else 0) = Pi.single j 1 := by
    funext k; by_cases hk : k = j <;> simp [hk,Pi.single_apply]
  rw [eu]
  change (outGerm i).diff (Pi.single j 1) = (circuit (paramJet ℝ j) ⟨(i.val : ℝ),0⟩).slope
  have ec : readJet j (cst (i.val : ℝ)) = ⟨(i.val : ℝ),0⟩ := rfl
  rw [ec] at h
  exact congrArg Jet.slope h

private theorem open_of_surj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L : E →L[ℝ] E} (x : E)
    (hf : HasStrictFDerivAt f L x) (hs : Function.Surjective L) :
    Set.range f ∈ 𝓝 (f x) := by
  rw [← hf.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)]
  exact Filter.mem_map.mpr (Filter.univ_mem' fun t => ⟨t,rfl⟩)

private theorem surj_of_det_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (hx : (L : E →ₗ[ℝ] E).det ≠ 0) :
    Function.Surjective L := by
  intro y
  obtain ⟨x, hx'⟩ := (L.toContinuousLinearEquivOfDetNeZero hx).surjective y
  exact ⟨x, (L.toContinuousLinearEquivOfDetNeZero_apply hx x) ▸ hx'⟩

private theorem coordinate_open {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (A : Matrix ι ι ℝ)
    (der : HasStrictFDerivAt f L 0) (mat : LinearMap.toMatrix' L.toLinearMap = A)
    (ok : A.det ≠ 0) : Set.range f ∈ 𝓝 (f 0) := by
  apply open_of_surj 0 der
  apply surj_of_det_ne L
  rwa [← LinearMap.det_toMatrix',mat]

private theorem germ_deriv (g : Fin 33 → Germ) :
    HasStrictFDerivAt (germMap g) (germD g) 0 :=
  hasStrictFDerivAt_pi'.mpr fun i => (g i).ok

theorem sample_range_nhds (hdet : (sampleJac ℝ).det ≠ 0) :
    Set.range sampleMap ∈ 𝓝 (sampleMap 0) :=
  coordinate_open sampleMap sampleD (sampleJac ℝ) (germ_deriv outGerm) sampleD_matrix hdet

end
end MultiplicationBudget.Chart


-- Source MatrixCertificates.MultiplicationRank32Model

namespace MultiplicationBudget.Rank32
open Chart Filter Topology
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

inductive Shape | square16 | product20 | product24 deriving DecidableEq

/-- All three maps use the same initial 2,4,8,12 gates and explicit real
weights. The two final gates are the actual polynomial products in each chart. -/
def wire {K : Type*} [One K] [Add K] [Mul K] (s : Shape) (p : Fin 35→K) (x : K) : K :=
  let a := x*x
  let b := (a+p 0*x)*(a+p 1*x)
  let c := (b+p 2*x+p 3*a)*(b+p 4*x+p 5*a)
  let d := (b+p 6*x+p 7*a)*(c+p 8*x+p 9*a+p 10*b)
  let pair := match s with
    | .square16 =>
      let e := (b+p 11*x+p 12*a)*(d+p 13*x+p 14*a+p 15*b+p 16*c)
      (e, (e+p 17*x+p 18*a+p 19*b+p 20*c+p 21*d)*
          (e+p 22*x+p 23*a+p 24*b+p 25*c+p 26*d))
    | .product20 =>
      let e := (c+p 11*x+p 12*a+p 13*b)*(d+p 14*x+p 15*a+p 16*b+p 17*c)
      (e, (d+p 18*x+p 19*a+p 20*b+p 21*c)*
          (e+p 22*x+p 23*a+p 24*b+p 25*c+p 26*d))
    | .product24 =>
      let e := (d+p 11*x+p 12*a+p 13*b+p 14*c)*(d+p 15*x+p 16*a+p 17*b+p 18*c)
      (e, (c+p 19*x+p 20*a+p 21*b)*
          (e+p 22*x+p 23*a+p 24*b+p 25*c+p 26*d))
  p 27 + p 28*x + p 29*a + p 30*b + p 31*c + p 32*d + p 33*pair.1 + p 34*pair.2

theorem wire_map {K L : Type*} [One K] [Add K] [Mul K] [One L] [Add L] [Mul L]
    (s : Shape) (φ : K→L) (add : ∀a b, φ (a+b)=φ a+φ b) (mul : ∀a b, φ (a*b)=φ a*φ b)
    (p : Fin 35→K) (x : K) : φ (wire s p x) = wire s (φ ∘ p) (φ x) := by
  cases s <;> simp only [wire,add,mul,Function.comp_apply]

def origin : Fin 35→ℕ :=
  ![18,73,98,9,33,16,64,98,58,61,84,49,27,13,63,4,50,56,78,98,99,1,90,58,35,93,30,76,14,41,4,3,4,84,70]

def chosen (j : Fin 33) : Fin 35 :=
  if h : j.val<29 then ⟨j.val,by omega⟩ else ⟨j.val+2,by omega⟩

def jParam (K : Type*) [Semiring K] (j : Fin 33) (i : Fin 35) : Chart.Jet K :=
  ⟨(origin i : K), if i=chosen j then 1 else 0⟩

def jac (s : Shape) (K : Type*) [Semiring K] : Matrix (Fin 33) (Fin 33) K :=
  fun i j=>(wire s (jParam K j) ⟨(i.val : K),0⟩).slope

theorem jac_map {K L : Type*} [Semiring K] [Semiring L] (s : Shape) (φ : K→+*L) :
    φ.mapMatrix (jac s K) = jac s L := by
  ext i j
  have h := wire_map s (Chart.mapJet φ)
    (fun a b=>by apply Chart.Jet.mk.injEq .. |>.mpr; exact ⟨map_add φ _ _,map_add φ _ _⟩)
    (fun a b=>by
      apply Chart.Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul φ _ _,?_⟩
      change φ (a.val*b.slope + a.slope*b.val) = φ a.val * φ b.slope + φ a.slope * φ b.val
      simp) (jParam K j) (⟨(i.val:K),0⟩ : Chart.Jet K)
  have hp : Chart.mapJet φ ∘ jParam K j = jParam L j := by
    funext k
    by_cases h : k=chosen j <;> simp [Chart.mapJet,jParam,h,Function.comp_apply]
  rw [hp] at h
  simpa [jac,Chart.mapJet] using congrArg Chart.Jet.slope h

noncomputable section

def inp (i : Fin 35) : R33 →L[ℝ] ℝ :=
  ∑ j : Fin 33, if i = chosen j then ContinuousLinearMap.proj j else 0

theorem inp_single (i : Fin 35) (j : Fin 33) :
    inp i (Pi.single j 1) = if i=chosen j then 1 else 0 := by
  rw [inp,ContinuousLinearMap.sum_apply,Finset.sum_eq_single j]
  · by_cases h : i=chosen j <;> simp [h]
  · intro k _ hk
    by_cases h : i=chosen k <;> simp [h,Pi.single_eq_of_ne hk]
  · simp

def gp (i : Fin 35) : Germ := ⟨fun z=>origin i+inp i z,inp i, by
  simpa only [zero_add] using (hasStrictFDerivAt_const (x :=(0:R33)) ((origin i:ℕ):ℝ)).add
    (inp i).hasStrictFDerivAt⟩

def out (s : Shape) (i : Fin 33) : Germ := wire s gp (cst i.val)
def samples (s : Shape) := germMap (out s)

theorem sample_jac (s : Shape) :
    LinearMap.toMatrix' (germD (out s) : R33 →ₗ[ℝ] R33) = jac s ℝ := by
  ext i j
  have h := wire_map s (readJet j) (readJet_add j) (readJet_mul j) gp (cst i.val)
  have hp : readJet j ∘ gp = jParam ℝ j := by
    funext k
    simp [readJet,gp,jParam,inp_single]
  rw [hp] at h
  rw [LinearMap.toMatrix'_apply]
  have eu : (fun k : Fin 33 => if k=j then (1:ℝ) else 0) = Pi.single j 1 := by
    funext k; by_cases hk : k=j <;> simp [hk,Pi.single_apply]
  rw [eu] at *
  change ((out s i).diff) (Pi.single j 1) = (wire s (jParam ℝ j) ⟨(i.val:ℝ),0⟩).slope
  have ec : readJet j (cst (i.val:ℝ)) = ⟨(i.val:ℝ),0⟩ := rfl
  rw [ec] at h
  exact congrArg Chart.Jet.slope h

private theorem lift_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (B : Matrix ι ι ℝ) (C : Matrix ι ι (ZMod 101))
    (hb : (Int.castRingHom ℝ).mapMatrix A = B)
    (hc : (Int.castRingHom (ZMod 101)).mapMatrix A = C) (hu : IsUnit C.det) : B.det ≠ 0 := by
  letI : Fact (1<(101:ℕ)) := ⟨by decide⟩
  have hZ : A.det ≠ 0 := by
    intro hz
    apply hu.ne_zero
    rw [← hc, ← RingHom.map_det, hz,map_zero]
  rw [← hb,← RingHom.map_det]
  change (A.det : ℝ) ≠ 0
  exact_mod_cast hZ

private theorem open_at_surj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L : E →L[ℝ] E} (x : E)
    (hd : HasStrictFDerivAt f L x) (surj : Function.Surjective L) :
    Set.range f ∈ 𝓝 (f x) := by
  rw [← hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)]
  exact Filter.mem_map.mpr (Filter.univ_mem' fun t=> ⟨t,rfl⟩)

private theorem surj_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (hn : (L : E→ₗ[ℝ]E).det ≠ 0) :
    Function.Surjective L := by
  intro y
  obtain ⟨x,he⟩ := (L.toContinuousLinearEquivOfDetNeZero hn).surjective y
  exact ⟨x,(L.toContinuousLinearEquivOfDetNeZero_apply hn x) ▸ he⟩

private theorem open_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (A : Matrix ι ι ℝ)
    (hd : HasStrictFDerivAt f L 0) (mat : LinearMap.toMatrix' L.toLinearMap = A)
    (h : A.det ≠ 0) : Set.range f ∈ 𝓝 (f 0) := by
  apply open_at_surj 0 hd
  apply surj_det L
  rwa [← LinearMap.det_toMatrix',mat]

private theorem germ_deriv (g : Fin 33 → Germ) :
    HasStrictFDerivAt (germMap g) (germD g) 0 :=
  hasStrictFDerivAt_pi'.mpr fun i => (g i).ok

theorem open_of_modular (s : Shape) (hu : IsUnit (jac s (ZMod 101)).det) :
    Set.range (samples s) ∈ 𝓝 (samples s 0) :=
  open_coords (samples s) (germD (out s)) _ (germ_deriv (out s)) (sample_jac s)
    (lift_det (ι:=Fin 33) (jac s ℤ) _ _ (jac_map s (Int.castRingHom ℝ))
      (jac_map s (Int.castRingHom (ZMod 101))) hu)

end
end MultiplicationBudget.Rank32


-- Source MatrixCertificates.MultiplicationRank32Coefficients

namespace MultiplicationBudget.Rank32
open Chart Filter Topology Polynomial
open scoped Matrix
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def weights (v : R33) (i : Fin 35) := (origin i : ℝ)+inp i v

def output (s : Shape) (v : R33) : ℝ[X] :=
  wire s (fun i=>Polynomial.C (weights v i)) X

def coordinates (s : Shape) (v : R33) (i : Fin 33) := (output s v).coeff i

private structure BPoly where
  val : ℝ[X]
  cap : ℕ
  bound : val.natDegree ≤ cap
private instance : One BPoly := ⟨⟨1,0,by simp⟩⟩
private instance : Add BPoly := ⟨fun a b=>⟨a.val+b.val,max a.cap b.cap,
  (natDegree_add_le ..).trans (max_le_max a.bound b.bound)⟩⟩
private instance : Mul BPoly := ⟨fun a b=>⟨a.val*b.val,a.cap+b.cap,
  (natDegree_mul_le ..).trans (Nat.add_le_add a.bound b.bound)⟩⟩

private structure Budget where
  n : ℕ
  deriving DecidableEq
private instance : One Budget := ⟨⟨0⟩⟩
private instance : Add Budget := ⟨fun a b=>⟨max a.n b.n⟩⟩
private instance : Mul Budget := ⟨fun a b=>⟨a.n+b.n⟩⟩
private def level (x : BPoly) : Budget := ⟨x.cap⟩
private theorem no_overflow (s : Shape) : (wire s (fun _=>(⟨0⟩:Budget)) ⟨1⟩).n=32 := by
  cases s <;> decide +kernel

theorem wire_degree (s : Shape) (p : Fin 35 → ℝ) :
    (wire s (fun k=>C (p k)) X).natDegree ≤ 32 := by
  let co (k : Fin 35) : BPoly := ⟨C (p k),0,by simp⟩
  let x : BPoly := ⟨X,1,by simp⟩
  have val := wire_map s BPoly.val (fun _ _=>rfl) (fun _ _=>rfl) co x
  change (wire s co x).val = wire s (fun k=>C (p k)) X at val
  have e := wire_map s level (fun _ _=>rfl) (fun _ _=>rfl) co x
  have cap : (wire s co x).cap = 32 := by
    change (level (wire s co x)).n = 32
    rw [e]
    exact no_overflow s
  simpa only [val,cap] using (wire s co x).bound

theorem output_deg (s : Shape) (v : R33) : (output s v).natDegree ≤ 32 :=
  wire_degree s (weights v)

theorem samples_eval (s : Shape) (v : R33) (i : Fin 33) :
    samples s v i = (output s v).eval (i.val:ℝ) := by
  have hw := wire_map s (fun g : Germ => g.f v)
    (fun _ _ =>rfl) (fun _ _=>rfl) gp (cst i.val)
  have he := wire_map s (Polynomial.eval (i.val:ℝ))
    (fun a b =>Polynomial.eval_add) (fun a b=>Polynomial.eval_mul)
    (fun k=>Polynomial.C (weights v k)) X
  change (wire s gp (cst i.val)).f v = _
  rw [hw]
  change wire s (weights v) (i.val:ℝ) = _
  simpa only [output,Function.comp_def,Polynomial.eval_C,Polynomial.eval_X] using he.symm

private def grid : Matrix (Fin 33) (Fin 33) ℝ :=
  Matrix.vandermonde fun i=>(i.val:ℝ)

private theorem sample_linear (s : Shape) (v : R33) : grid *ᵥ coordinates s v = samples s v := by
  funext i
  rw [samples_eval]
  have bound : (output s v).natDegree < 33 := (output_deg s v).trans_lt (by decide)
  change _ = (output s v).eval (i.val : ℝ)
  rw [Polynomial.eval_eq_sum_range' bound _]
  change (∑ j : Fin 33, ((i.val:ℝ)^j.val)*(output s v).coeff j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>((i.val:ℝ)^j)*(output s v).coeff j) 33]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm ..

private theorem matrix_grid_inj {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) :
    Function.Injective (Matrix.vandermonde t).mulVec := by
  apply Matrix.mulVec_injective_of_isUnit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  exact Matrix.det_vandermonde_ne_zero_iff.mpr ht

private theorem grid_inj : Function.Injective grid.mulVec := by
  apply matrix_grid_inj
  intro i j h
  change (i.val:ℝ)=(j.val:ℝ) at h
  exact Fin.ext (by exact_mod_cast h)

/-- Openness in sampled evaluations transfers to the full 33 real
coefficients; the evaluation points are the distinct reals 0,...,32. -/
theorem coefficients_open_of_modular (s : Shape) (hu : IsUnit (jac s (ZMod 101)).det) :
    Set.range (coordinates s) ∈ 𝓝 (coordinates s 0) := by
  have hh := open_of_modular s hu
  have continuous : Continuous grid.mulVec := grid.mulVecLin.continuous_of_finiteDimensional
  have pre : grid.mulVec ⁻¹' Set.range (samples s) ∈ 𝓝 (coordinates s 0) := by
    apply continuous.continuousAt.preimage_mem_nhds
    rwa [sample_linear]
  apply Filter.mem_of_superset pre
  intro y hy
  obtain ⟨v,hv⟩ := hy
  exact ⟨v,grid_inj ((sample_linear s v).trans hv)⟩

end
end MultiplicationBudget.Rank32


-- Source MatrixCertificates.MultiplicationRank32Membership
-- Generated by degree32/export_chart_rank.py.

namespace MultiplicationBudget.Rank32
open Polynomial Chart
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem addGate {V : Space ℝ} {a b p : ℝ[X]} {n : ℕ}
    (ha : a ∈ V) (hb : b ∈ V)
    (rest : ∀ W : Space ℝ, V ≤ W → a*b ∈ W → Computes W n p) : Computes V (n+1) p :=
  .gate ha hb (rest _ le_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))

private theorem scaled {V : Space ℝ} (v : ℝ) {p : ℝ[X]} (h : p∈V) : C v*p∈V := by
  simpa only [←smul_eq_C_mul] using V.smul_mem v h

local macro "avail32" : tactic => `(tactic| repeat' first | assumption | apply Submodule.add_mem | apply scaled)

private theorem computes_square16 (p : Fin 35 → ℝ) :
    Computes (inputs ℝ) 6 (wire .square16 (fun j=>C (p j)) X) := by
  let q2 : ℝ[X] := ((X : ℝ[X]))*((X : ℝ[X]))
  let q3 : ℝ[X] := (q2 + C (p 0)*(X : ℝ[X]))*(q2 + C (p 1)*(X : ℝ[X]))
  let q4 : ℝ[X] := (q3 + C (p 2)*(X : ℝ[X]) + C (p 3)*q2)*(q3 + C (p 4)*(X : ℝ[X]) + C (p 5)*q2)
  let q5 : ℝ[X] := (q3 + C (p 6)*(X : ℝ[X]) + C (p 7)*q2)*(q4 + C (p 8)*(X : ℝ[X]) + C (p 9)*q2 + C (p 10)*q3)
  let q6 : ℝ[X] := (q3 + C (p 11)*(X : ℝ[X]) + C (p 12)*q2)*(q5 + C (p 13)*(X : ℝ[X]) + C (p 14)*q2 + C (p 15)*q3 + C (p 16)*q4)
  let q7 : ℝ[X] := (q6 + C (p 17)*(X : ℝ[X]) + C (p 18)*q2 + C (p 19)*q3 + C (p 20)*q4 + C (p 21)*q5)*(q6 + C (p 22)*(X : ℝ[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5)
  change Computes _ 6 (C (p 27) + C (p 28)*(X : ℝ[X]) + C (p 29)*q2 + C (p 30)*q3 + C (p 31)*q4 + C (p 32)*q5 + C (p 33)*q6 + C (p 34)*q7)
  have h0_0 : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have h0_1 : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply addGate (a:=(X : ℝ[X])) (b:=(X : ℝ[X])) (by avail32) (by avail32)
  intro W1 le1 h1_2
  change q2 ∈ W1 at h1_2
  have h1_0 : (1 : ℝ[X]) ∈ W1 := le1 h0_0
  have h1_1 : (X : ℝ[X]) ∈ W1 := le1 h0_1
  apply addGate (a:=q2 + C (p 0)*(X : ℝ[X])) (b:=q2 + C (p 1)*(X : ℝ[X])) (by avail32) (by avail32)
  intro W2 le2 h2_3
  change q3 ∈ W2 at h2_3
  have h2_0 : (1 : ℝ[X]) ∈ W2 := le2 h1_0
  have h2_1 : (X : ℝ[X]) ∈ W2 := le2 h1_1
  have h2_2 : q2 ∈ W2 := le2 h1_2
  apply addGate (a:=q3 + C (p 2)*(X : ℝ[X]) + C (p 3)*q2) (b:=q3 + C (p 4)*(X : ℝ[X]) + C (p 5)*q2) (by avail32) (by avail32)
  intro W3 le3 h3_4
  change q4 ∈ W3 at h3_4
  have h3_0 : (1 : ℝ[X]) ∈ W3 := le3 h2_0
  have h3_1 : (X : ℝ[X]) ∈ W3 := le3 h2_1
  have h3_2 : q2 ∈ W3 := le3 h2_2
  have h3_3 : q3 ∈ W3 := le3 h2_3
  apply addGate (a:=q3 + C (p 6)*(X : ℝ[X]) + C (p 7)*q2) (b:=q4 + C (p 8)*(X : ℝ[X]) + C (p 9)*q2 + C (p 10)*q3) (by avail32) (by avail32)
  intro W4 le4 h4_5
  change q5 ∈ W4 at h4_5
  have h4_0 : (1 : ℝ[X]) ∈ W4 := le4 h3_0
  have h4_1 : (X : ℝ[X]) ∈ W4 := le4 h3_1
  have h4_2 : q2 ∈ W4 := le4 h3_2
  have h4_3 : q3 ∈ W4 := le4 h3_3
  have h4_4 : q4 ∈ W4 := le4 h3_4
  apply addGate (a:=q3 + C (p 11)*(X : ℝ[X]) + C (p 12)*q2) (b:=q5 + C (p 13)*(X : ℝ[X]) + C (p 14)*q2 + C (p 15)*q3 + C (p 16)*q4) (by avail32) (by avail32)
  intro W5 le5 h5_6
  change q6 ∈ W5 at h5_6
  have h5_0 : (1 : ℝ[X]) ∈ W5 := le5 h4_0
  have h5_1 : (X : ℝ[X]) ∈ W5 := le5 h4_1
  have h5_2 : q2 ∈ W5 := le5 h4_2
  have h5_3 : q3 ∈ W5 := le5 h4_3
  have h5_4 : q4 ∈ W5 := le5 h4_4
  have h5_5 : q5 ∈ W5 := le5 h4_5
  apply addGate (a:=q6 + C (p 17)*(X : ℝ[X]) + C (p 18)*q2 + C (p 19)*q3 + C (p 20)*q4 + C (p 21)*q5) (b:=q6 + C (p 22)*(X : ℝ[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5) (by avail32) (by avail32)
  intro W6 le6 h6_7
  change q7 ∈ W6 at h6_7
  have h6_0 : (1 : ℝ[X]) ∈ W6 := le6 h5_0
  have h6_1 : (X : ℝ[X]) ∈ W6 := le6 h5_1
  have h6_2 : q2 ∈ W6 := le6 h5_2
  have h6_3 : q3 ∈ W6 := le6 h5_3
  have h6_4 : q4 ∈ W6 := le6 h5_4
  have h6_5 : q5 ∈ W6 := le6 h5_5
  have h6_6 : q6 ∈ W6 := le6 h5_6
  have hc : C (p 27) ∈ W6 := by simpa using scaled (p 27) h6_0
  exact .finish (by avail32)

private theorem computes_product20 (p : Fin 35 → ℝ) :
    Computes (inputs ℝ) 6 (wire .product20 (fun j=>C (p j)) X) := by
  let q2 : ℝ[X] := ((X : ℝ[X]))*((X : ℝ[X]))
  let q3 : ℝ[X] := (q2 + C (p 0)*(X : ℝ[X]))*(q2 + C (p 1)*(X : ℝ[X]))
  let q4 : ℝ[X] := (q3 + C (p 2)*(X : ℝ[X]) + C (p 3)*q2)*(q3 + C (p 4)*(X : ℝ[X]) + C (p 5)*q2)
  let q5 : ℝ[X] := (q3 + C (p 6)*(X : ℝ[X]) + C (p 7)*q2)*(q4 + C (p 8)*(X : ℝ[X]) + C (p 9)*q2 + C (p 10)*q3)
  let q6 : ℝ[X] := (q4 + C (p 11)*(X : ℝ[X]) + C (p 12)*q2 + C (p 13)*q3)*(q5 + C (p 14)*(X : ℝ[X]) + C (p 15)*q2 + C (p 16)*q3 + C (p 17)*q4)
  let q7 : ℝ[X] := (q5 + C (p 18)*(X : ℝ[X]) + C (p 19)*q2 + C (p 20)*q3 + C (p 21)*q4)*(q6 + C (p 22)*(X : ℝ[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5)
  change Computes _ 6 (C (p 27) + C (p 28)*(X : ℝ[X]) + C (p 29)*q2 + C (p 30)*q3 + C (p 31)*q4 + C (p 32)*q5 + C (p 33)*q6 + C (p 34)*q7)
  have h0_0 : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have h0_1 : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply addGate (a:=(X : ℝ[X])) (b:=(X : ℝ[X])) (by avail32) (by avail32)
  intro W1 le1 h1_2
  change q2 ∈ W1 at h1_2
  have h1_0 : (1 : ℝ[X]) ∈ W1 := le1 h0_0
  have h1_1 : (X : ℝ[X]) ∈ W1 := le1 h0_1
  apply addGate (a:=q2 + C (p 0)*(X : ℝ[X])) (b:=q2 + C (p 1)*(X : ℝ[X])) (by avail32) (by avail32)
  intro W2 le2 h2_3
  change q3 ∈ W2 at h2_3
  have h2_0 : (1 : ℝ[X]) ∈ W2 := le2 h1_0
  have h2_1 : (X : ℝ[X]) ∈ W2 := le2 h1_1
  have h2_2 : q2 ∈ W2 := le2 h1_2
  apply addGate (a:=q3 + C (p 2)*(X : ℝ[X]) + C (p 3)*q2) (b:=q3 + C (p 4)*(X : ℝ[X]) + C (p 5)*q2) (by avail32) (by avail32)
  intro W3 le3 h3_4
  change q4 ∈ W3 at h3_4
  have h3_0 : (1 : ℝ[X]) ∈ W3 := le3 h2_0
  have h3_1 : (X : ℝ[X]) ∈ W3 := le3 h2_1
  have h3_2 : q2 ∈ W3 := le3 h2_2
  have h3_3 : q3 ∈ W3 := le3 h2_3
  apply addGate (a:=q3 + C (p 6)*(X : ℝ[X]) + C (p 7)*q2) (b:=q4 + C (p 8)*(X : ℝ[X]) + C (p 9)*q2 + C (p 10)*q3) (by avail32) (by avail32)
  intro W4 le4 h4_5
  change q5 ∈ W4 at h4_5
  have h4_0 : (1 : ℝ[X]) ∈ W4 := le4 h3_0
  have h4_1 : (X : ℝ[X]) ∈ W4 := le4 h3_1
  have h4_2 : q2 ∈ W4 := le4 h3_2
  have h4_3 : q3 ∈ W4 := le4 h3_3
  have h4_4 : q4 ∈ W4 := le4 h3_4
  apply addGate (a:=q4 + C (p 11)*(X : ℝ[X]) + C (p 12)*q2 + C (p 13)*q3) (b:=q5 + C (p 14)*(X : ℝ[X]) + C (p 15)*q2 + C (p 16)*q3 + C (p 17)*q4) (by avail32) (by avail32)
  intro W5 le5 h5_6
  change q6 ∈ W5 at h5_6
  have h5_0 : (1 : ℝ[X]) ∈ W5 := le5 h4_0
  have h5_1 : (X : ℝ[X]) ∈ W5 := le5 h4_1
  have h5_2 : q2 ∈ W5 := le5 h4_2
  have h5_3 : q3 ∈ W5 := le5 h4_3
  have h5_4 : q4 ∈ W5 := le5 h4_4
  have h5_5 : q5 ∈ W5 := le5 h4_5
  apply addGate (a:=q5 + C (p 18)*(X : ℝ[X]) + C (p 19)*q2 + C (p 20)*q3 + C (p 21)*q4) (b:=q6 + C (p 22)*(X : ℝ[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5) (by avail32) (by avail32)
  intro W6 le6 h6_7
  change q7 ∈ W6 at h6_7
  have h6_0 : (1 : ℝ[X]) ∈ W6 := le6 h5_0
  have h6_1 : (X : ℝ[X]) ∈ W6 := le6 h5_1
  have h6_2 : q2 ∈ W6 := le6 h5_2
  have h6_3 : q3 ∈ W6 := le6 h5_3
  have h6_4 : q4 ∈ W6 := le6 h5_4
  have h6_5 : q5 ∈ W6 := le6 h5_5
  have h6_6 : q6 ∈ W6 := le6 h5_6
  have hc : C (p 27) ∈ W6 := by simpa using scaled (p 27) h6_0
  exact .finish (by avail32)

private theorem computes_product24 (p : Fin 35 → ℝ) :
    Computes (inputs ℝ) 6 (wire .product24 (fun j=>C (p j)) X) := by
  let q2 : ℝ[X] := ((X : ℝ[X]))*((X : ℝ[X]))
  let q3 : ℝ[X] := (q2 + C (p 0)*(X : ℝ[X]))*(q2 + C (p 1)*(X : ℝ[X]))
  let q4 : ℝ[X] := (q3 + C (p 2)*(X : ℝ[X]) + C (p 3)*q2)*(q3 + C (p 4)*(X : ℝ[X]) + C (p 5)*q2)
  let q5 : ℝ[X] := (q3 + C (p 6)*(X : ℝ[X]) + C (p 7)*q2)*(q4 + C (p 8)*(X : ℝ[X]) + C (p 9)*q2 + C (p 10)*q3)
  let q6 : ℝ[X] := (q5 + C (p 11)*(X : ℝ[X]) + C (p 12)*q2 + C (p 13)*q3 + C (p 14)*q4)*(q5 + C (p 15)*(X : ℝ[X]) + C (p 16)*q2 + C (p 17)*q3 + C (p 18)*q4)
  let q7 : ℝ[X] := (q4 + C (p 19)*(X : ℝ[X]) + C (p 20)*q2 + C (p 21)*q3)*(q6 + C (p 22)*(X : ℝ[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5)
  change Computes _ 6 (C (p 27) + C (p 28)*(X : ℝ[X]) + C (p 29)*q2 + C (p 30)*q3 + C (p 31)*q4 + C (p 32)*q5 + C (p 33)*q6 + C (p 34)*q7)
  have h0_0 : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have h0_1 : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply addGate (a:=(X : ℝ[X])) (b:=(X : ℝ[X])) (by avail32) (by avail32)
  intro W1 le1 h1_2
  change q2 ∈ W1 at h1_2
  have h1_0 : (1 : ℝ[X]) ∈ W1 := le1 h0_0
  have h1_1 : (X : ℝ[X]) ∈ W1 := le1 h0_1
  apply addGate (a:=q2 + C (p 0)*(X : ℝ[X])) (b:=q2 + C (p 1)*(X : ℝ[X])) (by avail32) (by avail32)
  intro W2 le2 h2_3
  change q3 ∈ W2 at h2_3
  have h2_0 : (1 : ℝ[X]) ∈ W2 := le2 h1_0
  have h2_1 : (X : ℝ[X]) ∈ W2 := le2 h1_1
  have h2_2 : q2 ∈ W2 := le2 h1_2
  apply addGate (a:=q3 + C (p 2)*(X : ℝ[X]) + C (p 3)*q2) (b:=q3 + C (p 4)*(X : ℝ[X]) + C (p 5)*q2) (by avail32) (by avail32)
  intro W3 le3 h3_4
  change q4 ∈ W3 at h3_4
  have h3_0 : (1 : ℝ[X]) ∈ W3 := le3 h2_0
  have h3_1 : (X : ℝ[X]) ∈ W3 := le3 h2_1
  have h3_2 : q2 ∈ W3 := le3 h2_2
  have h3_3 : q3 ∈ W3 := le3 h2_3
  apply addGate (a:=q3 + C (p 6)*(X : ℝ[X]) + C (p 7)*q2) (b:=q4 + C (p 8)*(X : ℝ[X]) + C (p 9)*q2 + C (p 10)*q3) (by avail32) (by avail32)
  intro W4 le4 h4_5
  change q5 ∈ W4 at h4_5
  have h4_0 : (1 : ℝ[X]) ∈ W4 := le4 h3_0
  have h4_1 : (X : ℝ[X]) ∈ W4 := le4 h3_1
  have h4_2 : q2 ∈ W4 := le4 h3_2
  have h4_3 : q3 ∈ W4 := le4 h3_3
  have h4_4 : q4 ∈ W4 := le4 h3_4
  apply addGate (a:=q5 + C (p 11)*(X : ℝ[X]) + C (p 12)*q2 + C (p 13)*q3 + C (p 14)*q4) (b:=q5 + C (p 15)*(X : ℝ[X]) + C (p 16)*q2 + C (p 17)*q3 + C (p 18)*q4) (by avail32) (by avail32)
  intro W5 le5 h5_6
  change q6 ∈ W5 at h5_6
  have h5_0 : (1 : ℝ[X]) ∈ W5 := le5 h4_0
  have h5_1 : (X : ℝ[X]) ∈ W5 := le5 h4_1
  have h5_2 : q2 ∈ W5 := le5 h4_2
  have h5_3 : q3 ∈ W5 := le5 h4_3
  have h5_4 : q4 ∈ W5 := le5 h4_4
  have h5_5 : q5 ∈ W5 := le5 h4_5
  apply addGate (a:=q4 + C (p 19)*(X : ℝ[X]) + C (p 20)*q2 + C (p 21)*q3) (b:=q6 + C (p 22)*(X : ℝ[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5) (by avail32) (by avail32)
  intro W6 le6 h6_7
  change q7 ∈ W6 at h6_7
  have h6_0 : (1 : ℝ[X]) ∈ W6 := le6 h5_0
  have h6_1 : (X : ℝ[X]) ∈ W6 := le6 h5_1
  have h6_2 : q2 ∈ W6 := le6 h5_2
  have h6_3 : q3 ∈ W6 := le6 h5_3
  have h6_4 : q4 ∈ W6 := le6 h5_4
  have h6_5 : q5 ∈ W6 := le6 h5_5
  have h6_6 : q6 ∈ W6 := le6 h5_6
  have hc : C (p 27) ∈ W6 := by simpa using scaled (p 27) h6_0
  exact .finish (by avail32)

theorem wire_computes (s : Shape) (p : Fin 35 → ℝ) :
    Computes (inputs ℝ) 6 (wire s (fun j=>C (p j)) X) := by
  cases s
  · exact computes_square16 _
  · exact computes_product20 _
  · exact computes_product24 _

theorem output_computes (s : Shape) (v : R33) : Computes (inputs ℝ) 6 (output s v) :=
  wire_computes s (weights v)

end
end MultiplicationBudget.Rank32


-- Source MatrixCertificates.Interval

/-! Outward-rounded dyadic intervals with an exact two-point secant semantics.
All endpoint computations use integers with a fixed denominator. -/
namespace MatrixCertificates.Dyadic

def scale : ℤ := 2^80

structure I where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq, Inhabited

namespace I

def point (u : ℤ) : I := ⟨u,u⟩
instance : Zero I := ⟨point 0⟩
instance : One I := ⟨point scale⟩
instance : Add I := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Neg I := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
def rawLo (a b : I) : ℤ :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def rawHi (a b : I) : ℤ :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
instance : Mul I := ⟨fun a b => ⟨rawLo a b / scale, -((-rawHi a b) / scale)⟩⟩
def bound (a : I) := max |a.lo| |a.hi|
def Mem (a : I) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (scale : ℝ)*x ∧ (scale : ℝ)*x ≤ (a.hi : ℝ)

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]
theorem mem_zero : (0 : I).Mem 0 := by
  change ((0:ℤ):ℝ) ≤ (scale:ℝ)*0 ∧ (scale:ℝ)*0 ≤ ((0:ℤ):ℝ)
  simp
theorem mem_one : (1 : I).Mem 1 := by change (scale:ℝ) ≤ _ ∧ _ ≤ (scale:ℝ); simp
theorem mem_point (u : ℤ) : (point u).Mem ((u:ℝ) / (scale:ℝ)) := by
  change (u:ℝ) ≤ _ ∧ _ ≤ (u:ℝ)
  rw [mul_div_cancel₀ _ scale_pos.ne']
  simp

theorem Mem.add {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a+b).Mem (x+y) := by
  change ((a.lo+b.lo:ℤ):ℝ) ≤ _ ∧ _ ≤ ((a.hi+b.hi:ℤ):ℝ)
  push_cast
  rw [mul_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Mem.neg {a : I} {x : ℝ} (hx : a.Mem x) : (-a).Mem (-x) := by
  change ((-a.hi:ℤ):ℝ) ≤ _ ∧ _ ≤ ((-a.lo:ℤ):ℝ)
  push_cast; rw [mul_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private theorem corner_lower {a b c d x y L : ℝ}
    (hax:a≤x) (hxb:x≤b) (hcy:c≤y) (hyd:y≤d)
    (h1:L≤a*c) (h2:L≤a*d) (h3:L≤b*c) (h4:L≤b*d) : L≤x*y := by
  by_cases hy : 0 ≤ y
  · apply le_trans _ (mul_le_mul_of_nonneg_right hax hy)
    by_cases ha : 0 ≤ a
    · exact h1.trans (mul_le_mul_of_nonneg_left hcy ha)
    · exact h2.trans (mul_le_mul_of_nonpos_left hyd (le_of_not_ge ha))
  · apply le_trans _ (mul_le_mul_of_nonpos_right hxb (le_of_not_ge hy))
    by_cases hb : 0 ≤ b
    · exact h3.trans (mul_le_mul_of_nonneg_left hcy hb)
    · exact h4.trans (mul_le_mul_of_nonpos_left hyd (le_of_not_ge hb))

private theorem corner_upper {a b c d x y U : ℝ}
    (hax:a≤x) (hxb:x≤b) (hcy:c≤y) (hyd:y≤d)
    (h1:a*c≤U) (h2:a*d≤U) (h3:b*c≤U) (h4:b*d≤U) : x*y≤U := by
  have nh := corner_lower (neg_le_neg hxb) (neg_le_neg hax) hcy hyd
    (show -U≤(-b)*c by linarith) (show -U≤(-b)*d by linarith)
    (show -U≤(-a)*c by linarith) (show -U≤(-a)*d by linarith)
  linarith

theorem Mem.mul {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a*b).Mem (x*y) := by
  have hL : (rawLo a b : ℝ) ≤ ((scale:ℝ)*x)*((scale:ℝ)*y) := by
    apply corner_lower hx.1 hx.2 hy.1 hy.2
    all_goals exact_mod_cast (by unfold rawLo; omega : _)
  have hU : ((scale:ℝ)*x)*((scale:ℝ)*y) ≤ (rawHi a b : ℝ) := by
    apply corner_upper hx.1 hx.2 hy.1 hy.2
    all_goals exact_mod_cast (by unfold rawHi; omega : _)
  have hn : scale ≠ 0 := by decide +kernel
  have hf : ((rawLo a b / scale : ℤ):ℝ)*(scale:ℝ) ≤ (rawLo a b:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (rawLo a b) hn
  have hg : (((-rawHi a b) / scale : ℤ):ℝ)*(scale:ℝ) ≤ -(rawHi a b:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (-rawHi a b) hn
  constructor
  · change ((rawLo a b / scale : ℤ):ℝ) ≤ (scale:ℝ)*(x*y)
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    nlinarith only [hf,hL]
  · change (scale:ℝ)*(x*y) ≤ ((-((-rawHi a b)/scale) : ℤ):ℝ)
    push_cast
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    nlinarith only [hg,hU]

theorem Mem.abs_le {a : I} {x : ℝ} (hx : a.Mem x) :
    |x| ≤ (a.bound:ℝ)/(scale:ℝ) := by
  apply (le_div_iff₀ scale_pos).mpr
  have hl : (-(a.bound:ℝ)) ≤ (a.lo:ℝ) := by
    exact_mod_cast (show -a.bound ≤ a.lo by unfold bound; have := neg_abs_le a.lo; omega)
  have hr : (a.hi:ℝ) ≤ (a.bound:ℝ) := by
    exact_mod_cast (le_max_of_le_right (le_abs_self a.hi) : a.hi ≤ a.bound)
  have h := _root_.abs_le.mpr ⟨hl.trans hx.1,hx.2.trans hr⟩
  rwa [abs_mul,abs_of_pos scale_pos,mul_comm] at h

end I

structure Jet (n : ℕ) where
  val : I
  slope : Fin n → I

namespace Jet
instance : Zero (Jet n) := ⟨⟨0,fun _=>0⟩⟩
instance : One (Jet n) := ⟨⟨1,fun _=>0⟩⟩
instance : Add (Jet n) := ⟨fun a b=>⟨a.val+b.val, fun j=>a.slope j + b.slope j⟩⟩
instance : Neg (Jet n) := ⟨fun a=>⟨-a.val,fun j=> -(a.slope j)⟩⟩
instance : Mul (Jet n) := ⟨fun a b=>⟨a.val*b.val, fun j=>a.slope j*b.val + a.val*b.slope j⟩⟩
end Jet

structure Covers {n : ℕ} (X : Set (Fin n → ℝ)) (a : Jet n) (f : (Fin n → ℝ) → ℝ) : Prop where
  value : ∀ x ∈ X, a.val.Mem (f x)
  secant : ∀ x ∈ X, ∀ y ∈ X, ∃ s : Fin n → ℝ,
    (∀ j, (a.slope j).Mem (s j)) ∧ f x - f y = ∑ j, s j*(x j-y j)

namespace Covers
variable {n : ℕ} {X : Set (Fin n → ℝ)} {a b : Jet n} {f g : (Fin n → ℝ) → ℝ}

theorem const {v : ℝ} {i : I} (h : i.Mem v) : Covers X (⟨i,fun _=>0⟩ : Jet n) (fun _=>v) := by
  refine ⟨fun _ _=>h, fun x _ y _=>⟨fun _=>0,fun _=>I.mem_zero,?_⟩⟩
  simp

theorem zero : Covers X (0:Jet n) (fun _=>0) := const I.mem_zero
theorem one : Covers X (1:Jet n) (fun _=>1) := const I.mem_one

theorem param (j : Fin n) {i : I} (h : ∀ x ∈ X, i.Mem (x j)) :
    Covers X (⟨i,fun k=>if k=j then 1 else 0⟩ : Jet n) (fun x=>x j) := by
  refine ⟨h,fun x _ y _=>⟨fun k=>if k=j then 1 else 0,?_,?_⟩⟩
  · intro k
    by_cases e : k=j
    · simpa only [e,if_true] using I.mem_one
    · simpa only [e,if_false] using I.mem_zero
  · simp [ite_mul]

theorem add (ha : Covers X a f) (hb : Covers X b g) :
    Covers X (a+b) (fun x=>f x+g x) := by
  refine ⟨fun x hx=>(ha.value x hx).add (hb.value x hx),?_⟩
  intro x hx y hy
  obtain ⟨u,hu,eu⟩ := ha.secant x hx y hy
  obtain ⟨v,hv,ev⟩ := hb.secant x hx y hy
  refine ⟨fun j=>u j+v j,fun j=>(hu j).add (hv j),?_⟩
  simp only [add_mul, Finset.sum_add_distrib]
  linarith

theorem neg (ha : Covers X a f) : Covers X (-a) (fun x=> -(f x)) := by
  refine ⟨fun x hx=>(ha.value x hx).neg,?_⟩
  intro x hx y hy
  obtain ⟨u,hu,eu⟩ := ha.secant x hx y hy
  refine ⟨fun j=> -u j,fun j=>(hu j).neg,?_⟩
  simp only [neg_mul, Finset.sum_neg_distrib, ← eu]
  ring

theorem mul (ha : Covers X a f) (hb : Covers X b g) :
    Covers X (a*b) (fun x=>f x*g x) := by
  refine ⟨fun x hx=>(ha.value x hx).mul (hb.value x hx),?_⟩
  intro x hx y hy
  obtain ⟨u,hu,eu⟩ := ha.secant x hx y hy
  obtain ⟨v,hv,ev⟩ := hb.secant x hx y hy
  refine ⟨fun j=>u j*g x+f y*v j,fun j=>((hu j).mul (hb.value x hx)).add ((ha.value y hy).mul (hv j)),?_⟩
  calc
    _ = g x*(f x-f y) + f y*(g x-g y) := by ring
    _ = _ := by
      rw [eu,ev,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _=>by ring)

end Covers
end MatrixCertificates.Dyadic


-- Source MatrixCertificates.Degree30Tools

namespace Degree30Tools

open scoped NNReal
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- The input is an offset from the certificate center. The residual at the
center and the Lipschitz estimate are separate numerical obligations. -/
theorem exists_root_of_bounds {n : ℕ} (F : Vec n → Vec n) (y : Vec n)
    (T : Vec n →ₗ[ℝ] Vec n) (inj : Function.Injective T)
    {r a : ℝ} (hr : 0 ≤ r) (K : ℝ≥0) (hk : K < 1)
    (space : a + (K : ℝ)*r ≤ r)
    (center : ‖T (F 0 - y)‖ ≤ a)
    (change_bound : ∀ x z : Vec n, ‖x‖ ≤ r → ‖z‖ ≤ r →
      ∀ i, |(x i - T (F x - y) i) - (z i - T (F z - y) i)| ≤ K * dist x z) :
    ∃ x : Vec n, ‖x‖ ≤ r ∧ F x = y := by
  let H : Vec n → Vec n := fun x => x - T (F x - y)
  let ball := Metric.closedBall (0 : Vec n) r
  have mem (x : Vec n) : x ∈ ball ↔ ‖x‖ ≤ r := by
    change dist x 0 ≤ r ↔ _
    rw [dist_zero_right]
  have L (x z : Vec n) (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) :
      dist (H x) (H z) ≤ (K : ℝ) * dist x z := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Real.dist_eq]
    exact change_bound x z hx hz i
  have h0 : ‖(0 : Vec n)‖ ≤ r := by simpa using hr
  have H0 : ‖H 0‖ ≤ a := by simpa only [H, zero_sub, norm_neg] using center
  have maps : Set.MapsTo H ball ball := by
    intro x hx
    apply (mem _).mpr
    calc
      ‖H x‖ ≤ dist (H x) (H 0) + ‖H 0‖ := by
        simpa only [dist_zero_right] using dist_triangle (H x) (H 0) 0
      _ ≤ K * dist x 0 + a := add_le_add (L x 0 ((mem _).mp hx) h0) H0
      _ ≤ K * r + a := by
        rw [dist_zero_right]
        exact add_le_add_right (mul_le_mul_of_nonneg_left ((mem _).mp hx) K.coe_nonneg) _
      _ ≤ r := by linarith
  have contraction : ContractingWith K (maps.restrict H ball ball) :=
    ⟨hk, LipschitzWith.of_dist_le_mul fun x z => L x z ((mem _).mp x.property) ((mem _).mp z.property)⟩
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps contraction ((mem _).mpr h0) (edist_ne_top _ _)
  refine ⟨x, (mem _).mp hx, sub_eq_zero.mp (inj ?_)⟩
  rw [map_zero]
  change x - T (F x-y) = x at hfix
  exact sub_eq_self.mp hfix

/-- A bound on the sum of absolute values of a secant row controls its effect
on every simultaneous change of all coordinates in the sup metric. -/
theorem secant_bound {n : ℕ} (d x z : Vec n) :
    |∑ j, d j * (x j-z j)| ≤ (∑ j, |d j|) * dist x z := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq] using dist_le_pi_dist x z j) (abs_nonneg _)

end Degree30Tools


-- Source MatrixCertificates.IntervalBounds

namespace MatrixCertificates.Dyadic

open scoped Matrix

abbrev V (n : ℕ) := Fin n → ℝ
abbrev RI (n : ℕ) := Fin n → Fin n → I
abbrev RM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def dotI (a b : Fin n → I) : I :=
  (List.ofFn fun j => a j*b j).foldr (·+·) 0

def rowBound (a : Fin n → I) : ℤ :=
  (List.ofFn fun j => (a j).bound).sum

def errI (r J : RI n) (i j : Fin n) : I :=
  (if i=j then 1 else 0) + -(dotI (r i) fun k=>J k j)

def dotR (a b : V n) := ∑ j, a j*b j

noncomputable def lin (r : RM n) : V n →ₗ[ℝ] V n := r.mulVecLin

theorem lin_apply (R : RM n) (v : V n) (i : Fin n) :
    lin R v i = dotR (R i) v := rfl

private theorem sumI_mem : ∀ {n : ℕ} (a : Fin n → I) (b : V n),
    (∀ j, (a j).Mem (b j)) →
      ((List.ofFn a).foldr (·+·) 0).Mem (∑ j, b j) := by
  intro n
  induction n with
  | zero => intro a b _; simpa using I.mem_zero
  | succ n ih =>
    intro a b h
    rw [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ]
    exact (h 0).add (ih (fun j=>a j.succ) (fun j=>b j.succ) (fun j=>h j.succ))

theorem dot_mem {a b : Fin n → I} {v w : V n}
    (ha : ∀ j, (a j).Mem (v j)) (hb : ∀ j, (b j).Mem (w j)) :
    (dotI a b).Mem (dotR v w) :=
  sumI_mem _ _ (fun j=>(ha j).mul (hb j))

theorem abs_row_sum {a : Fin n → I} {v : V n} (ha : ∀ j, (a j).Mem (v j)) :
    (∑ j, |v j|) ≤ (rowBound a : ℝ)/(scale:ℝ) := by
  calc
    _ ≤ ∑ j, ((a j).bound : ℝ)/(scale:ℝ) :=
      Finset.sum_le_sum (fun j _=>(ha j).abs_le)
    _ = _ := by simp only [rowBound,List.sum_ofFn,Int.cast_sum,Finset.sum_div]

theorem err_mem {r J : RI n} {R S : RM n}
    (hr : ∀ i j, (r i j).Mem (R i j)) (hs : ∀ i j, (J i j).Mem (S i j))
    (i j : Fin n) : (errI r J i j).Mem ((1-R*S) i j) := by
  have hd : (if i=j then (1:I) else 0).Mem ((1 : RM n) i j) := by
    by_cases h : i=j <;> simp [h,Matrix.one_apply,I.mem_one,I.mem_zero]
  exact hd.add (dot_mem (hr i) (fun k=>hs k j)).neg

theorem correction_bound {r J : RI n} {R S : RM n}
    (hr : ∀ i j, (r i j).Mem (R i j)) (hs : ∀ i j, (J i j).Mem (S i j))
    (x z : V n) (i : Fin n) :
    |(lin (1-R*S) (x-z)) i| ≤
      ((rowBound (errI r J i) : ℝ)/(scale:ℝ)) * dist x z := by
  apply (Degree30Tools.secant_bound ((1-R*S) i) x z).trans
  exact mul_le_mul_of_nonneg_right (abs_row_sum (err_mem hr hs i)) dist_nonneg

/-- The rowwise two-point estimates required by the fixed-point theorem.
The target y cancels exactly. -/
theorem change_bound {X : Set (V n)} {F : V n → V n}
    {val : Fin n → I} {r J : RI n} {R : RM n}
    (hr : ∀ i j, (r i j).Mem (R i j))
    (hf : ∀ i, Covers X (⟨val i,J i⟩ : Jet n) (fun x=>F x i))
    (x z y : V n) (hx : x ∈ X) (hz : z ∈ X) (i : Fin n) :
    |(x i - lin R (F x-y) i) - (z i - lin R (F z-y) i)| ≤
      ((rowBound (errI r J i):ℝ)/(scale:ℝ)) * dist x z := by
  choose vals hs heq using fun k => (hf k).secant x hx z hz
  let S : RM n := vals
  have diff : F x - F z = lin S (x-z) := by
    funext j
    exact heq j
  have eqv : (x-lin R (F x-y))-(z-lin R (F z-y)) = lin (1-R*S) (x-z) := by
    calc
      _ = (x-z) - lin R (F x-F z) := by simp only [map_sub]; abel
      _ = _ := by
        rw [diff]
        change (x-z)-R *ᵥ (S *ᵥ (x-z)) = (1-R*S) *ᵥ (x-z)
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have ec := congrFun eqv i
  change |((x-lin R (F x-y))-(z-lin R (F z-y))) i| ≤ _
  rw [ec]
  exact correction_bound hr hs x z i

theorem dot_abs_bound {r : Fin n → I} {row v : V n} {η : ℝ}
    (hr : ∀ j, (r j).Mem (row j)) (hv : ∀ j, |v j| ≤ η) (hη : 0 ≤ η) :
    |dotR row v| ≤ ((rowBound r:ℝ)/(scale:ℝ))*η := by
  calc
    _ ≤ ∑ j, |row j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |row j| * η := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |row j|)*η := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_row_sum hr) hη

/-- Center displacement from one residual enclosure and a target radius. -/
theorem center_bound {r : RI n} {R : RM n} {C : Fin n → I}
    (hr : ∀ i j, (r i j).Mem (R i j)) (v e y : V n)
    (hc : ∀ j, (C j).Mem (v j-e j)) {η : ℝ} (hy : ∀ j, |e j-y j| ≤ η)
    (hη : 0 ≤ η) (i : Fin n) :
    |lin R (v-y) i| ≤ ((dotI (r i) C).bound:ℝ)/(scale:ℝ) +
      ((rowBound (r i):ℝ)/(scale:ℝ))*η := by
  have decomp : v-y = (v-e)+(e-y) := by abel
  rw [decomp,map_add,Pi.add_apply]
  exact (abs_add_le ..).trans (add_le_add (dot_mem (hr i) hc).abs_le
    (dot_abs_bound (hr i) hy hη))

/-- The same strict error bound certifies nonsingularity of the preconditioner. -/
theorem injective_of_error {r J : RI n} {R S : RM n} {K : ℝ}
    (hr : ∀ i j, (r i j).Mem (R i j)) (hs : ∀ i j, (J i j).Mem (S i j))
    (hk : K < 1) (hk0 : 0 ≤ K)
    (hrows : ∀ i, (rowBound (errI r J i):ℝ)/(scale:ℝ) ≤ K) :
    Function.Injective (lin R) := by
  have hcomp : Function.Injective ((lin R).comp (lin S)) := by
    intro x z hx
    have eqRS : R *ᵥ (S *ᵥ (x-z)) = 0 := by
      change lin R (lin S (x-z)) = 0
      simp only [map_sub, sub_eq_zero]
      exact hx
    have eqI : lin (1-R*S) (x-z) = x-z := by
      change (1-R*S) *ᵥ (x-z) = x-z
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,eqRS,sub_zero]
    have hh : dist x z ≤ K*dist x z := by
      apply (dist_pi_le_iff (mul_nonneg hk0 dist_nonneg)).mpr
      intro i
      rw [Real.dist_eq]
      have ec := correction_bound hr hs x z i
      rw [eqI] at ec
      exact ec.trans (mul_le_mul_of_nonneg_right (hrows i) dist_nonneg)
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x:=x) (y:=z)])
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hcomp y
  exact ⟨lin S v,hv⟩

end MatrixCertificates.Dyadic


-- Source MatrixCertificates.IntervalRoot

namespace MatrixCertificates.Dyadic

open scoped NNReal

/-- One interval certificate covers every target in the specified neighborhood.
Inputs to F are offsets from the center of the parameter box. -/
theorem roots_in_box {n : ℕ} (F : V n → V n) (base : V n)
    (vals C : Fin n → I) (r J : RI n) (R : RM n)
    (rad eta disp : ℝ) (K : ℝ≥0) (hrad : 0 ≤ rad) (heta : 0 ≤ eta)
    (hdisp : 0 ≤ disp) (hK : K < 1) (hroom : disp+(K:ℝ)*rad ≤ rad)
    (hr : ∀ i j, (r i j).Mem (R i j))
    (hf : ∀ i, Covers {x : V n | ‖x‖ ≤ rad}
      (⟨vals i,J i⟩ : Jet n) (fun x=> F x i))
    (hc : ∀ i, (C i).Mem (F 0 i-base i))
    (hlip : ∀ i, (rowBound (errI r J i):ℝ)/(scale:ℝ) ≤ K)
    (hcenter : ∀ i, ((dotI (r i) C).bound:ℝ)/(scale:ℝ) +
      ((rowBound (r i):ℝ)/(scale:ℝ))*eta ≤ disp) :
    ∀ y : V n, (∀ i, |base i-y i| ≤ eta) →
      ∃ x : V n, ‖x‖ ≤ rad ∧ F x = y := by
  intro y hy
  have h0 : (0:V n) ∈ {x : V n | ‖x‖≤rad} := by simpa using hrad
  choose S hs _ using fun i => (hf i).secant 0 h0 0 h0
  have inj : Function.Injective (lin R) :=
    injective_of_error (S:=show RM n from S) hr hs (show (K:ℝ)<1 from hK) K.coe_nonneg hlip
  apply Degree30Tools.exists_root_of_bounds F y (lin R) inj hrad K hK hroom
  · apply (pi_norm_le_iff_of_nonneg hdisp).2
    intro i
    rw [Real.norm_eq_abs]
    exact (center_bound hr (F 0) base y hc hy heta i).trans (hcenter i)
  · intro x z hx hz i
    exact (change_bound hr hf x z y hx hz i).trans
      (mul_le_mul_of_nonneg_right (hlip i) dist_nonneg)

/-- Integer-scaled specialization, convenient for machine-generated rows.
eb is a residual integer bound, rb a row norm bound, and lb the contraction
bound, all in units of 1/2^80. Cross multiplication avoids any floating point. -/
theorem roots_of_raw {n : ℕ} (F : V n → V n) (base : V n)
    (vals C : Fin n → I) (r J : RI n) (R : RM n)
    (rad eta eb rb lb : ℤ) (hrad : 0 ≤ rad) (heta : 0 ≤ eta) (he : 0 ≤ eb)
    (hrb : 0 ≤ rb) (hl : 0 ≤ lb) (hL : lb < scale)
    (room : eb*scale+rb*eta+lb*rad ≤ rad*scale)
    (hr : ∀ i j, (r i j).Mem (R i j))
    (hf : ∀ i, Covers {x : V n | ‖x‖ ≤ (rad:ℝ)/(scale:ℝ)}
      (⟨vals i,J i⟩ : Jet n) (fun x=> F x i))
    (hc : ∀ i, (C i).Mem (F 0 i-base i))
    (boundJ : ∀ i, rowBound (errI r J i) ≤ lb)
    (boundC : ∀ i, (dotI (r i) C).bound ≤ eb)
    (boundR : ∀ i, rowBound (r i) ≤ rb) :
    ∀ y : V n, (∀ i, |base i-y i| ≤ (eta:ℝ)/(scale:ℝ)) →
      ∃ x : V n, ‖x‖ ≤ (rad:ℝ)/(scale:ℝ) ∧ F x = y := by
  have hd := I.scale_pos
  have ln : 0 ≤ (lb:ℝ)/(scale:ℝ) := div_nonneg (by exact_mod_cast hl) hd.le
  let K : ℝ≥0 := ⟨(lb:ℝ)/(scale:ℝ),ln⟩
  have hk : K < 1 := by
    change (lb:ℝ)/(scale:ℝ)<1
    exact (div_lt_one hd).2 (by exact_mod_cast hL)
  have rr : 0 ≤ (rad:ℝ)/(scale:ℝ) := div_nonneg (by exact_mod_cast hrad) hd.le
  have ee : 0 ≤ (eta:ℝ)/(scale:ℝ) := div_nonneg (by exact_mod_cast heta) hd.le
  let a : ℝ := (eb:ℝ)/(scale:ℝ) + ((rb:ℝ)/(scale:ℝ))*((eta:ℝ)/(scale:ℝ))
  have ha : 0 ≤ a := add_nonneg (div_nonneg (by exact_mod_cast he) hd.le)
    (mul_nonneg (div_nonneg (by exact_mod_cast hrb) hd.le) ee)
  have hs : a+(K:ℝ)*((rad:ℝ)/(scale:ℝ)) ≤ (rad:ℝ)/(scale:ℝ) := by
    change (eb:ℝ)/(scale:ℝ) + ((rb:ℝ)/(scale:ℝ))*((eta:ℝ)/(scale:ℝ)) +
      ((lb:ℝ)/(scale:ℝ))*((rad:ℝ)/(scale:ℝ)) ≤ (rad:ℝ)/(scale:ℝ)
    have e : (eb:ℝ)*scale + rb*eta + lb*rad ≤ rad*(scale:ℝ) := by exact_mod_cast room
    field_simp [hd] <;> linarith only [e]
  refine roots_in_box F base vals C r J R _ _ a K rr ee ha hk hs hr hf hc ?_ ?_
  · intro i
    exact div_le_div_of_nonneg_right (by exact_mod_cast boundJ i) hd.le
  · intro i
    exact add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast boundC i) hd.le)
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast boundR i) hd.le) ee)

end MatrixCertificates.Dyadic


-- Source MatrixCertificates.Degree32CubicChart

/-! Coefficient and interval interpretations of the actual product20 circuit.
The relation theorem uses exact, untruncated coefficient convolution. -/
namespace MultiplicationBudget.Cubic32
open Polynomial
open Degree30 (padd pscale pmul)

def chartList {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) : List R :=
  let y : List R := [1]
  let x : List R := [0,1]
  let a := pmul x x
  let b := pmul (padd a (pscale (p 0) x)) (padd a (pscale (p 1) x))
  let c := pmul (padd (padd b (pscale (p 2) x)) (pscale (p 3) a)) (padd (padd b (pscale (p 4) x)) (pscale (p 5) a))
  let d := pmul (padd (padd b (pscale (p 6) x)) (pscale (p 7) a)) (padd (padd (padd c (pscale (p 8) x)) (pscale (p 9) a)) (pscale (p 10) b))
  let e := pmul (padd (padd (padd c (pscale (p 11) x)) (pscale (p 12) a)) (pscale (p 13) b)) (padd (padd (padd (padd d (pscale (p 14) x)) (pscale (p 15) a)) (pscale (p 16) b)) (pscale (p 17) c))
  let f := pmul (padd (padd (padd (padd d (pscale (p 18) x)) (pscale (p 19) a)) (pscale (p 20) b)) (pscale (p 21) c)) (padd (padd (padd (padd (padd e (pscale (p 22) x)) (pscale (p 23) a)) (pscale (p 24) b)) (pscale (p 25) c)) (pscale (p 26) d))
  (padd (padd (padd (padd (padd (padd (padd (pscale (p 27) y) (pscale (p 28) x)) (pscale (p 29) a)) (pscale (p 30) b)) (pscale (p 31) c)) (pscale (p 32) d)) (pscale (p 33) e)) (pscale (p 34) f))

def chart {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) (i : Fin 33) : R :=
  (chartList p)[i.val]?.getD 0

section
set_option linter.unusedSectionVars false
variable {A B : Type*} [Zero A] [One A] [Add A] [Mul A] [Zero B] [One B] [Add B] [Mul B]
variable (P : A → B → Prop)

private theorem padd_rel
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
    {x x' y y'} (hx : List.Forall₂ P x x') (hy : List.Forall₂ P y y') :
    List.Forall₂ P (padd x y) (padd x' y') := by
  induction hx generalizing y y' with
  | nil => simpa [padd] using hy
  | cons h hs ih =>
    cases hy with
    | nil => exact .cons h hs
    | cons v vs => exact .cons (add h v) (ih vs)

private theorem pscale_rel (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
    {x x' a b} (h : P a b) (hx : List.Forall₂ P x x') :
    List.Forall₂ P (pscale a x) (pscale b x') := by
  induction hx with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (mul h hv) ih

private theorem pmul_rel (zero : P 0 0)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
    {x x' y y'} (hx : List.Forall₂ P x x') (hy : List.Forall₂ P y y') :
    List.Forall₂ P (pmul x y) (pmul x' y') := by
  induction hx with
  | nil => exact .nil
  | cons h _ ih => exact padd_rel P add (pscale_rel P mul h hy) (.cons zero ih)

private theorem getD_rel (zero : P 0 0) {a b} (h : List.Forall₂ P a b) (n : ℕ) :
    P (a[n]?.getD 0) (b[n]?.getD 0) := by
  induction h generalizing n with
  | nil => simpa using zero
  | cons h hs ih => cases n with
    | zero => simpa using h
    | succ n => simpa using ih n

theorem chart_rel (zero : P 0 0) (one : P 1 1)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
    (a : Fin 35 → A) (b : Fin 35 → B) (h : ∀ i, P (a i) (b i)) (i : Fin 33) :
    P (chart a i) (chart b i) := by
  apply getD_rel P zero
  have hy : List.Forall₂ P [1] [1] := .cons one .nil
  have hx : List.Forall₂ P [0,1] [0,1] := .cons zero hy
  have ha := pmul_rel P zero add mul hx hx
  have hb := pmul_rel P zero add mul (padd_rel P add ha (pscale_rel P mul (h 0) hx)) (padd_rel P add ha (pscale_rel P mul (h 1) hx))
  have hc := pmul_rel P zero add mul (padd_rel P add (padd_rel P add hb (pscale_rel P mul (h 2) hx)) (pscale_rel P mul (h 3) ha)) (padd_rel P add (padd_rel P add hb (pscale_rel P mul (h 4) hx)) (pscale_rel P mul (h 5) ha))
  have hd := pmul_rel P zero add mul (padd_rel P add (padd_rel P add hb (pscale_rel P mul (h 6) hx)) (pscale_rel P mul (h 7) ha)) (padd_rel P add (padd_rel P add (padd_rel P add hc (pscale_rel P mul (h 8) hx)) (pscale_rel P mul (h 9) ha)) (pscale_rel P mul (h 10) hb))
  have he := pmul_rel P zero add mul (padd_rel P add (padd_rel P add (padd_rel P add hc (pscale_rel P mul (h 11) hx)) (pscale_rel P mul (h 12) ha)) (pscale_rel P mul (h 13) hb)) (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add hd (pscale_rel P mul (h 14) hx)) (pscale_rel P mul (h 15) ha)) (pscale_rel P mul (h 16) hb)) (pscale_rel P mul (h 17) hc))
  have hf := pmul_rel P zero add mul (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add hd (pscale_rel P mul (h 18) hx)) (pscale_rel P mul (h 19) ha)) (pscale_rel P mul (h 20) hb)) (pscale_rel P mul (h 21) hc)) (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add he (pscale_rel P mul (h 22) hx)) (pscale_rel P mul (h 23) ha)) (pscale_rel P mul (h 24) hb)) (pscale_rel P mul (h 25) hc)) (pscale_rel P mul (h 26) hd))
  exact (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (pscale_rel P mul (h 27) hy) (pscale_rel P mul (h 28) hx)) (pscale_rel P mul (h 29) ha)) (pscale_rel P mul (h 30) hb)) (pscale_rel P mul (h 31) hc)) (pscale_rel P mul (h 32) hd)) (pscale_rel P mul (h 33) he)) (pscale_rel P mul (h 34) hf))
end

theorem chart_actual (p : Fin 35 → ℝ) (i : Fin 33) :
    chart p i = (Rank32.wire .product20 (fun j=>C (p j)) X).coeff i.val := by
  have eq : Degree30.readPoly (chartList p) = Rank32.wire .product20 (fun j=>C (p j)) X := by
    simp only [chartList,Degree30.read_add,Degree30.read_scale,Degree30.read_mul,
      Degree30.readPoly,Rank32.wire,smul_eq_C_mul,C_0,C_1,mul_zero,mul_one,add_zero,zero_add]
  rw [←eq,Degree30.read_coeff]
  rfl

end MultiplicationBudget.Cubic32


-- Source MatrixCertificates.Degree32CubicModel

/-! A single dyadic certificate suffices for the full coefficient neighborhood
of a sparse target, including variations in the leading coefficient. -/
namespace MultiplicationBudget.Cubic32
open MatrixCertificates.Dyadic Polynomial
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

structure Box where
  center : Fin 35 → ℤ
  slot : Fin 35 → Option (Fin 33)
  radius : ℤ

noncomputable def scaled (a : ℤ) : ℝ := (a : ℝ)/(scale : ℝ)
def cp (d : Box) (k : Fin 35) := I.point (d.center k)
noncomputable def domain (d : Box) := {w : V 33 | ∀ j, |w j| ≤ scaled d.radius}
def inputJet (d : Box) (k : Fin 35) : Jet 33 :=
  let c : Jet 33 := ⟨cp d k, fun _=>0⟩
  match d.slot k with
  | none => c
  | some j => c + ⟨⟨-d.radius,d.radius⟩,fun i => if i=j then 1 else 0⟩

noncomputable def par (d : Box) (w : V 33) (k : Fin 35) : ℝ :=
  match d.slot k with
  | none => scaled (d.center k)
  | some j => scaled (d.center k) + w j

theorem input_cover (d : Box) (k : Fin 35) :
    Covers (domain d) (inputJet d k) (fun w=>par d w k) := by
  have cc := @Covers.const 33 (domain d) _ _ (I.mem_point (d.center k))
  cases h : d.slot k with
  | none => simpa only [inputJet,par,h,cp,scaled] using cc
  | some j =>
    have hr : ∀ w ∈ domain d, (⟨-d.radius,d.radius⟩ : I).Mem (w j) := by
      intro w hw
      obtain ⟨lo,hi⟩ := abs_le.mp (hw j)
      have hs := I.scale_pos
      have l : -(d.radius : ℝ) / (scale : ℝ) ≤ w j := by simpa only [scaled,neg_div] using lo
      exact ⟨by simpa [mul_comm] using (div_le_iff₀ hs).mp l,
             by simpa [mul_comm] using (le_div_iff₀ hs).mp hi⟩
    simpa only [inputJet,par,h,cp,scaled] using cc.add (Covers.param j hr)

theorem system_cover (d : Box) (i : Fin 33) :
    Covers (domain d) (chart (inputJet d) i) (fun w=>chart (par d w) i) := by
  let params (k : Fin 35) : V 33 → ℝ := fun w => par d w k
  have h := chart_rel (Covers (domain d)) Covers.zero Covers.one
    (fun {_ _ _ _} hu hv => hu.add hv) (fun {_ _ _ _} hu hv => hu.mul hv)
    (inputJet d) params (input_cover d) i
  have eq : chart params i = (fun w => chart (par d w) i) := by
    funext w
    exact chart_rel (fun (f : V 33 → ℝ) (a : ℝ) => f w = a) rfl rfl
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· + ·) h1 h2) (fun {_ _ _ _} h1 h2 => congrArg₂ (· * ·) h1 h2)
      params (par d w) (fun _=>rfl) i
  rwa [eq] at h

theorem system_center (d : Box) (i : Fin 33) : (chart (cp d) i).Mem (chart (par d 0) i) := by
  apply chart_rel I.Mem I.mem_zero I.mem_one (fun {_ _ _ _} h1 h2=>h1.add h2) (fun {_ _ _ _} h1 h2=>h1.mul h2)
  intro k
  cases h : d.slot k <;> simpa [par,h,cp,scaled] using I.mem_point (d.center k)

def targetRaw (κ : ℤ) (i : Fin 33) : ℤ := if i=32 then scale else if i=3 then κ else 0
noncomputable def targetPoly (κ : ℤ) : ℝ[X] := X^32 + C (scaled κ)*X^3
theorem target_coeff (κ : ℤ) (i : Fin 33) :
    (targetPoly κ).coeff i.val = scaled (targetRaw κ i) := by
  simp only [targetPoly,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,targetRaw]
  by_cases h : i=32
  · subst i
    norm_num [scaled,scale]
  by_cases g : i=3
  · subst i
    norm_num [h,scaled,scale]
  have h' : i.val≠32 := fun e=>h (Fin.ext e)
  have g' : i.val≠3 := fun e=>g (Fin.ext e)
  simp [h,g,h',g',scaled]

/-- A dyadic certificate in the raw product20 chart covers every target in
its full 33-coefficient cube. All integer numerators share denominator 2^80. -/
theorem covers_raw_of_bounds (d : Box) (target : Fin 33 → ℤ) (eta eb rb lb : ℤ)
    (rnum : Fin 33 → Fin 33 → ℤ) (fc : Fin 33 → I) (ji : RI 33)
    (hrad : 0 ≤ d.radius) (heta : 0 ≤ eta) (he : 0 ≤ eb) (hrb : 0 ≤ rb)
    (hl : 0 ≤ lb) (hL : lb < scale) (room : eb*scale+rb*eta+lb*d.radius ≤ d.radius*scale)
    (hcenter : ∀ i, chart (cp d) i = fc i)
    (hjac : ∀ i, (chart (inputJet d) i).slope = ji i)
    (boundJ : ∀ i, rowBound (errI (fun k j=>I.point (rnum k j)) ji i) ≤ lb)
    (boundC : ∀ i, (dotI (fun j=>I.point (rnum i j)) (fun j=>fc j + -(I.point (target j)))).bound ≤ eb)
    (boundR : ∀ i, rowBound (fun j=>I.point (rnum i j)) ≤ rb)
    (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33, |scaled (target i) - p.coeff i.val| ≤ scaled eta) :
    Computes (inputs ℝ) 6 p := by
  let base (i : Fin 33) := scaled (target i)
  let R (i j : Fin 33) := scaled (rnum i j)
  have hh := roots_of_raw (fun w=>chart (par d w)) base (fun i => (chart (inputJet d) i).val)
    (fun j=>fc j + -(I.point (target j))) (fun k j=>I.point (rnum k j)) ji R
    d.radius eta eb rb lb hrad heta he hrb hl hL room (fun i j=>I.mem_point _)
  have hf (i) : Covers {x : V 33 | ‖x‖ ≤ scaled d.radius}
      (⟨(chart (inputJet d) i).val,ji i⟩ : Jet 33) (fun x => chart (par d x) i) := by
    rw [← hjac]
    have eq : {x : V 33 | ‖x‖ ≤ scaled d.radius} = domain d := by
      ext x
      change ‖x‖ ≤ scaled d.radius ↔ ∀ j, |x j| ≤ scaled d.radius
      have hn : 0 ≤ scaled d.radius := div_nonneg (by exact_mod_cast hrad) I.scale_pos.le
      simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := x) hn)
    have pack (z : Jet 33) : (⟨z.val,z.slope⟩ : Jet 33) = z := rfl
    rw [eq,pack]
    exact system_cover d i
  have hc (i : Fin 33) : (fc i + -(I.point (target i))).Mem (chart (par d 0) i - base i) := by
    rw [←hcenter]
    exact (system_center d i).add (I.mem_point _).neg
  obtain ⟨w,_,hw⟩ := hh hf hc boundJ boundC boundR (fun i=>p.coeff i.val)
    near
  have eq : Rank32.wire .product20 (fun j=>C (par d w j)) X = p := by
    ext i
    by_cases lt : i < 33
    · exact (chart_actual (par d w) ⟨i,lt⟩).symm.trans (congrFun hw ⟨i,lt⟩)
    · have hh := Rank32.wire_degree .product20 (par d w)
      rw [coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]
  exact eq ▸ Rank32.wire_computes .product20 (par d w)

theorem covers_of_bounds (d : Box) (κ eta eb rb lb : ℤ)
    (rnum : Fin 33 → Fin 33 → ℤ) (fc : Fin 33 → I) (ji : RI 33)
    (hrad : 0 ≤ d.radius) (heta : 0 ≤ eta) (he : 0 ≤ eb) (hrb : 0 ≤ rb)
    (hl : 0 ≤ lb) (hL : lb < scale) (room : eb*scale+rb*eta+lb*d.radius ≤ d.radius*scale)
    (hcenter : ∀ i, chart (cp d) i = fc i)
    (hjac : ∀ i, (chart (inputJet d) i).slope = ji i)
    (boundJ : ∀ i, rowBound (errI (fun k j=>I.point (rnum k j)) ji i) ≤ lb)
    (boundC : ∀ i, (dotI (fun j=>I.point (rnum i j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb)
    (boundR : ∀ i, rowBound (fun j=>I.point (rnum i j)) ≤ rb)
    (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33, |(targetPoly κ).coeff i.val - p.coeff i.val| ≤ scaled eta) :
    Computes (inputs ℝ) 6 p := by
  apply covers_raw_of_bounds d (targetRaw κ) eta eb rb lb rnum fc ji
    hrad heta he hrb hl hL room hcenter hjac boundJ boundC boundR p hd
  simpa only [target_coeff] using near

end MultiplicationBudget.Cubic32


-- Source MatrixCertificates.Taylor32Data

/-! Interval certificate for the normalized degree-32 Taylor polynomial. -/
namespace MultiplicationBudget.Taylor32
open MatrixCertificates.Dyadic Cubic32
def box : Box := ⟨![0,0,-125534197164144650655158,476397530392159089088299,339873671109297192901057,-732528289222471573247785,112248895656964524778042,904705866135100732015498,193970882986324451841003,608001951441953917402918,416496152078883224415698,-251305508871028603468665,162061251850040559740651,67715134530315797290938,312766816043354073453665,379222945698025888333064,396355595628413324180154,929331544562586374816236,50923153743827157858322,176585314469047689774394,98011452183267592155472,525458945993853369772333,341661430701777286285040,363296269101536220040054,-634874034891856144487028,-1454595368655532929386503,-153067449536907485206489,797108028761615,19130592690278760,75245800266836631760594,-58571181109159538156782,104840586410433914417244,-158187063529088993692058,1566000538010617953282647,1208925819614629174706176], ![some 0,none,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,none,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32],274877906944⟩
def eta : ℤ := 1
def eb : ℤ := 3474
def lb : ℤ := 28787868873310678
def rb : ℤ := 190567282795231309306265600
def target : Fin 33 → ℤ := ![797108028761615,19130592690278760,229567112283345124,1836536898266760988,11019221389600565929,52892262670082716459,211569050680330865838,725379602332562968587,2176138806997688905761,5803036818660503748695,13927288364785208996869,30386810977713183265822,60773621955426366534877,112197455917710215015954,192338495858931801468203,307741593374290751690026,461612390061439655330717,651688080086653669841202,868917440117344457842273,1097579924324527562567014,1317095909764385045112702,1505252459760010782506290,1642093704289891025117150,1713487799187359101465019,1713500634686544001080748,1644849710586124708357613,1519141754113647664427868,1345252572196236422336124,1179279852249947513086862,867516213149386676293784,1041019455779264011552540,0,1208925819614629174706176]

private def lo : Fin 33 → ℤ := ![797108028761615,19130592690278760,229567112283345121,1836536898266760983,11019221389600565921,52892262670082716450,211569050680330865823,725379602332562968568,2176138806997688905738,5803036818660503748669,13927288364785208996838,30386810977713183265790,60773621955426366534842,112197455917710215015917,192338495858931801468167,307741593374290751689984,461612390061439655330680,651688080086653669841167,868917440117344457842238,1097579924324527562566980,1317095909764385045112668,1505252459760010782506259,1642093704289891025117122,1713487799187359101464992,1713500634686544001080728,1644849710586124708357596,1519141754113647664427855,1345252572196236422336114,1179279852249947513086857,867516213149386676293781,1041019455779264011552538,0,1208925819614629174706176]
private def hi : Fin 33 → ℤ := ![797108028761615,19130592690278760,229567112283345126,1836536898266760994,11019221389600565938,52892262670082716470,211569050680330865852,725379602332562968606,2176138806997688905782,5803036818660503748717,13927288364785208996893,30386810977713183265857,60773621955426366534914,112197455917710215015987,192338495858931801468238,307741593374290751690062,461612390061439655330753,651688080086653669841232,868917440117344457842304,1097579924324527562567046,1317095909764385045112729,1505252459760010782506314,1642093704289891025117171,1713487799187359101465036,1713500634686544001080766,1644849710586124708357621,1519141754113647664427876,1345252572196236422336128,1179279852249947513086864,867516213149386676293781,1041019455779264011552538,0,1208925819614629174706176]
def fc (i : Fin 33) : I := ⟨lo i,hi i⟩

private def jl0 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176,0,0,0,0,0,0,0]
private def jl1 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176,0,0,0,0,0,0]
private def jl2 : Fin 33 → ℤ := ![0,29474558658861353349117,0,-10886589261126587672084,0,-25380948848978236837171,0,-14687686291697261933184,0,0,405147275580048378908767,0,0,-325532431942774747782556,0,0,0,341661430701424723562840,0,0,0,50923153743540701366746,0,0,0,0,0,1208925819614629174706176,0,-35292296473297856369257,18010217873978114113336,-65016415886424668562842,14391683328759389987244]
private def jl3 : Fin 33 → ℤ := ![-58571181109434416063726,417132408481618222100,29474558658861353349117,17696304470271089890660,-10886589261126587672084,-73385272129132155146284,-25380948848978236837171,-117481185662941350444320,-14687686291697261933184,0,492593262294615762887808,405147275580048378908767,0,153626451056165584505807,-325532431942774747782556,0,9503301950621169003539,338463652828573116097089,341661430701424723562840,0,-9974157479467537980490,179255754991869167799459,50923153743540701366746,-1486604893479303466779,758638023004264409254,0,0,0,-274877906944,209998267991182770784173,198335264338541556672486,-44138211277174292700921,64917477208509683859555]
private def jl4 : Fin 33 → ℤ := ![-94931074355230002394382,-18435582392590543363330,417132408481618222100,45534743756028316307538,17696304470271089890660,52422021959244540214504,-73385272129132155146284,50828380664920935371674,-117481185662941350444320,-3339593217,527994444277764990833333,492593262294615762887808,-92119825146,240101511791617720298551,153626451056165584505807,-74017505528,-61031930944751387469124,-321922981578338758307121,338463652828573116097089,-77684815257,49468005509760685806190,289610896613640410432263,179255754991869167799459,3612650806348444174942,11024905039660760519352,0,0,0,1208925819614629174706176,-288665079582535545411080,448088583538062502820145,18352529182802226328306,118474678181569551078253]
private def jl5 : Fin 33 → ℤ := ![-84483925011494478838955,-75147340760214129326622,-18435582392590543363330,243619979953314633992074,45534743756028316307538,188311384718027014847919,52422021959244540214504,182084314257510664454077,50828380664920935371674,-14687686291738400149493,951375458683404559906173,527994444277764990833333,405147275579936376168218,-318771178040277541926279,240101511791617720298551,-325532431942814492190978,97406638491710603996596,-325930382992378631855327,-321922981578338758307121,341661430701347765838092,-13390020828393921146637,420631916832488793039997,289610896613640410432263,10523911406273240299694,52597748923677386203596,0,0,0,0,214339473944327908525066,362993298036266548319977,-84558849479377240285415,138496929785698445352641]
private def jl6 : Fin 33 → ℤ := ![27135868307719947569400,128461943507996024178920,-75147340760214129326622,310829947630684875677354,243619979953314633992074,-113605573888807900905414,188311384718027014847919,-143797127717463132596770,182084314257510664454077,-117481185663067289722364,960697591814701158583112,951375458683404559906173,492593262294495710850398,242408764652636898089746,-318771178040277541926279,153626451056094046583870,-43385601121057907463082,-388415098135660706590162,-325930382992378631855327,338463652828499919285557,-66647218134648421174910,456155833103456492762661,420631916832488793039997,4253929799605165091123,135511165708613072768384,0,0,0,0,-256130758830862239973375,688274140514622000976807,5876043813047288805085,104872313584792335407364]
private def jl7 : Fin 33 → ℤ := ![120971375616364946429289,359112747521622952386761,128461943507996024178920,489812501368407598516554,310829947630684875677354,-299059006706186024847045,-113605573888807900905414,-71847292854944949344164,-143797127717463132596770,50828380664779558448321,1084028735523180603569650,960697591814701158583112,527994444277548673098562,-355924428751704070878010,242408764652636898089746,240101511791532669730306,-23573322110548925353134,226910489398591556260776,-388415098135660706590162,-321922981578412866296241,19213162123073049638419,576947046338569137231420,456155833103456492762661,11589820124522608766734,265963938521700570850482,0,0,0,0,-549755813888,346618548507294967281521,-5064179070783284753179,52640126130014560389638]
private def jl8 : Fin 33 → ℤ := ![138389684283946583019920,142177124961778512175139,359112747521622952386761,372690840141088262421484,489812501368407598516554,-181548154571393874864033,-299059006706186024847045,-289738553972657310208189,-71847292854944949344164,182084314257227041431534,1111176400005006085275354,1084028735523180603569650,951375458683186122563728,-30971720097049644693496,-355924428751704070878010,-318771178040376654228313,138635214986942836171270,-48951087864251987624351,226910489398591556260776,-325930382992466947223788,-125054591851170269684088,346618548506977204284479,576947046338569137231420,-24674352974770214540058,442953492848612249894182,0,0,0,0,1208925819614629174706176,-63845700596566986299514,-57256885968410211485591,-36850028690797393518659]
private def jl9 : Fin 33 → ℤ := ![184549798624875916700097,254994297100950426015560,142177124961778512175139,259683314816161616270187,372690840141088262421484,-503430193403566263864294,-181548154571393874864033,-860670830945582584204778,-289738553972657310208189,-143797127717731786609801,1953668844656401003704346,1111176400005006085275354,960697591814454678985225,1570175562005961883798464,-30971720097049644693496,242408764652508929519148,-551723336606200955658095,-1503768467848514231693122,-48951087864251987624351,-388415098135712300062135,485669366654374937791170,461613245396906546865635,346618548506977204284479,45321834938974976977740,608780317691849256667894,0,0,0,0,0,326588369600547905408177,192252339511083911393805,-200500119175937372499181]
private def jl10 : Fin 33 → ℤ := ![99588156309190804454941,374579732438399745257497,254994297100950426015560,313867074136596243456368,259683314816161616270187,-202982132005521505888700,-503430193403566263864294,-295676776991959604479364,-860670830945582584204778,-71847292855266326175954,1444381217195179261286038,1953668844656401003704346,1084028735522927951307511,21380033402090125645009,1570175562005961883798464,-355924428751780544294678,297910502659251843171802,150901540336557408793842,-1503768467848514231693122,226910489398580426072011,319867617672951637163183,326588369600473647810223,461613245396906546865635,79984872927901258279702,741357407717678487213214,0,0,0,0,0,648575107303963614135178,325047078915068690920962,-322261832735155453257217]
private def jl11 : Fin 33 → ℤ := ![-25378538804032447544949,-282534333510047270289649,374579732438399745257497,485942640032320701407229,313867074136596243456368,563047479508845787020235,-202982132005521505888700,-183949766989108265398893,-295676776991959604479364,-289738553972984444842794,2061436717789917804049920,1444381217195179261286038,1111176400004561872409542,106292699552632539510837,21380033402090125645009,-30971720097491657484014,405159659389445590856893,242928113551017185271512,150901540336557408793842,-48951087864593904987902,-453331405986306740593090,648575107303816145229229,326588369600473647810223,283144200654221946503272,823060302524870149447870,0,0,0,0,0,-824633720832,321486049549381772442627,-386055057005854758666969]
private def jl12 : Fin 33 → ℤ := ![312236450794243338551224,212757119390260199298987,-282534333510047270289649,556062794355199023590978,485942640032320701407229,-17971616995015335787515,563047479508845787020235,-1026560968880943104537,-183949766989108265398893,-860670830945930192203373,1424603922161979259441349,2061436717789917804049920,1953668844656072589438246,211517096395525793394717,106292699552632539510837,1570175562005847571109186,-623166749091440940979857,321486049549204264452161,242928113551017185271512,-1503768467848548542730980,-4496178361974771554500,-824633720833,648575107303816145229229,287424252594119068509550,949865924924574834717808,0,0,0,0,0,1208925819614629174706176,546447457020920778142926,-488888380044551331698696]
private def jl13 : Fin 33 → ℤ := ![532489439435899679945691,797949466977556692518236,212757119390260199298987,1417926391972325876298038,556062794355199023590978,-441459914568085020357002,-17971616995015335787515,257336642628901357847094,-1026560968880943104537,-295676776992767052117211,3091608968259116879339047,1424603922161979259441349,1444381217194710544842815,400224471274758923773115,211517096395525793394717,21380033401946607511803,534542573100688518540249,393380007483648970771345,321486049549204264452161,150901540336502173335793,-647877309133802013732770,1208925819614354296799232,-824633720833,499241404589788266227119,1024656846413967569277258,0,0,0,0,0,0,409440144243388554963082,-418177092947523865315432]
private def jl14 : Fin 33 → ℤ := ![925701859669893789615015,459124309383222450154370,797949466977556692518236,1271486819016919523103136,1417926391972325876298038,239397445196096425210393,-441459914568085020357002,589280358941003083666205,257336642628901357847094,-183949766989344295122903,1828277529392596536355006,3091608968259116879339047,2061436717789593886620082,266228974602918395354303,400224471274758923773115,106292699552450379028433,-685123519387833214295837,409440144243295459052611,393380007483648970771345,242928113550944087806820,558617262091939623548470,0,1208925819614354296799232,346892132804823899562730,1216336242082170620190782,0,0,0,0,0,0,374147727436826545957804,-292319481477160857113987]
private def jl15 : Fin 33 → ℤ := ![1564477323073982841979584,633768050574664455787274,459124309383222450154370,1928761034698939390099806,1271486819016919523103136,352147509300535360798354,239397445196096425210393,809186986133693493589551,589280358941003083666205,-1026560969864574603045,2074864175017756105001954,1828277529392596536355006,1424603922161276308947198,545281792842596250907769,266228974602918395354303,211517096395340840867367,-5412127415194693353788,374147727436741474613857,409440144243295459052611,321486049549114820194011,-58235529139363992368835,0,0,602414432433005558647059,1383253260598154049368666,0,0,0,0,0,0,602414432432806005120154,-472605149174430299013996]
private def jl16 : Fin 33 → ℤ := ![2395912478899481251992541,1003566201172202768024228,633768050574664455787274,2469475093272001906234200,1928761034698939390099806,531040955115637310121202,352147509300535360798354,1124012744780504744941571,809186986133693493589551,257336642628523599155435,1846344317035975058121021,2074864175017756105001954,3091608968258701177157454,602414432433036351925101,545281792842596250907769,400224471274523571141695,1519919526745465774152703,602414432432669031936511,374147727436741474613857,393380007483555874860872,-1531968786947399759260321,0,0,35536894007645917927281,1710395070240589758314347,0,0,0,0,0,0,507124627106427922509383,-195299246720758883147989]
private def jl17 : Fin 33 → ℤ := ![3518782498205343420933535,1311805681413920941325889,1003566201172202768024228,3355053469251609852335659,2469475093272001906234200,859847352820949374374254,531040955115637310121202,1440465341067322888924515,1124012744780504744941571,589280358940523770267394,2134068766004742668855114,1846344317035975058121021,1828277529392124766861480,103252028537671440672254,602414432433036351925101,266228974602696033725524,61088427926678478325734,507124627106312615719010,602414432432669031936511,409440144243210387708663,102174904800716607299358,0,0,540927843544283171193318,1298518972626623276970430,0,0,0,0,0,0,540927843544406163945255,-49011069768411464424687]
private def jl18 : Fin 33 → ℤ := ![4741088827620876087184539,1650297092658738982461930,1311805681413920941325889,3854059614166822695315675,3355053469251609852335659,1031429704476600896736543,859847352820949374374254,1633982547566750353447245,1440465341067322888924515,809186986133163894298370,1714343748789101876333366,2134068766004742668855114,2074864175017336294908449,540927843544283171193318,103252028537671440672254,545281792842427812344520,40127973994597336852453,540927843544283171193318,507124627106312615719010,374147727436604501430213,232677258385328514863613,0,0,392444348473012142647882,1566846055221553805178526,0,0,0,0,0,0,392444348473101374161802,360558655069607134605493]
private def jl19 : Fin 33 → ℤ := ![6217473093317119492347730,2242603120582283794894223,1650297092658738982461930,4577308559564127395986052,3854059614166822695315675,1020433488615513471590585,1031429704476600896736543,1476658455354486343663856,1633982547566750353447245,1124012744779937118083911,1868527851245563150824360,1714343748789101876333366,1846344317035489827062041,392444348473012142647882,540927843544283171193318,602414432432849911317847,110089975376531420655028,392444348473012142647882,540927843544283171193318,602414432432553725146136,229530953113511664350160,0,0,-1374389534721,1043659072326389556861948,0,0,0,0,0,0,-1374389534720,1097579924305545301791906]
private def jl20 : Fin 33 → ℤ := ![7415949068969974994099813,2345224114320912996771959,2242603120582283794894223,4874863528965153539062276,4577308559564127395986052,1424735074760203902718083,1020433488615513471590585,2087318144651574937049321,1476658455354486343663856,1440465341066737866649049,1043659072325420130206618,1868527851245563150824360,2134068766004352872215973,-1374389534721,392444348473012142647882,103252028537548447920314,449355811776158868108758,-1374389534721,392444348473012142647882,507124627106189622967072,382332951103963892502557,0,0,1208925819614354296799232,745720796347090560949691,0,0,0,0,0,0,1208925819614629174706176,-248904628264164601419068]
private def jl21 : Fin 33 → ℤ := ![8614223696486541836228818,2441445284542844829290436,2345224114320912996771959,5053536878839447402258686,4874863528965153539062276,1283648831109538978257823,1424735074760203902718083,1197752156165613100372269,2087318144651574937049321,1633982547566194266473578,1675052340909190752329990,1043659072325420130206618,1714343748788677022288156,1208925819614354296799232,-1374389534721,540927843544077464895339,95912299720237568634996,1208925819614354296799232,-1374389534721,540927843544193939679398,310729054181400136602345,0,0,0,653176739200062482184752,0,0,0,0,0,0,0,1505252459741897148505158]
private def jl22 : Fin 33 → ℤ := ![9422398541691999273995093,3318748711535467470456400,2441445284542844829290436,4783704138540304329063306,5053536878839447402258686,1167301382208781380469206,1283648831109538978257823,1306353478399892014801387,1197752156165613100372269,1476658455353969462389331,653176739200062482184752,1675052340909190752329990,1868527851245325850225171,0,1208925819614354296799232,392444348473012142647881,490311853875365278044326,0,1208925819614354296799232,392444348473012142647881,233610755766935351436609,0,0,0,1297150214607632290458457,0,0,0,0,0,0,0,1642093704272557042784890]
private def jl23 : Fin 33 → ℤ := ![9779468785895997216403216,1746106622435181799011093,3318748711535467470456400,5319328788681869286420715,4783704138540304329063306,2210334437301011850507167,1167301382208781380469206,2594300429215264580916915,1306353478399892014801387,2087318144651052471420481,1297150214607632290458457,653176739200062482184752,1043659072325039267399303,0,0,-1649267441665,767387651777590334973652,0,0,-1649267441665,767387651777640675692134,0,0,0,-1649267441665,0,0,0,0,0,0,0,1713487799171180407626707]
private def jl24 : Fin 33 → ℤ := ![9756402079688548301233229,3037663218797354445093238,1746106622435181799011093,3499076910764762767454258,5319328788681869286420715,1534775303555581696861980,2210334437301011850507167,-3298534883329,2594300429215264580916915,1197752156165316069980449,-1649267441665,1297150214607632290458457,1675052340909042237134081,0,0,1208925819614354296799232,-268558821566138777469485,0,0,1208925819614354296799232,135313777002857473558054,0,0,0,1208925819614354296799232,0,0,0,0,0,0,0,1713500634671808909289830]
private def jl25 : Fin 33 → ℤ := ![10242208672408525362468682,1969635850296624838712932,3037663218797354445093238,5861086494122998205134851,3499076910764762767454258,699747259593868114996930,1534775303555581696861980,2417851639228708593598464,-3298534883329,1306353478399185664393531,1208925819614354296799232,-1649267441665,653176739199767544372853,0,0,0,755267317487859745008297,0,0,0,755267317488092694576413,0,0,0,0,0,0,0,0,0,0,0,1644849710573046684165497]
private def jl26 : Fin 33 → ℤ := ![8071515433122607080788424,2979151230926891715044802,1969635850296624838712932,1582927626103830487961255,5861086494122998205134851,1510534634975952439584711,699747259593868114996930,0,2417851639228708593598464,2594300429215264580916913,0,1208925819614354296799232,1297150214607632290458456,0,0,0,136313589642208140066536,0,0,0,136313589642208140066536,0,0,0,0,0,0,0,0,0,0,0,1519141754103121748221889]
private def jl27 : Fin 33 → ℤ := ![9431177042703698135682896,1693865776155157190859643,2979151230926891715044802,5320643234998224544147063,1582927626103830487961255,272627179284416280133072,1510534634975952439584711,0,0,-3848290697217,0,0,-1924145348609,0,0,0,-1924145348609,0,0,0,-1924145348609,0,0,0,0,0,0,0,0,0,0,0,1345252572187349118074155]
private def jl28 : Fin 33 → ℤ := ![6072613492009501082280566,-5772436045826,1693865776155157190859643,-5772436045826,5320643234998224544147063,-3848290697217,272627179284416280133072,0,0,2417851639228708593598464,0,0,1208925819614354296799232,0,0,0,1208925819614354296799232,0,0,0,1208925819614354296799232,0,0,0,0,0,0,0,0,0,0,0,1179279852243782489315776]
private def jl29 : Fin 33 → ℤ := ![7287136190437798015139785,3626777458843062890397696,-5772436045826,3626777458843062890397696,-5772436045826,2417851639228708593598464,-3848290697217,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,867516213143949030281926]
private def jl30 : Fin 33 → ℤ := ![-15393162788868,0,3626777458843062890397696,0,3626777458843062890397696,0,2417851639228708593598464,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1041019455777064988296979]
private def jl31 : Fin 33 → ℤ := ![9671406556914834374393856,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2199023255552]
private def jl32 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176]
def jl : Fin 33 → Fin 33 → ℤ := ![jl0,jl1,jl2,jl3,jl4,jl5,jl6,jl7,jl8,jl9,jl10,jl11,jl12,jl13,jl14,jl15,jl16,jl17,jl18,jl19,jl20,jl21,jl22,jl23,jl24,jl25,jl26,jl27,jl28,jl29,jl30,jl31,jl32]
private def jh0 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176,0,0,0,0,0,0,0]
private def jh1 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176,0,0,0,0,0,0]
private def jh2 : Fin 33 → ℤ := ![0,29474558659063585979626,0,-10886589261021825349541,0,-25380948848818093943898,0,-14687686291574281897159,0,0,405147275580902743385956,0,0,-325532431941948332671985,0,0,0,341661430702129849007240,0,0,0,50923153744113614349898,0,0,0,0,0,1208925819614629174706176,0,-35292296473086213374077,18010217874117366746465,-65016415886168158167378,14391683328937916787021]
private def jh3 : Fin 33 → ℤ := ![-58571181108884660249838,417132410022598284707,29474558659063585979626,17696304471216256512569,-10886589261021825349541,-73385272128205604239627,-25380948848818093943898,-117481185662001121392118,-14687686291574281897159,0,492593262296079501282810,405147275580902743385956,0,153626451057351773418492,-325532431941948332671985,0,9503301950702284605861,338463652829829819947237,341661430702129849007240,0,-9974157479387139544795,179255754992747731916568,50923153744113614349898,-1486604893453663395952,758638023018665186055,0,0,0,274877906944,209998267991944169593241,198335264339372311175435,-44138211276570972279068,64917477209016826051851]
private def jh4 : Fin 33 → ℤ := ![-94931074353703763649895,-18435582388802286676448,417132410022598284707,45534743758470982806434,17696304471216256512569,52422021961300073192193,-73385272128205604239627,50828380666987499601507,-117481185662001121392118,3339593217,527994444280640849098923,492593262296079501282810,92119825146,240101511793090833916584,153626451057351773418492,74017505528,-61031930944337578953068,-321922981576093337867185,338463652829829819947237,77684815257,49468005510185308299075,289610896615073872903273,179255754992747731916568,3612650806532305376397,11024905039823482210872,0,0,0,1208925819614629174706176,-288665079581774146602009,448088583539164723464430,18352529183942049124313,118474678182690627662542]
private def jh5 : Fin 33 → ℤ := ![-84483925007327462202612,-75147340753046871205990,-18435582388802286676448,243619979958186810583748,45534743758470982806434,188311384721477813638019,52422021961300073192193,182084314261197038621340,50828380666987499601507,-14687686291533143680851,951375458687897746815467,527994444280640849098923,405147275581014746126505,-318771178037736188534839,240101511793090833916584,-325532431941908588263563,97406638492520760050461,-325930382989699874257270,-321922981576093337867185,341661430702206806731988,-13390020827519013163128,420631916834794262004023,289610896615073872903273,10523911406781421896751,52597748924258197805475,0,0,0,0,214339473945977175966732,362993298038063645759539,-84558849477364840616732,138496929787894160001628]
private def jh6 : Fin 33 → ℤ := ![27135868315370846644906,128461943520002438330429,-75147340753046871205990,310829947639947919259644,243619979958186810583748,-113605573883344992667522,188311384721477813638019,-143797127711965666988122,182084314261197038621340,-117481185661875182114075,960697591821379184386317,951375458687897746815467,492593262296199553320220,242408764656248092110785,-318771178037736188534839,153626451057423311340429,-43385601119528016086373,-388415098130997177002411,-325930382989699874257270,338463652829903016758769,-66647218132879742974305,456155833106275349357960,420631916834794262004023,4253929800621141064642,135511165709866854578086,0,0,0,0,-256130758829762728345597,688274140516768841073160,5876043816198905190572,104872313588518639320595]
private def jh7 : Fin 33 → ℤ := ![120971375630255990685305,359112747539310902768236,128461943520002438330429,489812501382992407625472,310829947639947919259644,-299059006698000878978221,-113605573883344992667522,-71847292846931010671784,-143797127711965666988122,50828380667128876524861,1084028735531394000796114,960697591821379184386317,527994444280857166833694,-355924428747992517016247,242408764656248092110785,240101511793175884484828,-23573322108343161375729,226910489403870592925322,-388415098130997177002411,-321922981576019229878065,19213162125714054515393,576947046341572719380140,456155833106275349357960,11589820126358026203993,265963938524204626938905,0,0,0,0,549755813888,346618548509854170109761,-5064179066671179154794,52640126135691952704286]
private def jh8 : Fin 33 → ℤ := ![138389684308347615648464,142177124985539452357053,359112747539310902768236,372690840162091017282964,489812501382992407625472,-181548154560258567064408,-299059006698000878978221,-289738553960649247686417,-71847292846931010671784,182084314261480661643884,1111176400015600078377773,1084028735531394000796114,951375458688116184157911,-30971720092474413741223,-355924428747992517016247,-318771178037637076232806,138635214990117862624470,-48951087858313019001888,226910489403870592925322,-325930382989611558888810,-125054591847425484270905,346618548510171933106804,576947046341572719380140,-24674352972063196041368,442953492852688910174676,0,0,0,0,1208925819614629174706176,-63845700594116971616731,-57256885963310539660199,-36850028682868138252794]
private def jh9 : Fin 33 → ℤ := ![184549798659721892705986,254994297131006917884001,142177124985539452357053,259683314843823143608516,372690840162091017282964,-503430193389883509695410,-181548154560258567064408,-860670830931811903905165,-289738553960649247686417,-143797127711697012975096,1953668844668995780039325,1111176400015600078377773,960697591821625663984205,1570175562010552564090299,-30971720092474413741223,242408764656376060681384,-551723336601575211495610,-1503768467841841728459137,-48951087858313019001888,-388415098130945583530438,485669366659623478216607,461613245400116234762786,346618548510171933106804,45321834943095982602349,608780317697697023661755,0,0,0,0,0,326588369603686228639705,192252339517529934521840,-200500119164752238808346]
private def jh10 : Fin 33 → ℤ := ![99588156357026439808710,374579732475565424941454,254994297131006917884001,313867074173707095511581,259683314843823143608516,-202982131988339038308206,-503430193389883509695410,-295676776972991267152687,-860670830931811903905165,-71847292846609633839995,1444381217210434045727919,1953668844668995780039325,1084028735531646653058254,21380033407497032120630,1570175562010552564090299,-355924428747916043599579,297910502665140637876621,150901540343617926190165,-1503768467841841728459137,226910489403881723114087,319867617679526128542667,326588369603760486237659,461613245400116234762786,79984872932846040203520,741357407725477221663273,0,0,0,0,0,648575107305612881576846,325047078922192461072721,-322261832721059364704109]
private def jh11 : Fin 33 → ℤ := ![-25378538740550728417627,-282534333467883802989993,374579732475565424941454,485942640074809931627602,313867074173707095511581,563047479529122676469209,-202982131988339038308206,-183949766969546901648413,-295676776972991267152687,-289738553960322113051810,2061436717805804628126470,1444381217210434045727919,1111176400016044291243587,106292699558944733569714,21380033407497032120630,-30971720092032400950706,405159659396753428491977,242928113558755185202818,150901540343617926190165,-48951087857971101638337,-453331405977512510819095,648575107305760350482796,326588369603760486237659,283144200660180382800810,823060302534754782087318,0,0,0,0,0,824633720832,321486049557270185232534,-386055056988541193515049]
private def jh12 : Fin 33 → ℤ := ![312236450875126484701214,212757119439048598357528,-282534333467883802989993,556062794408040540220781,485942640074809931627602,-17971616971289909822088,563047479529122676469209,-1026560946794095629175,-183949766969546901648413,-860670830931464295906575,1424603922179888709243625,2061436717805804628126470,1953668844669324194305425,211517096402474687376734,106292699558944733569714,1570175562010666876779575,-623166749082896821502392,321486049557447693223002,242928113558755185202818,-1503768467841807417421279,-4496178352718327160235,824633720833,648575107305760350482796,287424252600815216396285,949865924935914085295128,0,0,0,0,0,1208925819614629174706176,546447457029121646614759,-488888380023939555549096]
private def jh13 : Fin 33 → ℤ := ![532489439528615257947036,797949467028428837598523,212757119439048598357528,1417926392028095337918632,556062794408040540220781,-441459914540847740640426,-17971616971289909822088,257336642651581329561839,-1026560946794095629175,-295676776972183819514841,3091608968276863670804032,1424603922179888709243625,1444381217210902762171143,400224471282319153965907,211517096402474687376734,21380033407640550253836,534542573112023541067933,393380007492578483573364,321486049557447693223002,150901540343673161648214,-647877309120867600447257,1208925819614904052613120,824633720833,499241404596969928934169,1024656846427187438802922,0,0,0,0,0,0,409440144252108950702158,-418177092923498017473448]
private def jh14 : Fin 33 → ℤ := ![925701859779820806064271,459124309442939840327811,797949467028428837598523,1271486819083538322924757,1417926392028095337918632,239397445228511531370843,-441459914540847740640426,589280358965860331471567,257336642651581329561839,-183949766969310871924404,1828277529411742789918406,3091608968276863670804032,2061436717806128545556309,266228974610657898048542,400224471282319153965907,106292699559126894052120,-685123519376625660337604,409440144252202046612631,393380007492578483573364,242928113558828282667510,558617262105403633614566,0,1208925819614904052613120,346892132811395882673114,1216336242096000022999004,0,0,0,0,0,0,374147727444727734558588,-292319481450530372386426]
private def jh15 : Fin 33 → ℤ := ![1564477323194684894972969,633768050630460049971140,459124309442939840327811,1928761034763781193630192,1271486819083538322924757,352147509334317044648007,239397445228511531370843,809186986161337700368238,589280358965860331471567,-1026560945810464130667,2074864175036839640445034,1828277529411742789918406,1424603922180591659737777,545281792850010764982155,266228974610657898048542,211517096402659639904083,-5412127402289528117060,374147727444812805902536,409440144252202046612631,321486049557537137481152,-58235529124520815527815,0,0,602414432440030812610881,1383253260612888477501882,0,0,0,0,0,0,602414432440230366137785,-472605149144039550728073]
private def jh16 : Fin 33 → ℤ := ![2395912479041454150343948,1003566201233857239486865,633768050630460049971140,2469475093344968601123152,1928761034763781193630192,531040955152196444057502,352147509334317044648007,1124012744808964197036889,809186986161337700368238,257336642651959088253500,1846344317055219307549029,2074864175036839640445034,3091608968277279372985625,602414432440000019332839,545281792850010764982155,400224471282554506597327,1519919526757969147810998,602414432440367339321429,374147727444812805902536,393380007492671579483837,-1531968786932459989066601,0,0,35536894012951988833126,1710395070254455313615593,0,0,0,0,0,0,507124627112267588920705,-195299246688276569138689]
private def jh17 : Fin 33 → ℤ := ![3518782498346413370743720,1311805681471415624059484,1003566201233857239486865,3355053469321335657789057,2469475093344968601123152,859847352855701838577569,531040955152196444057502,1440465341097011650692025,1124012744808964197036889,589280358966339644870378,2134068766022966735860643,1846344317055219307549029,1828277529412214559411933,103252028543558060670029,602414432440000019332839,266228974610880259677324,61088427940645879425332,507124627112382895711080,602414432440367339321429,409440144252287117956579,102174904816342404531275,0,0,540927843550256047346363,1298518972640132777439385,0,0,0,0,0,0,540927843550133054594425,-49011069732245629500631]
private def jh18 : Fin 33 → ℤ := ![4741088827778224805831218,1650297092719934213896440,1311805681471415624059484,3854059614242671091588699,3355053469321335657789057,1031429704513572739982405,859847352855701838577569,1633982547595556194794263,1440465341097011650692025,809186986161867299659424,1714343748806580157461294,2134068766022966735860643,2074864175037259450538540,540927843550256047346363,103252028543558060670029,545281792850179203545402,40127974009786275554259,540927843550256047346363,507124627112382895711080,374147727444949779086180,232677258401721265440345,0,0,392444348475939384745170,1566846055233436347005111,0,0,0,0,0,0,392444348475850153231250,360558655105800351376330]
private def jh19 : Fin 33 → ℤ := ![6217473093463916083364357,2242603120644384977588408,1650297092719934213896440,4577308559642698151905143,3854059614242671091588699,1020433488653336594663687,1031429704513572739982405,1476658455380399661139175,1633982547595556194794263,1124012744809531823894551,1868527851259933147555118,1714343748806580157461294,1846344317055704538608009,392444348475939384745170,540927843550256047346363,602414432440186459940093,110089975392211014870949,392444348475939384745170,540927843550256047346363,602414432440482646111805,229530953129950136158290,0,0,1374389534721,1043659072337435760454400,0,0,0,0,0,0,1374389534720,1097579924343509823342178]
private def jh20 : Fin 33 → ℤ := ![7415949069129109247479661,2345224114382541339335923,2242603120644384977588408,4874863529044061258475500,4577308559642698151905143,1424735074797839436686179,1020433488653336594663687,2087318144676075697583376,1476658455380399661139175,1440465341097596672967492,1043659072338405187109731,1868527851259933147555118,2134068766023356532499785,1374389534721,392444348475939384745170,103252028543681053421968,449355811791935136508278,1374389534721,392444348475939384745170,507124627112505888463018,382332951120611417304172,0,0,1208925819614904052613120,745720796355540178732627,0,0,0,0,0,0,1208925819614629174706176,-248904628228301214920768]
private def jh21 : Fin 33 → ℤ := ![8614223696649434394482756,2441445284601766780574424,2345224114382541339335923,5053536878914145036707767,4874863529044061258475500,1283648831144650008218833,1424735074797839436686179,1197752156182844680581131,2087318144676075697583376,1633982547596112281767931,1675052340918612736984800,1043659072338405187109731,1714343748807005011506505,1208925819614904052613120,1374389534721,540927843550461753644342,95912299735243968367995,1208925819614904052613120,1374389534721,540927843550345278860283,310729054196963218794240,0,0,0,653176739208405785911014,0,0,0,0,0,0,0,1505252459778124416507473]
private def jh22 : Fin 33 → ℤ := ![9422398541853997718959731,3318748711590858816701979,2441445284601766780574424,4783704138612396447960096,5053536878914145036707767,1167301382241770279761018,1283648831144650008218833,1306353478417044521390145,1197752156182844680581131,1476658455380916542413699,653176739208405785911014,1675052340918612736984800,1868527851260170448154307,0,1208925819614904052613120,392444348475939384745171,490311853888684258260952,0,1208925819614904052613120,392444348475939384745171,233610755780535081808373,0,0,0,1297150214611520700965592,0,0,0,0,0,0,0,1642093704307225007449452]
private def jh23 : Fin 33 → ℤ := ![9779468786052620303813644,1746106622482097523963324,3318748711590858816701979,5319328788740234602292987,4783704138612396447960096,2210334437329215716752062,1167301382241770279761018,2594300429223041401931183,1306353478417044521390145,2087318144676598163212218,1297150214611520700965592,653176739208405785911014,1043659072338786049917048,0,0,1649267441665,767387651790071366626320,0,0,1649267441665,767387651790021025907839,0,0,0,1649267441665,0,0,0,0,0,0,0,1713487799203537795303365]
private def jh24 : Fin 33 → ℤ := ![9756402079836959400915663,3037663218838112830667059,1746106622482097523963324,3499076910819283621618996,5319328788740234602292987,1534775303579741706337964,2210334437329215716752062,3298534883329,2594300429223041401931183,1197752156183141710972950,1649267441665,1297150214611520700965592,1675052340918761252180708,0,0,1208925819614904052613120,-268558821557031064176624,0,0,1208925819614904052613120,135313777011438694883646,0,0,0,1208925819614904052613120,0,0,0,0,0,0,0,1713500634701279092871694]
private def jh25 : Fin 33 → ℤ := ![10242208672533109334604457,1969635850327436096451243,3037663218838112830667059,5861086494158531281462074,3499076910819283621618996,699747259612791109461457,1534775303579741706337964,2417851639229808105226240,3298534883329,1306353478417750871798001,1208925819614904052613120,1649267441665,653176739208700723722913,0,0,0,755267317496984558023183,0,0,0,755267317496751608455067,0,0,0,0,0,0,0,0,0,0,0,1644849710599202732549742]
private def jh26 : Fin 33 → ℤ := ![8071515433232229987245095,2979151230954296246648838,1969635850327436096451243,1582927626136706412395097,5861086494158531281462074,1510534634993736166478249,699747259612791109461457,0,2417851639229808105226240,2594300429223041401931185,0,1208925819614904052613120,1297150214611520700965593,0,0,0,136313589646118419007545,0,0,0,136313589646118419007545,0,0,0,0,0,0,0,0,0,0,0,1519141754124173580633854]
private def jh27 : Fin 33 → ℤ := ![9431177042784716002781266,1693865776167472343925794,2979151230954296246648838,5320643235012188964654878,1582927626136706412395097,272627179292236838015090,1510534634993736166478249,0,0,3848290697217,0,0,1924145348609,0,0,0,1924145348609,0,0,0,1924145348609,0,0,0,0,0,0,0,0,0,0,0,1345252572205123726598095]
private def jh28 : Fin 33 → ℤ := ![6072613492081912385832384,5772436045826,1693865776167472343925794,5772436045826,5320643235012188964654878,3848290697217,272627179292236838015090,0,0,2417851639229808105226240,0,0,1208925819614904052613120,0,0,0,1208925819614904052613120,0,0,0,1208925819614904052613120,0,0,0,0,0,0,0,0,0,0,0,1179279852256112536857948]
private def jh29 : Fin 33 → ℤ := ![7287136190471898146595754,3626777458844712157839360,5772436045826,3626777458844712157839360,5772436045826,2417851639229808105226240,3848290697217,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,867516213154824322305636]
private def jh30 : Fin 33 → ℤ := ![15393162788868,0,3626777458844712157839360,0,3626777458844712157839360,0,2417851639229808105226240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1041019455781463034808097]
private def jh31 : Fin 33 → ℤ := ![9671406556919232420904960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2199023255552]
private def jh32 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176]
def jh : Fin 33 → Fin 33 → ℤ := ![jh0,jh1,jh2,jh3,jh4,jh5,jh6,jh7,jh8,jh9,jh10,jh11,jh12,jh13,jh14,jh15,jh16,jh17,jh18,jh19,jh20,jh21,jh22,jh23,jh24,jh25,jh26,jh27,jh28,jh29,jh30,jh31,jh32]
private def r0 : Fin 33 → ℤ := ![0,0,0,697057481,0,31684431,-855479636,633688619,-221791017,522793111,-142579939,-633688619,-142579939,-87132185,63368862,316844310,221791017,158422155,134658832,-95053293,0,-87132185,-126737724,-47526646,-39605539,-196047417,-45546370,-35644985,79211077,95053293,170303816,151115727451828613283840,63368862]
private def r1 : Fin 33 → ℤ := ![0,0,0,1546689513590665508814848,0,1181393498422265836994560,-1333989480267072464224256,1510709292299863910776832,-760755625266106383466496,454789415638608675602432,-424912757215202151235584,-1545207710615558001000448,-217219669895230083039232,130225545374202503102464,474839487350350370832384,1137491333096180564361216,704865444936871397294080,-489039777622577146494976,-254146866387136519602176,-647388619811695301230592,-85333292443616608780288,-247916033797225592127488,-252473731084836206018560,247712208649188001447936,281930727770907897495552,-59517614925226209968128,57534825162949491949568,60241698996685834813440,192026931289918546116608,523933492079248491413504,184937179548172534415360,-240202314877693505568768,-346170061719269047009280]
private def r2 : Fin 33 → ℤ := ![0,0,0,3897872515001333695119360,0,3161333094116760773197824,-2867176450997858550677504,10798312799035001665486848,-1845040442734612590886912,2585100469672981641035776,-2550543372497290451222528,-4039430650799748271833088,-2479856960677309126279168,-3351395457023390156587008,-463485748193072406069248,567029061452027691794432,2852731413319015183941632,1011674950689765443239936,2187379861815282209128448,1399758797400398922514432,1441531868695023014903808,-463598531501645826621440,-1831316565960009682255872,50730375665260509003776,-1739093417515988520271872,-3881399645884307113771008,-2019058735916534303031296,768317971889184869187584,1779316727132858622148608,2658456984307417143574528,2767773073614698119692288,1808026998193541829623808,826855899919588261888000]
private def r3 : Fin 33 → ℤ := ![0,0,0,-1966798294970764237996032,0,-1807226497410249521102848,1798222800608292514037760,-2680848880246632044560384,1043045290450499600908288,-790020293030833758928896,728084055210051508371456,1269224745077800978874368,488074995499227680866304,646316504140444793307136,-252342843995362416394240,-939291904817663383175168,-936875721682371001450496,485670442425157276401664,-236394950924907583635456,328796737266088736194560,-217360209687095004889088,156177223457712977739776,418372260374781729177600,-102331666017523777667072,-2360531005424894214144,503637174356392441544704,229975471203066151174144,47020622929813930246144,-339186698571250418057216,-564606700464347604320256,-556201391659639461904384,-325510004543731561136128,-64062431536614758940672]
private def r4 : Fin 33 → ℤ := ![0,0,0,-7164427283752269415186432,0,-7473442646668072294809600,7428834960361553188093952,-5159683309417104041574400,4143450442149477279072256,-2126152232577172804468736,1772980621259656612806656,2001910584058296481611776,511315165973386534846464,1392831534672883774128128,-1405715553261801456009216,-4023348701153019419426816,-2432309425337761978646528,3629901975227429975752704,106468373154880022380544,2609005460679697528520704,-218107249301987839180800,172557174272261584060416,621112677609597613113344,-216939782697205041725440,-1303190621991028234649600,-544102103380294830653440,-346762293761503219679232,-886056435247484321660928,-219615276939386420199424,-56765184707824661299200,575780535869022125686784,1000677127543497594765312,808622046236309073166336]
private def r5 : Fin 33 → ℤ := ![0,0,0,630163172070144335675392,0,938749498481974116876288,-696349980511827793018880,1755209381920149650538496,-423434497776588282658816,502846316088335947268096,-454756946992272928407552,413974448306637412237312,-406282988405995742429184,-1164813074271970189639680,-333744965032482351087616,-297299142417776409313280,348015415118248332492800,5054002796129822965760,735812725968065953529856,477887823818410686414848,454040253196067613442048,137608215509269190017024,-248847793934918150520832,-218070813947495891075072,-419355295148224886603776,-666179339146749066346496,-431265444549023284330496,-160893482889749559508992,220739650921997925351424,665472722384963323822080,556896318167200189906944,393122467228709300469760,181590633309132445188096]
private def r6 : Fin 33 → ℤ := ![0,0,0,4899832153126401701052416,0,6468164328826967550853120,-6842487764045540882382848,-8457944234426846435868672,-3447614999122296629624832,-688422355643713791721472,1166344126856451294494720,3056280100112177953767424,2952812692055884524683264,2937845883525759976341504,2803801952182310289801216,5184479459551486484152320,-630632981971879002636288,-6962365388875793195597824,-3440772352455243439538176,-6013146387120144676552704,-1835136929089552914579456,436562035844076481282048,1815305832525617768169472,249314110547917642137600,4563426059260525132382208,6638252623896902480429056,3548731544517056317620224,176607695037448843165696,-2339552175290208739131392,-3902537699399388111044608,-4410867504418265948487680,-4213056188605559270801408,-2973726647123477903966208]
private def r7 : Fin 33 → ℤ := ![0,0,0,-1159538571020523546869760,0,-1467355776537192090828800,1665126287995097543868416,2950845288625598290198528,814362139128936865464320,336905896783957339406336,-434023036125628579446784,-719647652914933887139840,-978391596600287058460672,-1212869062308145984962560,-892629511107177848242176,-1875694898893492393607168,291126159375788626935808,1597813851016642653323264,1713884786124810753146880,1696362105499885122879488,822885141599985929814016,-34215503912830576361472,-441838823178438625460224,-483962373796142403026944,-1471096861851021219987456,-1287963046468298819502080,-1048733758408944168992768,-672848730687004089516032,292055820032771190947840,1064999550436853426421760,1513348954353219061940224,1539006690978387523010560,1038731766629486626340864]
private def r8 : Fin 33 → ℤ := ![0,0,0,-1172874585755883885559808,0,-1008627827707238756122624,135555466446338395209728,-12052223312818792992604160,411282732153297136779264,-2492174649829918163075072,2478287607865449121841152,373101638001434782859264,3239066067244137716908032,6189514642132020001505280,2524899362678096309256192,2967155869382703065333760,-1995203128031575384522752,-2162781714093007232303104,-4885809176801516485345280,-5682833950837087510986752,-2943889855709186365587456,178038297485320795455488,2205009702052096561381376,3789799212413709308657664,4022946777124328771158016,3080796696705224845295616,2402287436346312802435072,531542317375585337212928,-1907168319164939916804096,-3541116068372564368424960,-4078219181554937496600576,-3545941343651548046032896,-2286541989168349666344960]
private def r9 : Fin 33 → ℤ := ![0,0,0,8566206268002003870285824,0,8494015046546794244734976,-7820466354576818167611392,15549831759696956116434944,-4650866981974922894508032,4398312577497572933894144,-3941373340292623345123328,-1502018055547029676883968,-3281082733447793105436672,-7171108423200096116539392,-912428738550602972266496,2127909185149048167858176,4031293772752984716869632,-1386659622110037884796928,3209694470996518561120256,764309529716838373523456,2570743594262055381630976,281973189796815196651520,-1872660589004268987482112,-3104927116610597766037504,-1613798370475689258254336,-1241892862188257636515840,-1094668517932422140002304,213930275063909387862016,1376914397695798545481728,2223997767441674730995712,2170744163718695714029568,1507242720735582360698880,802207932118018759327744]
private def r10 : Fin 33 → ℤ := ![0,0,0,-79087067890442915807232,0,-183405426500127267225600,100594433387525398593536,-494663440241592885051392,67567833480419359064064,-73235378037588722974720,27593719214546970738688,-47243311314250678403072,161150343098570251436032,300139230711228613525504,103438128628962984722432,784129839761978168442880,-82296435236796559785984,613447863309530946338816,-1218431371331261394059264,108132813476346426556416,-439960629203530328047616,-108923489078542130479104,-219815010024696229920768,223086552118723482746880,260095913660735780028416,406884216857503733907456,241121968793121823129600,-98291379901300266237952,-11108663970407930396672,-38978384117560250466304,-97223486375126544416768,-169019431101069971685376,-168337219499599866101760]
private def r11 : Fin 33 → ℤ := ![0,0,0,2290475032158939784413184,0,2048485185845069915095040,-2676131634924705447673856,-4286713608640092805529600,-1328043976796384369049600,-705409814762541167935488,978830043270172723118080,1944146313496206753398784,1357107443233181015212032,1345866289073659578417152,1170403107228455607992320,2606246976748986199703552,-617456604983194013401088,-5062815267031139282321408,-956088282962354891653120,-423355108092387669311488,-404409224565404981002240,-593422564256131636527104,536538838673498168098816,117806320578792240709632,1614400531127353955319808,2662454508776740926521344,1837263062869998206713856,213736526973924125179904,-1150127592468829496672256,-1860780697938905492619264,-2014270344644982403497984,-1664247182200652171313152,-1039532805958109973446656]
private def r12 : Fin 33 → ℤ := ![0,0,0,4492177705575639932731392,0,6490022212345354105389056,-5309324953748904360280064,7676185982222119364198400,-3055852438510844554248192,2456628592286363801354240,-2408858560243310830551040,-2746786609001345708982272,-1396539666708440956272640,-2521765168169839419719680,372016172646008579162112,-23778673901736485191680,2768083656307738096435200,-852206327300018623479808,2918752526020173572866048,836215511849096383037440,1173335509115740817981440,-395880335515515321581568,-2060136251842395906244608,-1257042468587045241487360,-1066513138426079132778496,-1785594202015223976558592,-748681129679472608411648,969852820198772155875328,1574178740178167909056512,1857891552243182731264000,1501405546417786221232128,814045783939632267788288,318627169004450329133056]
private def r13 : Fin 33 → ℤ := ![0,0,0,645625249453497789710336,0,1207199563873161421258752,-1100056337687231296700416,-337458885199020668485632,-559247686816457901998080,260300834223023854714880,-55699054051920428662784,387148812978179685744640,184678385245755036139520,-71338369569989320507392,203555702631206932709376,1591999363795652068769792,44599965409193282764800,-2729934165284615631142912,-247899375231567870820352,-421292611824930191835136,323728427453363404144640,867987465322389858942976,642286844905059040362496,-12788748668745109471232,74342831292451936796672,326281934607166830804992,36253590881450160291840,-210367454965050166476800,-336791179432760858116096,-360082561481365337931776,-380409742847269010407424,-275128839603365051629568,-168058544243508212924416]
private def r14 : Fin 33 → ℤ := ![0,0,0,90307443780457102049280,0,1163201754330009197084672,-1420356904528974287208448,-1638142549969514059005952,-522845604260634391740416,-228755906245263387262976,468947657807974803439616,755464191471937596162048,696849808473468467937280,604879380520699546304512,387954856798190575812608,1401140535292902288392192,-370222494337510559186944,-1768890846529744040624128,-1709346508307380186382336,-674266913360572988784640,-67102923863673481986048,586446677815747980296192,1087756296082681975799808,367130963431098838679552,698761942280221468131328,705523303500072456552448,340494756522529585627136,-120039982462561943552000,-619396736601651127779328,-962885930825561516539904,-911456476477035196186624,-675312271986828062490624,-414609839137611654889472]
private def r15 : Fin 33 → ℤ := ![0,0,0,3432107598568474095386624,0,2426951091730731788926976,-2748333708379907313106944,13905628688628170518167552,-1608751205610352730439680,2813035338532468757102592,-3145849018485403979612160,-3032780205570797686751232,-2871238095450689826193408,-5088607498317884014198784,-1494531802385189510840320,1222536666837492491616256,2888433995866353210228736,-770559467317675935399936,1976394795948845125599232,4982028511121673388294144,2861595790695998710349824,-434086386192990829805568,-2210313234801790803771392,-926791599441572547002368,-2298709003703220925628416,-4406403099021850898857984,-3020630547566625174847488,-25387940551370886610944,2064867724110527174017024,3209399305098016103333888,3335432276606783498223616,2680135244988834918694912,1632530347882263288479744]
private def r16 : Fin 33 → ℤ := ![0,0,0,1103161691320437358723072,0,2002098416910066155257856,-3042870874764419541237760,-15541039493798794230759424,-1191275402318740218445824,-3271180866277725869965312,2917000238882609778655232,1345186511444895034507264,4661969902058439941554176,7785681413358052416946176,3924746499475330929000448,7992721783458787353427968,-2028117973762862651277312,-8278131103801122033238016,-7344660659093083638464512,-7225549422278620261384192,-3550822338327378648891392,-42361449720343527686144,3187568408170148818583552,4552670569095921083088896,6006391412936294969376768,5684053317876263891763200,3544628516868034492628992,703843977536244363034624,-2284652213110999011557376,-4888631084905699490136064,-6166053045326102902341632,-5761756362072905952002048,-3879125071219664068018176]
private def r17 : Fin 33 → ℤ := ![0,0,0,728660369412488677031936,0,-195911985342187686592512,-251005436588530914557952,-668788784650483513950208,-145017960368124739977216,-365350456906739831799808,316624834791979354161152,171332700236859706441728,195112294219421698752512,377634410545446800850944,258023963780817807736832,-553283598922232576868352,-121176278200751822471168,535479642894353349738496,2912441479382294855680,-947038514198102795091968,-278095495733160653619200,513674577813415546322944,91507256858318689271808,-83801824366680774541312,215620558543213752745984,341678720374636369936384,120504197471576325619712,-36969543321441806581760,-109212553630726353846272,-180631763533430381346816,-209681601954339826434048,-189589949161361836605440,-141415455613821525164032]
private def r18 : Fin 33 → ℤ := ![0,0,0,981787478956818080727040,0,-445638889428708122165248,125674992967701755854848,-2613296292036254000742400,-64905912669883655520256,-241251560611557341659136,261947377571297652375552,619885158398814756798464,571674788883036901474304,916629061354564574248960,533699775208843487739904,-490599196099412232241152,-379909972288928848281600,840285654561497810993152,-1246014137592452814471168,-1444218065179347901218816,-508550908632276658028544,59850139876169927884800,924615059587815725596672,350873886915649618313216,726413022970138503151616,866846281583485473783808,382033967685390538113024,-71384669736264993341440,-432223384162274335784960,-756255118015954585387008,-794946110669087435653120,-651921408166993898504192,-425222781463677255024640]
private def r19 : Fin 33 → ℤ := ![0,0,0,1640164361612193750319104,0,2831544628584781971456,807203766708842063200256,10079708463340838119800832,-114389875213728634372096,2097636585022720869138432,-1998194592069569451393024,-2104562014508299189223424,-3120215765536171500765184,-4458472236207504002908160,-1695278435849588130709504,-2670283642089659890139136,2012905406451380580777984,3520910368479242738466816,2818039713715559094812672,4149920959249607760543744,2297363854181827128328192,-221075542017059330195456,-2016664492062275065085952,-1826651359102193664786432,-2672401659339085979844608,-3760982721947067758936064,-2732854314127938107211776,-290720739392659977666560,1795903343083322574110720,3088507594547988944388096,3501543842062626728181760,3005188639284760810618880,1900004367239861816524800]
private def r20 : Fin 33 → ℤ := ![0,0,0,2237436830882285368639488,0,1523367772514666990796800,-3141803763876000801226752,-13748862319716219643494400,-1324389191108088781864960,-2091416226335268123181056,2882107414188293160435712,565513333388521253109760,3855084015665413917507584,6981495147389967302393856,3731950208027664886792192,3518885986046182508462080,-1952476791233261766443008,-3919419162990197971353600,-4750937057808428373639168,-7227076972942749041950720,-3410013886252931323265024,-334038429142494293786624,2040834410677416927166464,3741703651278034833506304,5430827724064808520122368,4921344076862647219257344,2948225027758779350908928,681752056161247151783936,-1833335838989796331487232,-4012207744638130969378816,-5094242315362701926203392,-4813156396330420791148544,-3269975162821279945326592]
private def r21 : Fin 33 → ℤ := ![0,0,0,-949557073379188832993280,0,-2888297782358454105538560,1994211232320953417465856,-1890934232021966274953216,1099538435420674626420736,-158223813767603144359936,1037129052050680751063040,1415942223145301406908416,-25765831802309432049664,1209984828153844453081088,-492532369575083748884480,-4803543076662482399395840,-997640172974070724296704,2426842029846996245807104,1428524884786497588297728,-1106061392038051094462464,184335896861097395748864,382069012206157591216128,735707558546035177422848,144031097024039329202176,180617478669879755145216,-29734471181961690873856,-406330093093343383781376,-615321780339520057638912,-701631670245718382084096,-535643916904456714715136,-83974538108694473736192,389257589088552675704832,433303412446021424250880]
private def r22 : Fin 33 → ℤ := ![0,0,0,-2199706066138873785745408,0,-1087231738399825604902912,1100070659990389933473792,-6900001967340057228476416,807934663903902185816064,-1794832544465364939964416,1109671444542434328969216,2020746959862288714039296,1971589051479588421500928,2652129491584156293922816,1884495066248875788468224,3250920599472825314574336,-1478321604008072517255168,-1783737019276790811590656,-5221342763186383052865536,-5140436636067472460480512,-1582012926804302697070592,1685060822432558706851840,2850158250648776640299008,1585937273219820698992640,2801834444351238924402688,3461358952546288145530880,1270525045528204259885056,-703166016301988266901504,-1727906732890350866661376,-2562562652746932388102144,-2900168849679556764762112,-2478738125217541369364480,-1545989945282525067739136]
private def r23 : Fin 33 → ℤ := ![0,0,0,9596875820391384731353088,0,20939355122266920152203264,-15398178231532953391857664,23904028450234502800736256,-8641890650037573308645376,4598611319847482866794496,-8100150223608840135376896,-6532004551878087016448000,-3301857653759022974631936,-7892027643687155531776000,352296185662875805679616,15780797783956942940536832,5888719806483565891289088,-15817319477000175974612992,3639175083467295963480064,4529652704634617368412160,4382784893103051810799616,263189076140469453324288,-2673510963968415996313600,-2253905400555991354834944,-3258239948064420924489728,-5321985761493700359225344,-2039250350690518343614464,2564076102718214845235200,4042179041708543020367872,4334267544913593971507200,3004640894741855663554560,1251484229301991121092608,264827879381145588072448]
private def r24 : Fin 33 → ℤ := ![0,0,0,-1787988430517015777640448,0,-2035023584789934131642368,2297635171256801744125952,2827738331365520846094336,1158181399916604760784896,325769556526328384061440,-368659899938153506537472,-1098431754453308091138048,-1043548196982047494897664,-1010850315221433925500928,-952355705630571104305152,-766854061699975690059776,215073413989846849945600,3590892770168442892320768,1443952763392393457172480,-1633718266703119510405120,-487435912443598777352192,315315395098243263102976,441438730165318982828032,280856407447841391247360,-648954704271651287072768,-1483572694577648968400896,-1102734691859022563246080,-146727456384902221529088,511207092939556265132032,901231061873260540985344,1017076639117937674813440,862903813044670295965696,553638097062207600721920]
private def r25 : Fin 33 → ℤ := ![1208925819614629174706176,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def r26 : Fin 33 → ℤ := ![0,1208925819614629174706176,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def r27 : Fin 33 → ℤ := ![0,0,1208925819614629174706176,-520220616495127444062208,0,-648931804894248881356800,511755314340335007563776,-881400756279639766204416,349135710987387339276288,-35215505983136830849024,279094622051907508633600,430650561241398844063744,101762106590181908807680,86451775275900581445632,-102141588860932271898624,-323231198257459857719296,-222584850628391263535104,-313935969562836619755520,30050840375552148242432,-61966644256994496610304,168513948881861350522880,136559071946870462873600,340466821312224641941504,40915869581516916916224,33567558657166339473408,122353587574871099965440,-28064656768191522930688,-167463536136270523662336,-259754669987734816292864,-241784907728430410235904,-148858538455563610619904,-12168649592424093450240,124049988519719702888448]
private def r28 : Fin 33 → ℤ := ![0,0,0,113473609906320331243520,1208925819614629174706176,907075203503265937358848,-1354597666819157589491712,507228284891950217166848,-178861879171190448193536,-20860704310660075356160,-180637109988414399184896,-609718353818038751461376,-20186556032838442942464,82162729464024176525312,214451626246781198663680,754189393559004005793792,329857547473480457388032,-853423191707582684200960,228082613061360254189568,203547429327906992553984,-27939685223869636935680,-185755040134747140390912,-644593919527864537972736,-29159778317768599797760,247008397280115093929984,7877559687217678385152,78095269749700861886464,266756392350559164694528,234866994063670520053760,161344682896466481512448,7309861551693184892928,-146635655862244696129536,-216574756629206142025728]
private def r29 : Fin 33 → ℤ := ![0,0,0,-646681601919374143258624,0,-1793020917113483815813120,1441776142452182480846848,2945765309253948396273664,1944620582263566297464832,391175332897802629939200,-147170705455319986733056,-769454252160854622470144,-944992789884038063063040,-1484460090315481773244416,-1425544703972438674767872,-1625197129394945100087296,149343904375368195244032,1685441387235128144560128,876858549618277213011968,2498695011189744772055040,1209890776846399323504640,81482121593164247597056,-561482752869145855918080,-335995745227755627741184,-1235234025539339332616192,-1991575190631760642703360,-1534875696571275727077376,-531480477330119185137664,460624954214805424570368,1186733745522315934826496,1592228116093591867097088,1586438466624561231167488,1207890326123497979379712]
private def r30 : Fin 33 → ℤ := ![0,0,0,-907919315832630662922240,0,-1951746938524024159862784,4133783970553686780805120,7546603756411117037944832,1379561172436850260836352,1082936229996187944484864,-1313181207158770565644288,-3165878218140674504523776,-2088484654313656811520000,-3103435482366397720297472,-2271758103973314024177664,-3065376509562093591068672,1161810511726692926488576,5765761044716098496233472,2814585311269966823030784,2207762863955333095620608,1174717461146280575107072,152351113723218021580800,-937550871645491845660672,-432824953789467018133504,-3255423664992757573746688,-4712894484974617610944512,-2577847669189419479334912,92668434554890884218880,1846621350453412001480704,2964996444294157514571776,3320572856369484121767936,2860420847497184066666496,1671019274472428429901824]
private def r31 : Fin 33 → ℤ := ![0,0,0,-9167126818486509050527744,0,-21309484445308224800817152,15245612800703285501624320,-22503879010501379676438528,8600539956357798360514560,-4304622500252395721719808,7793696933253838406680576,6412769829952222272684032,3110707578381746942509056,7392803704106027768086528,-569736490930395997536256,-14518982327702285791002624,-5777524107673971229458432,16384942795565154774810624,-5104812037245800577761280,-5875098779288210321178624,-3242898478680903484702720,326552374266315531091968,2859669077856247282139136,2273797304597042453020672,3540231430748691499057152,5164367709860722894700544,1626102883440325973508096,-2800849132555900586819584,-4083115041133122920906752,-4295695454512734959304704,-2963476750375918868889600,-1217683731681881066831872,1318385841344729220907008]
private def r32 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176]
def r : Fin 33 → Fin 33 → ℤ := ![r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32]
def ji (i j : Fin 33) : I := ⟨jl i j,jh i j⟩

abbrev Cell (i : Fin 33) : Prop :=
  (chartList (inputJet box)).map (fun a=>a.slope i) = List.ofFn (fun k : Fin 33=>ji k i) ∧
  rowBound (errI (fun k j=>I.point (r k j)) ji i) ≤ lb ∧
  (dotI (fun j=>I.point (r i j)) (fun j=>fc j + -(I.point (target j)))).bound ≤ eb ∧
  rowBound (fun j=>I.point (r i j)) ≤ rb

end MultiplicationBudget.Taylor32


-- Source MatrixCertificates.Taylor32Checks0

namespace MultiplicationBudget.Taylor32
open MatrixCertificates.Dyadic Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem centerList : chartList (cp box) = List.ofFn fc := by decide +kernel

theorem cell0 : Cell 0 := by decide +kernel
theorem cell4 : Cell 4 := by decide +kernel
theorem cell8 : Cell 8 := by decide +kernel
theorem cell12 : Cell 12 := by decide +kernel
theorem cell16 : Cell 16 := by decide +kernel
theorem cell20 : Cell 20 := by decide +kernel
theorem cell24 : Cell 24 := by decide +kernel
theorem cell28 : Cell 28 := by decide +kernel
theorem cell32 : Cell 32 := by decide +kernel

end MultiplicationBudget.Taylor32


-- Source MatrixCertificates.Taylor32Checks1

namespace MultiplicationBudget.Taylor32
open MatrixCertificates.Dyadic Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem cell1 : Cell 1 := by decide +kernel
theorem cell5 : Cell 5 := by decide +kernel
theorem cell9 : Cell 9 := by decide +kernel
theorem cell13 : Cell 13 := by decide +kernel
theorem cell17 : Cell 17 := by decide +kernel
theorem cell21 : Cell 21 := by decide +kernel
theorem cell25 : Cell 25 := by decide +kernel
theorem cell29 : Cell 29 := by decide +kernel

end MultiplicationBudget.Taylor32


-- Source MatrixCertificates.Taylor32Checks2

namespace MultiplicationBudget.Taylor32
open MatrixCertificates.Dyadic Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem cell2 : Cell 2 := by decide +kernel
theorem cell6 : Cell 6 := by decide +kernel
theorem cell10 : Cell 10 := by decide +kernel
theorem cell14 : Cell 14 := by decide +kernel
theorem cell18 : Cell 18 := by decide +kernel
theorem cell22 : Cell 22 := by decide +kernel
theorem cell26 : Cell 26 := by decide +kernel
theorem cell30 : Cell 30 := by decide +kernel

end MultiplicationBudget.Taylor32


-- Source MatrixCertificates.Taylor32Checks3

namespace MultiplicationBudget.Taylor32
open MatrixCertificates.Dyadic Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem cell3 : Cell 3 := by decide +kernel
theorem cell7 : Cell 7 := by decide +kernel
theorem cell11 : Cell 11 := by decide +kernel
theorem cell15 : Cell 15 := by decide +kernel
theorem cell19 : Cell 19 := by decide +kernel
theorem cell23 : Cell 23 := by decide +kernel
theorem cell27 : Cell 27 := by decide +kernel
theorem cell31 : Cell 31 := by decide +kernel

end MultiplicationBudget.Taylor32


-- Source MatrixCertificates.Taylor32Cube

namespace MultiplicationBudget.Taylor32
open Polynomial MatrixCertificates.Dyadic Cubic32
set_option maxRecDepth 24000

private theorem checked (i : Fin 33) : Cell i := by
  fin_cases i
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
  · exact cell6
  · exact cell7
  · exact cell8
  · exact cell9
  · exact cell10
  · exact cell11
  · exact cell12
  · exact cell13
  · exact cell14
  · exact cell15
  · exact cell16
  · exact cell17
  · exact cell18
  · exact cell19
  · exact cell20
  · exact cell21
  · exact cell22
  · exact cell23
  · exact cell24
  · exact cell25
  · exact cell26
  · exact cell27
  · exact cell28
  · exact cell29
  · exact cell30
  · exact cell31
  · exact cell32

private theorem center_eq (i : Fin 33) : chart (cp box) i = fc i := by
  simp only [chart,centerList,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]

private theorem jac_eq (i : Fin 33) : (chart (inputJet box) i).slope = ji i := by
  funext j
  have h := congrArg (fun l : List I=>l[i.val]?.getD 0) (checked j).1
  simp only [List.getElem?_map,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some] at h
  unfold chart
  cases hx : (chartList (inputJet box))[i.val]? <;> simpa [hx] using h


theorem covers (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33, |scaled (target i) - p.coeff i.val| ≤ scaled eta) :
    Computes (inputs ℝ) 6 p :=
  covers_raw_of_bounds box target eta eb rb lb r fc ji
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      center_eq jac_eq (fun i=>(checked i).2.1)
      (fun i=>(checked i).2.2.1) (fun i=>(checked i).2.2.2) p hd near

end MultiplicationBudget.Taylor32


-- Source MatrixCertificates.Taylor32Target

namespace MultiplicationBudget.Taylor32
open Polynomial MatrixCertificates.Dyadic Cubic32
noncomputable section

def expPoly : ℝ[X] := ∑ k ∈ Finset.range 33, C (1 / (k.factorial : ℝ)) * X^k

def normalized : ℝ[X] := ((Nat.factorial 32 : ℝ) / 24^32) • expPoly.comp (C 24 * X - 1)

def coeffQ (j : ℕ) : ℚ := ((Nat.factorial 32 : ℚ) / 24^32) *
  ((∑ k ∈ Finset.range 33, (1 / (k.factorial : ℚ)) *
    ((-1 : ℚ)^(k-j) * (k.choose j : ℚ))) * 24^j)

theorem normalized_coeff (j : ℕ) : normalized.coeff j = (coeffQ j : ℝ) := by
  have comp' : (X + C (-1 : ℝ)).comp (C 24 * X) = C 24 * X - 1 := by
    simp [sub_eq_add_neg]
  rw [normalized, coeff_smul, ← comp', ← comp_assoc, comp_C_mul_X_coeff]
  simp only [smul_eq_mul,
    expPoly,sum_comp,mul_comp,pow_comp,C_comp,X_comp,finset_sum_coeff,coeff_C_mul,coeff_X_add_C_pow]
  simp [coeffQ]

theorem normalized_degree : normalized.natDegree ≤ 32 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [normalized_coeff]
  have hzero (k : ℕ) (hk : k ∈ Finset.range 33) : k.choose j = 0 :=
    Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hk; omega)
  simp [coeffQ]
  right
  apply Finset.sum_eq_zero
  intro k hk
  simp [hzero k hk]

private theorem near_rat : ∀ i : Fin 33,
    |(target i : ℚ) / scale - coeffQ i.val| ≤ (eta : ℚ)/scale := by decide +kernel

theorem normalized_near (i : Fin 33) : |scaled (target i) - normalized.coeff i.val| ≤ scaled eta := by
  rw [normalized_coeff]
  unfold scaled
  exact_mod_cast near_rat i

end
end MultiplicationBudget.Taylor32


-- Source MatrixCertificates.Degree32CubicData

/-! Rational certificate tables in units of 2^-80. The active raw source
coordinates are all except 1 and 13. The target perturbation and both
radii are exact dyadics. All numerical bounds are checked in the kernel. -/
namespace MultiplicationBudget.Cubic32.Cert
open MatrixCertificates.Dyadic
def box : Box := ⟨![0,0,637156133892439631366705,343647022482146498804021,-169678964286638350015384,-865278797132511247814894,-701215754408701922026981,782447661975547123516311,101913027145721744102745,-198028296675706187827651,145515756040268702914082,705826744946090656317782,1298353964115803379032000,881404138719214453741071,-118175621856537513842180,1146028745737307742057267,-386081424129057872316062,38208297454379006047898,-80948119133661942804039,177962539093257377550009,-106785911286292254188613,371277226679929195472456,65568527141615369027420,184769265247325483884404,-916252472292261308322341,1165535798475919820683715,-490867140954420620490135,0,0,22378719004144237571152,-179065951604200440138727,179846850335597222469243,-145905416174597903810784,207084369780770434475477,1208925819614629174706176], ![some 0,none,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,none,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32],6917529027641081856⟩
def κ : ℤ := -13554554775631866888192
def eta : ℤ := 18014398509481984
def eb : ℤ := 4096
def lb : ℤ := 2^79
def rb : ℤ := 190*scale

def fcl : Fin 33 → ℤ := ![0,0,-1,-13554554775631866888194,-4,-6,-8,-7,-13,-13,-15,-19,-21,-22,-24,-27,-29,-31,-29,-28,-28,-25,-23,-19,-15,-10,-8,-7,-2,1,3,0,1208925819614629174706176]
def fch : Fin 33 → ℤ := ![0,0,3,-13554554775631866888188,6,6,8,8,8,16,16,19,19,21,25,28,29,31,32,29,26,25,21,18,15,16,10,7,5,1,3,0,1208925819614629174706176]
def fc (i : Fin 33) : I := ⟨fcl i,fch i⟩
private def jl0 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176,0,0,0,0,0,0,0]
private def jl1 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176,0,0,0,0,0,0]
private def jl2 : Fin 33 → ℤ := ![0,-25244431629152753123468,0,94782384824141519458445,0,-12301314718530582294188,0,84624974401128312071962,0,0,-20244893294362255955898,0,120900198538965455129592,0,0,0,65561234466048349277381,0,0,0,-80955499891125077486267,0,0,0,0,0,0,1208925819614629174706176,0,-89432761288262488505951,-59117420414889860174557,-69001102682805122006512,-4391222721321583066719]
private def jl3 : Fin 33 → ℤ := ![-179072869133228081220583,-130179473827496006024828,-25244431629152753123468,56539362714029735986739,94782384824141519458445,53178134623854695946030,-12301314718530582294188,-221674815052353607089403,84624974401128312071962,0,193603805917959089474495,-20244893294362255955898,159809452383341178681080,120900198538965455129592,0,-8944612451381142993023,53537249186459634840064,65561234466048349277381,0,-4851105462319921149989,91371174002788717527985,-80955499891125077486267,0,5987138546832804400658,3957450203785425777395,0,0,0,-6917529027641081856,-504283470717592385849462,232681275038195254344432,514744575680604657575441,1367575162168208652928]
private def jl4 : Fin 33 → ℤ := ![69602755471792806500358,-18840889391598126322411,-130179473827496006024828,45885840429028384928885,56539362714029735986739,23551567734443083756583,53178134623854695946030,39687701227425857919264,-221674815052353607089403,-484283460236935865,-44406508947652421225151,193603805917959089474495,-113995051504504710682242,159809452383341178681080,-691856265893353139,-62260496260889966214189,-65937102084636052442373,53537249186459634840064,-375227851274569852,-31317226296900585462802,77805160398822975353105,91371174002788717527985,-463231086107969728,27000191401449404618507,-20052741644359285207664,0,0,0,1208925819614629174706176,-245974088446990284172953,106424997457643840458852,1259896939737898699199106,12674232471045231393192]
private def jl5 : Fin 33 → ℤ := ![-31024133121962327806242,114894200379687873299422,-18840889391598126322411,227493983118595783091280,45885840429028384928885,-139140852659296686773045,23551567734443083756583,90761678931523390935320,39687701227425857919264,84623706018900012060106,10569966268583287861860,-44406508947652421225151,279400418058088363280190,-113995051504504710682242,120898743162614442499295,-82846345251217554226305,63261036193493815611414,-65937102084636052442373,65560927908309642167271,-30820184064579396657591,-75911593069519757387770,77805160398822975353105,-80956022880999612949446,-27417263663369636880629,6650132227747354205994,0,0,0,0,467456416939553520742390,-166233011969645565829834,-465426036556270467112821,-9902296162457489140131]
private def jl6 : Fin 33 → ℤ := ![6245195871080339523622,-31008844401385918598181,114894200379687873299422,53243582686450782595173,227493983118595783091280,-66455570500034555738859,-139140852659296686773045,-134325055190335630075347,90761678931523390935320,-221676772656330226738644,86860378362972053329354,10569966268583287861860,32875986224120985708388,279400418058088363280190,159808189529963805834575,41085342111901761354497,52720391639242257301443,63261036193493815611414,53536871895652871926829,37223668120765476125468,-22673722581808946522074,-75911593069519757387770,91370728564238971574028,-76764533845515932206368,37852810275511837243743,0,0,0,0,-521645609748002449774521,-623661577185702407989561,57807840633637376628388,-7602301252636599490878]
private def jl7 : Fin 33 → ℤ := ![184593794094898373781916,48240385820626983160452,-31008844401385918598181,70149357416630001204423,53243582686450782595173,140412830754083149839702,-66455570500034555738859,362807029042535038410038,-134325055190335630075347,39684532340073783927160,-173170072385853884280714,86860378362972053329354,-194261447184318834422648,32875986224120985708388,-113996650519244325279986,-86207579446073487656057,-191927743083022096716324,52720391639242257301443,-65937464842013273373192,-24558476409975453398751,-783873364450790903900979,-22673722581808946522074,77804726034174145409485,87723651786301941929302,22524437229229014729013,0,0,0,0,-13835058055282163712,100814329377712535738536,178741927773784652185773,-18503088642303870546401]
private def jl8 : Fin 33 → ℤ := ![5002908952602126782000,172014417838497875124173,48240385820626983160452,-300925642779591116980442,70149357416630001204423,-193164147121613672050864,140412830754083149839702,-110996687030775268779287,362807029042535038410038,90758005552990376873324,72828920360794729205978,-173170072385853884280714,-337554033367985607554511,-194261447184318834422648,279398799496950769328673,-169311275171091721976705,137760468523787344087152,-191927743083022096716324,63260733380705778188585,-69411714997109276574353,100809503527976594058633,-783873364450790903900979,-75911722809601058937375,73476105965502253163737,-37340139289340494359544,0,0,0,0,1208925819614629174706176,-438101294257078600582915,-1053217693763636436021400,-52383899918099479368900]
private def jl9 : Fin 33 → ℤ := ![849407618916015724102937,495038091355315323790682,172014417838497875124173,-75053731753991901403168,-300925642779591116980442,-378762647681823239106164,-193164147121613672050864,468881836095219877454503,-110996687030775268779287,-134329558672884350334074,-832246688320615535395868,72828920360794729205978,-557777403733998179365455,-337554033367985607554511,32874325070709842123514,377319517219123636283490,290158453419643830769683,137760468523787344087152,52719293432455203926549,177403691539985327493092,-66831367516141261530333,100809503527976594058633,-22678207941178896573786,180151987427944936827563,-150607400046348507303593,0,0,0,0,0,-233778194360332474434199,-268193605962412570285750,17614774227584652674024]
private def jl10 : Fin 33 → ℤ := ![-262913265267579221547233,-67463664487351075096384,495038091355315323790682,-213872950907226420132964,-75053731753991901403168,512038988142018514362129,-378762647681823239106164,78190385037556180896166,468881836095219877454503,362801273723416758003499,-75646526509636149689176,-832246688320615535395868,232887635599355155005856,-557777403733998179365455,-194265013122752884934757,273390090805682566947231,-173305788611568295642398,290158453419643830769683,-191928533092976801548153,6484099573121804676664,-233779532049890658099329,-66831367516141261530333,-783873941801055041248280,237630872975379968814250,-15123797969430114684238,0,0,0,0,0,260795134619352195460062,234532969353162670052801,-8842314462176075028029]
private def jl11 : Fin 33 → ℤ := ![-305635460325207792634556,-339017007775121872025493,-67463664487351075096384,-873761167243719200547540,-213872950907226420132964,227509600170239417364314,512038988142018514362129,-313485466085587032351113,78190385037556180896166,-111004450350280090737552,246860581021921500727279,-75646526509636149689176,-542114664873648557299790,232887635599355155005856,-337560720863448725093966,80601891120938493653679,128621731653170470455408,-173305788611568295642398,137758806329755232131237,-299465545273615192517368,260793642337621814340169,-233779532049890658099329,100809121120200546087875,-190980501130266563379138,57135568255894842430190,0,0,0,0,0,-20752587082923245568,172741178198963742252717,-29772921674142623788534]
private def jl12 : Fin 33 → ℤ := ![303524355282510820331100,253285357843534215055965,-339017007775121872025493,123868853840061948490968,-873761167243719200547540,-239513105408894611908359,227509600170239417364314,160248746685465924563327,-313485466085587032351113,468871959294282895072635,-228231158972776027682254,246860581021921500727279,-216268483043365555845256,-542114664873648557299790,-557780966139700752224400,288891172361745700285464,172731763402550868243337,128621731653170470455408,290157461767315555681637,202724037865028204993989,-20752705830179045376,260793642337621814340169,-66832705213353766245251,393002386102426020766039,357006433033803355078592,0,0,0,0,0,1208925819614629174706176,175767445476786110191906,115581825436584434980331]
private def jl13 : Fin 33 → ℤ := ![-878305777389765227751218,-502181529222887646614087,253285357843534215055965,-308429446867303447850328,123868853840061948490968,384368153562123138694810,-239513105408894611908359,-551646264393751933737474,160248746685465924563327,78177343537495744561521,845049393830841927516742,-228231158972776027682254,624370913276244977905853,-216268483043365555845256,232883113635083996121840,157301112611173777093224,-315108416061164676683839,172731763402550868243337,-173306526662377127236990,73917120057391294740163,1208918902085601533624320,-20752705830179045376,-233781024577657173290246,-153324763820729291903317,-120016626998358897000845,0,0,0,0,0,0,124464387856617865717350,-21578966078374326519786]
private def jl14 : Fin 33 → ℤ := ![45057238597137967548051,-447742091243518174242438,-502181529222887646614087,453907816230259813382905,-308429446867303447850328,303763507907871586499081,384368153562123138694810,231446226427500218114401,-551646264393751933737474,-313496756737969420253916,-168420952069320093605940,845049393830841927516742,382046462842270737448952,624370913276244977905853,-542119572935264122492655,290473505270850250535735,124463675665677829222909,-315108416061164676683839,128620741229944454584345,-459455608211937975889750,0,1208918902085601533624320,260793642218875238017609,-987997192211882309117310,402123217422236731475332,0,0,0,0,0,0,787932199439735688274945,-135263564922636655168227]
private def jl15 : Fin 33 → ℤ := ![-963552109665833001365141,-798469507743100227445943,-447742091243518174242438,660249165958823774449186,453907816230259813382905,241986557713848161366528,303763507907871586499081,-930887035619476996047614,231446226427500218114401,160233025262414575620332,1433613747816163359125834,-168420952069320093605940,500501713684962939559402,382046462842270737448952,-216273326991470607283047,-892683864677858472608606,787927690855525637297114,124463675665677829222909,172729960358365503560417,348959982120897805993028,0,0,-27670274440238727168,-201803024813360041080549,499636932753559954380328,0,0,0,0,0,0,-201813599379401425164369,34223288537348952534495]
private def jl16 : Fin 33 → ℤ := ![82869373392284097600304,-210310173412482249315624,-798469507743100227445943,411755294216889468931529,660249165958823774449186,-441490115769412336046333,241986557713848161366528,-463178786754360839711124,-930887035619476996047614,-551660663889728982346644,493252496826827028103295,1433613747816163359125834,-201814754166080002977091,500501713684962939559402,624365022419929517015542,-731226546321542090648730,-201814754166080002977090,787927690855525637297114,-315109129954435790125262,254982347136085651725869,0,0,1208918902085601533624320,-425367949231932741465878,-288021067038426655665123,0,0,0,0,0,0,122969694222733515633698,-21439660629948477170107]
private def jl17 : Fin 33 → ℤ := ![808386625230174528488051,842242988182774001437090,-210310173412482249315624,1578383848953187887926316,411755294216889468931529,-570559648359973394264399,-441490115769412336046333,886311160177947072394216,-463178786754360839711124,231430410166571198576049,-687554332757341299615092,493252496826827028103295,456036013974348873722968,-201814754166080002977091,382033593111870931809791,295753254303999248602868,122968990584499056327845,-201814754166080002977090,124459165683248056336515,-709099935153811293215448,0,0,0,233664945851207780111500,-47861031425382348012005,0,0,0,0,0,0,233666282900403453501623,-40441510030519633127496]
private def jl18 : Fin 33 → ℤ := ![147027191800861554034624,104826959082676781508999,842242988182774001437090,235119148234940199601033,1578383848953187887926316,-332401378723083281082731,-570559648359973394264399,-90663788155099726577681,886311160177947072394216,-930907289193250796237624,-40477436606315917862993,-687554332757341299615092,233664945851207780111500,456036013974348873722968,500497096455942877401464,-715456550566859357988273,233664945851207780111500,122968990584499056327845,787926536075454801862119,227178540881239086981459,0,0,0,-260851967964537440234864,-1471309385007410975309147,0,0,0,0,0,0,-260850475366144765914075,44256332657149720768661]
private def jl19 : Fin 33 → ℤ := ![1299888957225999321931416,587574741887421260589862,104826959082676781508999,804826621906405386469820,235119148234940199601033,-282775656295490138955493,-332401378723083281082731,1392026632259832135580441,-90663788155099726577681,-463202838749633608360375,-1479556819578035958221324,-40477436606315917862993,-260851967964537440234864,233664945851207780111500,-201819416668166602825266,-354312096172950997873800,-260851967964537440234864,233664945851207780111500,-201815458748852187426209,395918998445234598762405,0,0,0,-34587843050298408960,100735661257488984815779,0,0,0,0,0,0,-34587645138205409280,-440104142021926355277]
private def jl20 : Fin 33 → ℤ := ![-127240868352845533184821,22992524391718490809818,587574741887421260589862,-145470392740961994272096,804826621906405386469820,-127529759434441531797173,-282775656295490138955493,201409391379195112999460,1392026632259832135580441,886297706878080099192343,100735879687958750599995,-1479556819578035958221324,-34587843050298408960,-260851967964537440234864,456032001194864074798309,159179909067794286526899,-34587843050298408960,-260851967964537440234864,122967652715529165127520,-836545483424406275578479,0,0,0,1208918902085601533624320,-448682926116152338710716,0,0,0,0,0,0,1208925819614629174706176,-207518690999472480919546]
private def jl21 : Fin 33 → ℤ := ![305674777934778526297708,333862088019882717100146,22992524391718490809818,360410896979106553210085,-145470392740961994272096,-1013096052908635007781837,-127529759434441531797173,241331273331925824687687,201409391379195112999460,-90687744719188335583233,-410481327600751657235246,100735879687958750599995,1208918902085601533624320,-34587843050298408960,233660468477478357579183,706549063158484177295347,1208918902085601533624320,-34587843050298408960,233663453261355822301528,320189597110070620166817,0,0,0,0,-467568019266380407344162,0,0,0,0,0,0,0,-428938556413231267919]
private def jl22 : Fin 33 → ℤ := ![-151517755256822735948228,-302434548956009740582671,333862088019882717100146,160713875696430213920950,360410896979106553210085,1286815863552990791865440,-1013096052908635007781837,-935150962622939819015577,241331273331925824687687,1392013934935297088222612,-467568019266380407344162,-410481327600751657235246,0,1208918902085601533624320,-260851968162450665696624,357594914521482126512391,0,1208918902085601533624320,-260851968162450665696624,788753278508984817501933,0,0,0,0,521587284319003899712658,0,0,0,0,0,0,0,-403390187263982036523]
private def jl23 : Fin 33 → ℤ := ![-1081204962029790440318939,-151423100240582381362389,-302434548956009740582671,-846733201505008418539898,160713875696430213920950,687490076149737455591424,1286815863552990791865440,1043174568638007799425316,-935150962622939819015577,201400160404697912795027,521587284319003899712658,-467568019266380407344162,0,0,-41505411660358090752,-907884985370405202786421,0,0,-41505411660358090752,-907871211472463501064479,0,0,0,0,-41505411660358090752,0,0,0,0,0,0,0,-381390687316386587368]
private def jl24 : Fin 33 → ℤ := ![692212219234148444220340,1086193012501290505015306,-151423100240582381362389,728133203301460081925276,-846733201505008418539898,-1815754532012661530198026,687490076149737455591424,-83010823320716181504,1043174568638007799425316,241317897582417378345747,-41505411660358090752,521587284319003899712658,0,0,1208918902085601533624320,322555211507880193648434,0,0,1208918902085601533624320,-10500612170391977770461,0,0,0,0,1208918902085601533624320,0,0,0,0,0,0,0,-324038019152707637105]
private def jl25 : Fin 33 → ℤ := ![195669832670491001840183,-879800706658777803518763,1086193012501290505015306,685087811774310954485855,728133203301460081925276,603070731312747147441011,-1815754532012661530198026,2417837804171203067248640,-83010823320716181504,-935165887188117359262416,1208918902085601533624320,-41505411660358090752,0,0,0,701094808921018831384611,0,0,0,701100778488773760829301,0,0,0,0,0,0,0,0,0,0,0,0,-295859557920765725209]
private def jl26 : Fin 33 → ℤ := ![-1120495244817449994294,-1911805981913576741661158,-879800706658777803518763,508680478084330843401456,685087811774310954485855,1402195587409792592213913,603070731312747147441011,0,2417837804171203067248640,1043174568163021494135076,0,1208918902085601533624320,0,0,0,-782500562988488037419091,0,0,0,-782500562988488037419091,0,0,0,0,0,0,0,0,0,0,0,0,-233415844140318647144]
private def jl27 : Fin 33 → ℤ := ![1580967457890784977592941,-1031092237973063903225035,-1911805981913576741661158,2595676268130529557491745,508680478084330843401456,-1565001125976976074838182,1402195587409792592213913,0,0,-96845960540835545088,0,0,0,0,0,-48422980270417772544,0,0,0,-48422980270417772544,0,0,0,0,0,0,0,0,0,0,0,0,-187998938434775918401]
private def jl28 : Fin 33 → ℤ := ![-798455908413471748379,-145268940811253317632,-1031092237973063903225035,-145268940811253317632,2595676268130529557491745,-96845960540835545088,-1565001125976976074838182,0,0,2417837804171203067248640,0,0,0,0,0,1208918902085601533624320,0,0,0,1208918902085601533624320,0,0,0,0,0,0,0,0,0,0,0,0,-152833721618335207409]
private def jl29 : Fin 33 → ℤ := ![-387390492047717695467,3626756706256804600872960,-145268940811253317632,3626756706256804600872960,-145268940811253317632,2417837804171203067248640,-96845960540835545088,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-123851851238302264968]
private def jl30 : Fin 33 → ℤ := ![-387383842163342180352,0,3626756706256804600872960,0,3626756706256804600872960,0,2417837804171203067248640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-55341340528849453053]
private def jl31 : Fin 33 → ℤ := ![9671351216684812268994560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-55340232221128654848]
private def jl32 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176]
def jl : Fin 33 → Fin 33 → ℤ := ![jl0,jl1,jl2,jl3,jl4,jl5,jl6,jl7,jl8,jl9,jl10,jl11,jl12,jl13,jl14,jl15,jl16,jl17,jl18,jl19,jl20,jl21,jl22,jl23,jl24,jl25,jl26,jl27,jl28,jl29,jl30,jl31,jl32]
private def jh0 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176,0,0,0,0,0,0,0]
private def jh1 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176,0,0,0,0,0,0]
private def jh2 : Fin 33 → ℤ := ![0,-25240431623644838745425,0,94791734681291345930009,0,-12298478661516265891966,0,84634668933567543561058,0,0,-20241170989160107808906,0,120910645977564776812608,0,0,0,65575819896347225977331,0,0,0,-80940738455363645321683,0,0,0,0,0,0,1208925819614629174706176,0,-89423527793333986484374,-59108229335389038980867,-68991672724078590464646,-4389545971371838529610]
private def jh3 : Fin 33 → ℤ := ![-179059034075172799056871,-130160296987041145180373,-25240431623644838745425,56565928848357186770455,94791734681291345930009,53189412262250239888086,-12298478661516265891966,-221643147009773632307465,84634668933567543561058,0,193622751270843113576582,-20241170989160107808906,159836783782175669590193,120910645977564776812608,0,-8942916173066030956858,53575461022743490874670,65575819896347225977331,0,-4849525733769857258077,91399105113482972944002,-80940738455363645321683,0,5988848760830401093028,3958787416325356242513,0,0,0,6917529027641081856,-504260402164608601337193,232708065921710640758824,514787283796013454296462,1373209640032975370994]
private def jh4 : Fin 33 → ℤ := ![69636715637607621524730,-18800902971716250057201,-130160296987041145180373,45940952133226950348912,56565928848357186770455,23580188874575942639236,53189412262250239888086,39750545225553688725479,-221643147009773632307465,484283460236935865,-44378925730939210683333,193622751270843113576582,-113951162999841456957458,159836783782175669590193,691856265893353139,-62249866858889606179965,-65841601607339807144572,53575461022743490874670,375227851274569852,-31306655491009722368436,77846919671932730205160,91399105113482972944002,463231086107969728,27010502798331356292524,-20046045953136172855231,0,0,0,1208925819614629174706176,-245951019735676825260938,106464501479187408011667,1259975476571403952838300,12688471073188399457215]
private def jh5 : Fin 33 → ℤ := ![-30950778720497986089123,114990617043229925370258,-18800902971716250057201,227604821544932643503151,45940952133226950348912,-139079724074554387363530,23580188874575942639236,90915547874549321854607,39750545225553688725479,84635937367033800772405,10619524214123291610886,-44378925730939210683333,279474965635472031432112,-113951162999841456957458,120912101433081381946345,-82821580268235047511319,63396446596135792334602,-65841601607339807144572,65576126457594228064872,-30791548205496985968490,-75847486090851826278614,77846919671932730205160,-80940215471474219744450,-27396014651039269988399,6663861823792970862015,0,0,0,0,467497922272049041960252,-166171552845277645258923,-465298278851151778379613,-9875396423477906509228]
private def jh6 : Fin 33 → ℤ := ![6368825701769299516472,-30857950477025333631364,114990617043229925370258,53426128286816456579464,227604821544932643503151,-66341662085902216815767,-139079724074554387363530,-134091799569220524345031,90915547874549321854607,-221641189602103071487038,86935105956605234958193,10619524214123291610886,32991666462087542042678,279474965635472031432112,159838046580614842387842,41126265794066572059490,52920975967229625537193,63396446596135792334602,53575838317868029121125,37291592270457476208812,-22593907741725498400704,-75847486090851826278614,91399550557130387720214,-76724522946564083303278,37877874454886694375285,0,0,0,0,-521617939552727048247225,-623578278696692281991608,57976275218616640545589,-7558654643459902934188]
private def jh7 : Fin 33 → ℤ := ![184835609954259399864262,48475199874887787496417,-30857950477025333631364,70447253969792920480766,53426128286816456579464,140603416352536590914116,-66341662085902216815767,363174927335584938339157,-134091799569220524345031,39753714078949535838201,-173053566442384931866504,86935105956605234958193,-194094958158533914668229,32991666462087542042678,-113949563917067636904032,-86142338189069373530713,-191683507850433965256034,52920975967229625537193,-65841238854113991184133,-24441228290479311582949,-783766628366238583239541,-22593907741725498400704,77847354041552497507240,87789696290797247443756,22569809011353546564735,0,0,0,0,13835058055282163712,100894445404557597372960,178983766029582116902218,-18429689436210917830341]
private def jh8 : Fin 33 → ℤ := ![5346668075077656094203,172365261090458088320464,48475199874887787496417,-300491910974305902864180,70447253969792920480766,-192880090035592804939685,140603416352536590914116,-110462154943699243202634,363174927335584938339157,90919221844035778687614,72983869660198600512196,-173053566442384931866504,-337326611538258379734508,-194094958158533914668229,279476584580142406148007,-169208185352344608202676,138064246377428956593802,-191683507850433965256034,63396749412389266930390,-69220667507121968716712,100899271761347180390246,-783766628366238583239541,-75847356352255273633356,73572117275892576803570,-37268851509311448518076,0,0,0,0,1208925819614629174706176,-438019112226426552598235,-1052938900824264795137127,-52272319910589108935809]
private def jh9 : Fin 33 → ℤ := ![849915007910654906323503,495558548789291322852859,172365261090458088320464,-74450857434143182216287,-300491910974305902864180,-378331293099123004823816,-192880090035592804939685,469574566504780001960207,-110462154943699243202634,-134087297260411798277312,-832032950983896598666913,72983869660198600512196,-557486689717240165338022,-337326611538258379734508,32993327260715323749427,377471569125535961964425,290492785976391014749113,138064246377428956593802,52922074186584730110043,177687153587045114379846,-66734586156919689323593,100899271761347180390246,-22589422433686119004793,180296131729761888033782,-150498833806835050311081,0,0,0,0,0,-233698975245468806917121,-267864460422990634713301,17790034142817968069465]
private def jh10 : Fin 33 → ℤ := ![-262227164282523203846510,-66820035353137322978933,495558548789291322852859,-213073635129895133771591,-74450857434143182216287,512631608746386788281623,-378331293099123004823816,79047302261425714713547,469574566504780001960207,363180681849922681459455,-75417264626375271142309,-832032950983896598666913,233204591438741312094371,-557486689717240165338022,-194091392964664389607070,273602571734581600920279,-172939821117786617225809,290492785976391014749113,-191682717849520155133877,6870285580642453366716,-233697638009206034535489,-66734586156919689323593,-783766051022581657507209,237804172191952913758934,-14982472134429844821029,0,0,0,0,0,260836640031012553550814,234873653673391446070890,-8609438597071711484322]
private def jh11 : Fin 33 → ℤ := ![-304689644201369537723634,-338174440363638101552286,-66820035353137322978933,-872760639883647327233309,-213073635129895133771591,228283205798356710153549,512631608746386788281623,-312490856785398327947485,79047302261425714713547,-110454389732328343554786,247133149436899555924140,-75417264626375271142309,-541766940016589125145866,233204591438741312094371,-337319924508064301943480,80891484606743784940791,128983727486899688404917,-172939821117786617225809,138065908590483478484527,-298942272009090732858649,260838132550238805224819,-233697638009206034535489,100899654173499563095524,-190767225990597543017550,57316173888603394769655,0,0,0,0,0,20752587082923245568,173081568124350647519378,-29465192630266769309100]
private def jh12 : Fin 33 → ℤ := ![304742104323997662457583,254291035927827714871687,-338174440363638101552286,125071114379682671298552,-872760639883647327233309,-238523997995324171559613,228283205798356710153549,161331741084015089540093,-312490856785398327947485,469584443824889105812881,-227946308403011709215762,247133149436899555924140,-215922561781844253912407,-541766940016589125145866,-557483126878352038835695,289251938463951676837720,173090984964922926730896,128983727486899688404917,290493777640067915049878,203348346083126248995804,20752705830179045376,260838132550238805224819,-66733248475015826708250,393231872044793642656501,357228274879277343506516,0,0,0,0,0,1208925819614629174706176,176084390517609461737241,115958126676851146385261]
private def jh13 : Fin 33 → ℤ := ![-876756113798318985602331,-501028950403191085610904,254291035927827714871687,-307060032490705521061256,125071114379682671298552,385547312626122345238432,-238523997995324171559613,-550507807810643280457345,161331741084015089540093,79060341710725939379204,845351331683685958943657,-227946308403011709215762,624701584413083339085310,-215922561781844253912407,233209113078725588241964,157761797931144799668969,-314774031746019900440521,173090984964922926730896,-172939083075424058508283,74651804491847892414421,1208932737143656815788032,20752705830179045376,-233696145498520046378397,-153099609974432229047263,-119779460101213404074741,0,0,0,0,0,0,124761177885988452199216,-21112446134504758976970]
private def jh14 : Fin 33 → ℤ := ![47017127020937516054777,-446422897417206761805968,-501028950403191085610904,455467598611999824928622,-307060032490705521061256,305145504341437733316406,385547312626122345238432,232600371947384655252703,-550507807810643280457345,-312479566663391905397897,-168117893882104350970881,845351331683685958943657,382354205590761141535173,624701584413083339085310,-541762033372892867093785,291021591394911697742325,124761891775174658950766,-314774031746019900440521,128984717921460263449131,-458653994948914471335143,0,1208932737143656815788032,260838132668986740501875,-987764227120755258284886,402399540879872670763970,0,0,0,0,0,0,788181066055158600952449,-134718603571861962213494]
private def jh15 : Fin 33 → ℤ := ![-961227495677272660155637,-797052447603704200180440,-446422897417206761805968,661884165429099504635115,455467598611999824928622,243513481686070677061304,305145504341437733316406,-929773902268294887770284,232600371947384655252703,161347461778085451527402,1433934402156076340243087,-168117893882104350970881,500756309631985537093844,382354205590761141535173,-215917717597274666938648,-892063683033784399194360,788185576063394847968980,124761891775174658950766,173092788029742612655484,349820551887151636972133,0,0,27670274440238727168,-201614523643342268309314,499932116124615859268362,0,0,0,0,0,0,-201603948011897157864994,34880595689636800193715]
private def jh16 : Fin 33 → ℤ := ![85609687704142955301340,-208778609137641505421076,-797052447603704200180440,413528932792782821723496,661884165429099504635115,-439834495328372961046455,243513481686070677061304,-462102754525600076617045,-929773902268294887770284,-550493410678762170683548,493566474326920240771889,1433934402156076340243087,-201602794424853327581878,500756309631985537093844,624707475680489084643453,-730530159486031226694779,-201602794424853327581879,788185576063394847968980,-314773317860918600378844,255846745373202672864229,0,0,1208932737143656815788032,-425198716897562097589125,-287735987478165586340238,0,0,0,0,0,0,123134059575606267195086,-20717018494679432142534]
private def jh17 : Fin 33 → ℤ := ![811453514527942868880623,843876408513248129260582,-208778609137641505421076,1580186368027719636438982,413528932792782821723496,-568849451348841490323341,-439834495328372961046455,887275354600993705416312,-462102754525600076617045,232616187821758361282169,-687247867866037576759132,493566474326920240771889,456205599215597381205692,-201602794424853327581878,382367074931238015941789,296495662428687998832528,123134764154346819751700,-201602794424853327581879,124766401809217380097434,-708229406802629878922907,0,0,0,233812224582023110506338,-47560284098279740268065,0,0,0,0,0,0,233810886705397827849699,-39635530429263888540158]
private def jh18 : Fin 33 → ℤ := ![150409303391680816878099,106511564976970733874702,843876408513248129260582,236945069805585677531598,1580186368027719636438982,-330670712506411942366480,-568849451348841490323341,-89791725821209113620795,887275354600993705416312,-929753650596479125481274,-40169186160844122375295,-687247867866037576759132,233812224582023110506338,456205599215597381205692,500760926810097715895714,-714712613333238944976195,233812224582023110506338,123134764154346819751700,788186730856681168159428,227984675977606093249760,0,0,0,-260779807081656024623686,-1471018145784727340056752,0,0,0,0,0,0,-260781299284219983096795,45097203968835476364979]
private def jh19 : Fin 33 → ℤ := ![1303461713551422345191825,589265962364149666170833,106511564976970733874702,806630489826472101072566,236945069805585677531598,-281122452576241126209714,-330670712506411942366480,1392751854721739736041035,-89791725821209113620795,-462078703200052059941855,-1479256968866612404334654,-40169186160844122375295,-260779807081656024623686,233812224582023110506338,-201598131873641610432767,-353551992427707471354497,-260779807081656024623686,233812224582023110506338,-201602089850144406917770,396672085065234850054964,0,0,0,34587843050298408960,100973112394590983470275,0,0,0,0,0,0,34587645138205409280,440053318944719928518]
private def jh20 : Fin 33 → ℤ := ![-123533294308628251695028,24674405420859508810433,589265962364149666170833,-143692726157703732867774,806630489826472101072566,-125958200746962481592254,-281122452576241126209714,202008161800048600341513,1392751854721739736041035,887288807676042256699410,100972893961621465035125,-1479256968866612404334654,34587843050298408960,-260779807081656024623686,456209612041002341747735,159859662685555739363066,34587843050298408960,-260779807081656024623686,123136102038627493864653,-835881187906080448202421,0,0,0,1208932737143656815788032,-448465632288657988554685,0,0,0,0,0,0,1208925819614629174706176,-206650037166293773749365]
private def jh21 : Fin 33 → ℤ := ![309373554571186939507593,335429083452225394576136,24674405420859508810433,362018955716814899701654,-143692726157703732867774,-1011705879273783810632914,-125958200746962481592254,241787285719640380146944,202008161800048600341513,-89767769857721702386057,-410250635974465495134231,100972893961621465035125,1208932737143656815788032,34587843050298408960,233816702006992302203394,707146960018197699844413,1208932737143656815788032,34587843050298408960,233813717188956501337943,320743785182515804075120,0,0,0,0,-467386320954296140128424,0,0,0,0,0,0,0,428950245703086849508]
private def jh22 : Fin 33 → ℤ := ![-147845935105585050033174,-300999684990105271662763,335429083452225394576136,162235504573063908545853,362018955716814899701654,1288004057599983881916880,-1011705879273783810632914,-934757717989204956645125,241787285719640380146944,1392764552220910419294449,-467386320954296140128424,-410250635974465495134231,0,1208932737143656815788032,-260779806883745064086086,358086110450885356469573,0,1208932737143656815788032,-260779806883745064086086,789210612199938914354472,0,0,0,0,521676265456721416280806,0,0,0,0,0,0,0,403344633891061965402]
private def jh23 : Fin 33 → ℤ := ![-1077838248957624195111334,-150149371212644036946513,-300999684990105271662763,-845442596361906543194211,162235504573063908545853,688466302813314816126435,1288004057599983881916880,1043352530913442832561612,-934757717989204956645125,202017392982661284669566,521676265456721416280806,-467386320954296140128424,0,0,41505411660358090752,-907493985091502659048967,0,0,41505411660358090752,-907507762753170686305049,0,0,0,0,41505411660358090752,0,0,0,0,0,0,0,381398287549929528774]
private def jh24 : Fin 33 → ℤ := ![695389077978114547983667,1087208916594745530600454,-150149371212644036946513,729222829330457193015845,-845442596361906543194211,-1815003412655828158308267,688466302813314816126435,83010823320716181504,1043352530913442832561612,241800661622223913582705,41505411660358090752,521676265456721416280806,0,0,1208932737143656815788032,322836897398925549706683,0,0,1208932737143656815788032,-10245139475741109319778,0,0,0,0,1208932737143656815788032,0,0,0,0,0,0,0,324053619991775237616]
private def jh25 : Fin 33 → ℤ := ![198312026478511799813139,-878963791860375359002478,1087208916594745530600454,685938349536980263420081,729222829330457193015845,603638653189624457268310,-1815003412655828158308267,2417865474287313631576064,83010823320716181504,-934742793594824533009560,1208932737143656815788032,41505411660358090752,0,0,0,701336701234585788411438,0,0,0,701330731598514186680536,0,0,0,0,0,0,0,0,0,0,0,0,295839106096471109070]
private def jh26 : Fin 33 → ℤ := ![1120532151018305435498,-1911130825179169001816234,-878963791860375359002478,509393311681032237255976,685938349536980263420081,1402667432833099975091974,603638653189624457268310,0,2417865474287313631576064,1043352531388434573669836,0,1208932737143656815788032,0,0,0,-782394761516769582694101,0,0,0,-782394761516769582694101,0,0,0,0,0,0,0,0,0,0,0,0,233415221774038351363]
private def jh27 : Fin 33 → ℤ := ![1582874889488336885909901,-1030789898582305208840801,-1911130825179169001816234,2595996516327028048639365,509393311681032237255976,-1564789523033539165388202,1402667432833099975091974,0,0,96845960540835545088,0,0,0,0,0,48422980270417772544,0,0,0,48422980270417772544,0,0,0,0,0,0,0,0,0,0,0,0,188005622986614317048]
private def jh28 : Fin 33 → ℤ := ![798455908413471748393,145268940811253317632,-1030789898582305208840801,145268940811253317632,2595996516327028048639365,96845960540835545088,-1564789523033539165388202,0,0,2417865474287313631576064,0,0,0,0,0,1208932737143656815788032,0,0,0,1208932737143656815788032,0,0,0,0,0,0,0,0,0,0,0,0,152831504977526374867]
private def jh29 : Fin 33 → ℤ := ![387390492047717695510,3626798211430970447364096,145268940811253317632,3626798211430970447364096,145268940811253317632,2417865474287313631576064,96845960540835545088,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,123851851238302264970]
private def jh30 : Fin 33 → ℤ := ![387383842163342180352,0,3626798211430970447364096,0,3626798211430970447364096,0,2417865474287313631576064,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55341340528849453059]
private def jh31 : Fin 33 → ℤ := ![9671461897149254526304256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55340232221128654848]
private def jh32 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176]
def jh : Fin 33 → Fin 33 → ℤ := ![jh0,jh1,jh2,jh3,jh4,jh5,jh6,jh7,jh8,jh9,jh10,jh11,jh12,jh13,jh14,jh15,jh16,jh17,jh18,jh19,jh20,jh21,jh22,jh23,jh24,jh25,jh26,jh27,jh28,jh29,jh30,jh31,jh32]
private def r0 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,151115727451828646838272,0]
private def r1 : Fin 33 → ℤ := ![0,0,0,-13115364027706116380844895,0,-8648782637563737581983013,-1256712479949842446599458,-1070215678232440277396735,-2668602734094011665519850,-2928400140975793489552689,1676847064182790944600407,1698243630762021766945160,-1118500571583703540787240,-250163372698392407157065,-1243959647985204239712453,1294182456982005445192793,466203410395006500889722,1302799643148396477281138,47235273948629558190305,357171734675958016617775,-142197156577597086711644,1378578552366954320701046,-389872002907734034070010,-199345240696336371871087,666484933639418366560731,-323556973773988862872375,4805900812990240015127,-322010739226454191874352,165669736359597622700743,231735910009772915418147,-34803358440872277966071,31227735530258907602335,-147050312956805932729817]
private def r2 : Fin 33 → ℤ := ![0,0,0,8729274284103824139421492,0,16267212672436649445076473,-6626560703557078316115522,11064694786509872371709013,-5508400104279721239689008,6928346874348216061129380,-4566482792744856231392066,7939506559327616403695769,-3456426848234252584332039,5657498984081393927048806,-2792421210825092179407363,1587290982365159953512197,-1455915068632134097743626,1212523839580907668097472,-561074609188317072676808,860195575007936747416130,-488391387247855166261269,-580050476606917676845813,450923970368520521509199,-1369927702193375342564040,344803274112665301005143,-237853997910048237691543,-33978558852266360563466,-87377490349295157917410,-297322754173546170487062,-60644168474274412262582,187976684527780848558271,-14608661550180944779190,97873189996982120429940]
private def r3 : Fin 33 → ℤ := ![0,0,0,8802179298915668827999354,0,11704176092062236839392616,-3123808494821772829712646,5976218022181467292077317,-2202137499624583093663400,4538810948701034999258114,-2825095450323750028610660,3869028524463675534880825,-1506047940071043742549376,2939028303255335398186360,-1137789047580612870898443,462350925364187021033256,-842075348196609245146438,332598383238634774043890,-312778032941399746961989,383546411696018963220540,-205120691204516250373581,-808146914011233497499492,342236534796487889368857,-739538916711378430176298,-40397780917835746173800,-1632771609755225407522,-32980448070468403138631,286453729531192921515300,-183039106168045950714719,75896507231130919629207,27420211898890805174403,-63829721445906704415515,98690605756205800176232]
private def r4 : Fin 33 → ℤ := ![0,0,0,-5520712311090211713496446,0,-11817415053460943630446943,5964167430570777442640290,-10217759747368048156274511,4840272744794311219941157,-5792580509447652586874531,4124774202005698989263274,-6595444358959537414052351,3111037190184683354458213,-5340918633894514599026698,2477124191046014985020933,-1495041737954643708674005,1440382559906353887326343,-946514629420785170420256,482150467568441145444056,-682087912515218298223264,476486885647475987665009,93388359783430928256580,-396337299987916750444463,992296442540696493381964,-443215767673124944690219,326731356253468608209727,-12714033575092719701522,-74359414554047323941694,317994966771812170126541,-13922011779377131768611,114571886333907902511272,14608661550180944779190,-61898584848681103256776]
private def r5 : Fin 33 → ℤ := ![0,0,0,6469777093185671329268312,0,-4583090181747748886114405,6570781462157422914468156,-7359003515923540522020873,7306110350577892138774874,-2415616211587862264558137,1722372579211438626015380,-8350908232838545952738978,3936822767482120925004924,-4033297395835414486543943,3572623043348725665916344,-2634800073519288699339073,563807906702404116385074,-2453097039580546876987541,398314138489155283157525,-1111077219557965469757471,520976771673170005627837,-855647457533581234802330,71453202166869217051730,1408326236111572203071077,-939130729082373930580396,487784618075616132419845,42261820886217244685255,53335514542891905538578,26054054712672492020964,143014283945958834782057,11074719812972209187502,48902978873471695219769,72539560800900198830376]
private def r6 : Fin 33 → ℤ := ![0,0,0,-4812842959520418638887569,0,-6674696428463558721944295,993589909479451310212848,-1270402558712736323151754,1002191039228115029621776,-1703649547350845211382273,662562886108735863193188,-2016093300552118484465126,518084487074353844810739,-474870525280318992033162,472945529668615791579645,-138373866615774367257287,23298763088670315625925,-399013815240183746515824,118386212429813890849128,-267161493739077673789299,17856752400568767894390,729993175235230122883850,-81880005570905656597105,566446889479018273773115,147618740340689465527613,-133316037515130555777277,70038888641038620397481,242605357355013722788656,-31008318897398999459218,111849270380477316046789,150640053514781460748774,0,-53961907722451525759746]
private def r7 : Fin 33 → ℤ := ![0,0,0,-2194037974120243772173589,0,2412359607506675995901995,-3035714108400970609348182,3875540728388770869387537,-3157877592492083859226529,1405725158601362594193470,-1125286962055860501230526,3651261228947000836683119,-1765031419258733547660604,2108981450288214773158220,-1560327542821584093310569,983952455114826315877598,-417691356963972444618557,823965823858280764855830,-231394090651681786541881,700897287382589329544237,-254028801089529213972905,554536153842632112270753,-6612818942194796984161,-185873319747899120415922,466457317347101308604378,29597485279304815588810,121193497140655283375321,-23816071167002624948514,29498324510838140194087,28614446292263873035112,-36161315299324423544964,-17966027573557625420180,-24599696207588007197214]
private def r8 : Fin 33 → ℤ := ![0,0,0,-1175495780297329338721276,0,4290060828827001344832640,-1977410924628122879484915,645121304857341921154841,-3002463292575247858709196,192620962629882216967860,178070564407327129504703,3761847477983176505595292,-1346937092069142177191046,223339659839182371031179,-1401913928378372943805372,396569842451518817306475,283204975748908886337598,265187120554251991068927,-304040321728554157168749,657742480571017380384335,13186792017883986716014,294830624497383799159892,-157694253776982165487208,-741448002856556278201774,348163685080599647726801,53525935611632751885888,283541417903391837999618,-133413465024111522161219,43659564825927102161761,112479776665531777779702,-40717145880414278402131,-9251499823641555828335,-13179735004454912315887]
private def r9 : Fin 33 → ℤ := ![0,0,0,9052912785570868058851026,0,22846017461935434649270986,-11467464919937276233438570,18238869927944261053715943,-10006119151759446398960738,10367835838539872259159661,-7074003940770131925596657,13520741821741239622880484,-6133726802436209348012798,9483084795626674208405378,-5048695324508782627378923,3107407930242940014922923,-2342091311783458142463408,2376802425815449298492011,-908739387127956318381283,1505170696894304852621138,-880394864435903135885052,-294691849520355365455623,619172828246624869120221,-1865181180129577391869114,862414423894799890567639,-717213615301688201692410,107177808631404716472659,2683074063893793125924,-14003415649788445096514,-21360421439590208160795,2871761858035447954326,-2,101501845886751138045104]
private def r10 : Fin 33 → ℤ := ![0,0,0,-15195414412988679675822531,0,-6569557133281590286430390,-4708816412902617246827039,4078230958208761926705349,-5829779812165457501347754,-921095796140353724618536,47563534348297737602725,5231559884584993457995679,-3048407188978151119318234,2608306805125296705590014,-2844913237354623060811071,2757573708528591340559461,-185573539445432190934674,2333224470794003010594242,-100631597357015522757445,267516428580199319497195,-441026089936444561657099,1625678999719969660966433,-247546661822635270643051,-690893537171037543610809,1056410811115733393623316,-273481103706060696234897,57705572447658790219333,-114338323174916021026103,19436969356693234139860,115166843867398290484913,-43728184091475621646339,75557863725911722508549,-170371972918021882559464]
private def r11 : Fin 33 → ℤ := ![0,0,0,-28788280041489489970015148,0,-29480284307077466152371825,589026966629035617028316,-2591540864807947486090179,-354452411498371761030694,-6870539179847146194742465,3059273936186174964413449,-3569642812269771967697161,-108528437148917599662292,-331778904061064820563378,-195741927270555177622948,2320303224560063095301086,250862976345508420309021,2375674166497453976492748,691754815994966480895154,-525918234479052619355621,-420976789599307640343087,2881149041914778504166817,-539159783276148833025452,366874394208004531798306,961745344742840175579374,-625277595695906867602807,388206608437182417465178,-314696561177409300622559,21003646365961329558928,-22791892695217635363992,63136416685795506090120,-9251499823641555828332,-322776064823387926148919]
private def r12 : Fin 33 → ℤ := ![0,0,0,3997946514553292410130636,0,1411609358727177868250035,4351578388025223357958423,-2953822021160844224967431,2999421950463478014597957,-2117293969251729069653674,853292367780158600062331,-3120318541863216466496357,2409106166946288578327618,-1576308985708204960275311,1440092060452490439591902,-1541523947244770161508487,435530201207816528524961,-1182772983716890637637723,33312976937449298107230,-9022439654302764136399,301138816183244122047945,-3015842268561776362424,-88224523075011323760941,478571995933331179651546,-577779639538971135671595,122407501968676857609794,-10421861801487645654650,-89169592750862062374457,3222747899425192702514,-18246992159036719650233,12433953826948506055883,67755595614223628857864,44825235876617677664275]
private def r13 : Fin 33 → ℤ := ![0,0,0,-35398812209857583364935904,0,-34975565957002728082504470,-682839119924446462125743,-6278235619965027639115410,-1535693547810447290458616,-9887981320853111754679266,3962002993398582952719387,-3609928297040091428553651,-1146332322908794247109093,-2476027915980586741569089,-681626543890289473068397,2289328693056203328982107,307321905888606247916445,2583389857170757933870369,871183954725421572688159,-660656466713611067657028,-306206544008235953586959,3510102082599357294364545,6102128165381547618909,699293892619995399867512,1293308130219581713346818,-416122657577404724748111,121831037583301719107302,-73966279834802357223199,-54356188521722220748966,-5709272567512549982965,-52199681653576410774387,5358338526399352046565,-396893780665361278986401]
private def r14 : Fin 33 → ℤ := ![0,0,0,9841858319449112357501111,0,-3116397933784768167097674,3107632217583432179182834,-7669194385059498900001787,6651241470532401330557679,-668738692461856183974409,1052503995970688820852668,-8809438951013062422545005,1973799553426204589924570,-4341553054879000250511448,3208340749346379054857244,-2650177477459492502535283,449860399354851684968717,-2438146433477839434387410,248399160705585141176188,-1605054085395601165368030,402633307050144468839768,-1221732610435991433262403,277421818101080856459631,1496627751599306499449308,-398525335469603791658019,618487973698020812636880,-104342834750341069385056,188454682234130714106601,-7744907638496618294239,-63417288807061800140388,-11561209586629117169937,547163152971813245050,110347554432666442500241]
private def r15 : Fin 33 → ℤ := ![0,0,0,-470039197086429119766283,0,-4644279404345530396898473,4586822491461140363420542,-7873266060097154275000210,3578961835993784779660679,-3773696359436716533142328,2813086962956327649338022,-4163221928684121744551881,2435234317630629227832255,-4339777071443423958153067,1868360806520814551844262,-2274673401897322116755699,1066717661991105924718775,-1255522680619495519301867,85075888467473499420822,-1052968342748387990373532,335871470979987983906216,32405147877865682361602,47666990500321733461440,614883545814433967414157,-415786993991772434689406,624286040782939142620510,-73334922513587921676956,249521850535280660515848,125844432671018395861217,97013712253116311106119,49545783087420615898315,-21912992325271935063343,-5270109993707449110056]
private def r16 : Fin 33 → ℤ := ![0,0,0,2738519549682956330944418,0,-219945293086777756175244,-350515207330832322765385,-2359784334731786467268576,1076110765784409181363000,905523627255620761084003,465816315728575349858317,-1057626511670668485914539,-76781520480650796205097,-1478883847714706933018954,591322505703162090492739,183164339627874986374228,220680895834751529748537,-230979927190296071558898,-125542716179975963278992,-338609827600671319693829,117987106989354579368852,36125193079855487542488,41238464277572437696442,273348869245306249898825,-188534332468072479872135,199206057253890049834887,5547630100610292549183,-132696935749611982353791,-2490505800018512263202,-11399407052243517257633,6019921348439184699125,5711571222460772436302,30704458981733840373946]
private def r17 : Fin 33 → ℤ := ![0,0,0,-6956516904519620911171081,0,-2709050504869395882905469,1255878472144716943697890,-1110757303274725782298808,-1312281403483311594602331,-1547444888907030310747432,2398051250382758220075723,1753059317910745443642734,414999754788452644729650,-231403738763729357682070,-573223926389515408482085,404814186842525624297053,1194245666243802490879919,767883951897908312532901,144897995720278073541686,291152959022330705428685,-13090961086750015142649,728406097305874513553260,138385769442412672827884,54728598339543676699021,294410773287539412166555,-37068400512401144186909,73769761813866422142872,-33184031998160148707029,-80146421526215577463170,18681412902327637822065,-35291622388333356093535,2809474824428856350053,-77996919165791310918576]
private def r18 : Fin 33 → ℤ := ![0,0,0,5957409833676266710469510,0,-2930968531142079274972572,7589051308975400992527978,-1207957517709997722638123,6892900815487070137785754,-801471407608374529121586,-21846697103240898693544,-6397074487900011724947162,4813354861510367351132795,-518826734526898147358436,3300768013788551076763189,-1752702566831313735103161,-301545235358554492483940,-1593499516719595704106558,1113773569071689803742249,-747971562120708260680135,384200059246954184911862,-835182106395079867107319,93343298688008533885178,1202998788212638354366204,-587747331077549885388115,40661232055331452684728,-93196925698507191036247,137060431626992219268021,9701541127258534494347,-65083018159852088830728,-12837063636175532997422,547163152971813245051,66794865823275806389480]
private def r19 : Fin 33 → ℤ := ![0,0,0,-4567459456508945450651724,0,-10440904532570381441756589,1176886512684041704182989,1126576065266943121851578,2639983548215399774981019,-820972220593144243290255,-558424255382603655483736,-4555480851309236490588296,875203256300205799177776,1051638359397441892774733,1140984870600908918990105,444532355135077484013018,-686769336070046838825904,-948196282360415843324259,371892150208486152758946,-105051129276216609775308,8420438280670453459298,806740894855170914585186,-156440289511712713797257,549792975588602487267120,127767024583338108540234,-266831625108244350857679,-52034929960432495971345,144305907721610517798361,134593301281494135628191,68668439608809130761457,53996908303265758507541,-21912992325271935063342,-51210651955852302823787]
private def r20 : Fin 33 → ℤ := ![0,0,0,-3831469982947354045070560,0,-3628185128138902625166606,-249872884006309103728858,-666704366291170487083176,-303038203736319420459041,-505955684248894849254510,-101285533936647591414533,115817522570873379262388,-20372730941428826152787,786645758701658662388034,-184223427079831812522519,464759356806659787384547,-94242556939111830223894,493925698346134912406277,68357235124258072323037,343430236039670295142743,20741512809740563235652,312919937825085129244690,-28449180704923027994896,64484470370342606769302,119437657513638059634671,-115200025954741639709839,46952636628354214338372,-32517783373332467659222,3942878848799597540234,11511146449921204193796,-5029713098226816087747,3347272191176487305651,-42958690196230759017965]
private def r21 : Fin 33 → ℤ := ![0,0,0,-14885029764051843653027989,0,-14234919417977676151654667,738060429166200879405570,-6278812576513801692542376,-385968405839963792992371,-4312103002466566633059435,2800790330959076740200305,-3378751535469555592972318,234781251209246592168666,-2760951824765623337552905,617700983450394108584928,538828155686091907249115,733990885358920169002788,285172566782270132413717,380618033157645875678530,-657626164525139941107676,289366895976578407482863,927542765107924951229543,-263415882374229110357019,442977555740334686027004,379310117213035342354562,-33346086699852209568988,71236815402961461042336,-126992207322382883973272,79569769433327804688547,7370744806013961106715,-7163767307568472428806,5729495283234506645277,-166891920083290697811161]
private def r22 : Fin 33 → ℤ := ![0,0,0,55540899171285288188829116,0,61919463211227171978686886,-1933211495250927118151338,10807059340535800191514749,-1610225494870080671638279,14936971116341750444157869,-8419362719169666401120960,10531579086378905752594336,44196812680716135046218,3718211100863291231355174,-914736404442024983925257,-3826915977335259509795405,-434718697840315422088219,-3760362547928554192802472,-1764042402725426635223361,1597967774848160309052380,675304927254815994611174,-5088941864454221426783725,853995975304198489445096,-1701919553784657084644587,-1832191812893302149783514,986613155352176866740046,-251606697801176694155916,118036525495493764868053,-105058676400998212535449,86676203741734466986117,17740315407784052010750,-9958783554673550011863,622728167345300201146717]
private def r23 : Fin 33 → ℤ := ![0,0,0,-43015330233851334225311967,0,-57999881519701989200039562,12976650108688987647675860,-20873111654412377359792909,10084348772638736750229400,-18453817659673204785864664,9428146251533801121744857,-19237851422236165802411019,6793254038314459953326897,-9566580656056265731424718,4690776403047458973413614,-486972120386302803623749,1998046271550459166025328,25135049403376861849954,1682145826950427381146271,-2348584342604267353092406,1083861779498417810829432,3615318700244289480405823,-774698868013435830792166,2793590639873216840327575,23306238866073036501550,-102098190286304245736058,171264698200674815678428,-95172902926808129590047,-19091583286637940952054,-40076080032186429793061,40806651967778317207850,5901588588122271981823,-482290675231415098213953]
private def r24 : Fin 33 → ℤ := ![0,0,0,12077313682234411213830552,0,3044927914094183661383784,7494394165314294556393278,-10833268688482292134538488,7094008633856839018866583,-2754055092234855870815187,2875521375945002594792273,-7006073024519311988205145,4281384222422008558003160,-6281870626392786973876479,3590056284485773946152829,-3118595967467022694507964,1424751881740844610793433,-2709553909672900329347751,-291934655508770707952938,-446979325626656690526685,765944366107248787693629,-1842914780409776569278842,-62900740370718547846738,936202413956595407678905,-916660672322480320898979,838014940010183352444522,-190911806568717051602669,-144615626368648654402860,125311987804644125893542,-100025673518842201827625,68249755072134519308365,22057085779565333009930,135411625090874653928312]
private def r25 : Fin 33 → ℤ := ![1208925819614629174706176,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def r26 : Fin 33 → ℤ := ![0,1208925819614629174706176,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def r27 : Fin 33 → ℤ := ![0,0,1208925819614629174706176,-2783272609179324391898504,0,-3486671171059784539829360,172463049635000016097542,-736900835496642346279346,351127500945392091312389,-830843432879444707100132,471725946188672459771603,-711604946526777943315590,130756813219092426063715,-232513525132649378661492,192357462808398811140274,138416406220860856478963,93405277418387486013713,111329065266352703594416,111379858832458414833516,-81543741052831552295987,40234066160748552208162,194565482944186991317650,-54647109761483657941806,81987110990704743295921,83387589522701023214247,-54446950893042765863634,-13780561385914443993821,-18779474012535030264381,16672687506458662880628,1620694333900119731754,-1101698082819108857081,2029782705591994325192,-8827514186129546066691]
private def r28 : Fin 33 → ℤ := ![0,0,0,17033184399671358694861192,1208925819614629174706176,22828408810610852258872269,-859353331277582680358236,-258732072503789489828482,-1847357829997155977109389,3549953737732132033883472,-1548163185345234149458361,4400343581776810990976035,-317309967789659903850526,-1014835536955403294289405,-1139447495032944477924240,-1776731241139661367703928,221908548615082839305579,-1134515581827932610136317,-676828210991206919435639,240826547021415004622618,-148894235021486583508931,-1828393136989277207504481,348523961252696140647115,-677006649403691528017079,-613732328492557718505716,653679229565720839994274,24053299769432639764103,34089328304712698182647,-16981091293023345608500,18348909177279749295516,-1946138946362516154960,2347107651351793257,11911217716561240676569]
private def r29 : Fin 33 → ℤ := ![0,0,0,-13274876102166469625202392,0,-17980735722857760867154653,2636779709258699721625948,-3665271927958236230327024,3762319911432346225067413,-4666211085326201877739352,2571151508756183004790900,-5401246112294618204076208,1655529712736242670586523,-1361405618551555567931124,1934727691400675815108772,397926636157126123437375,509918064950160912952576,131382903722799931050244,598774668913938871437996,-463099952799298679818246,419671259056785222875735,1274081273423994293818958,-209700406820475384808834,684963266792850038939187,151365618812012589266560,-203207910005162304765956,-79766715951347873704735,-25865234458181890198087,-12097864343888722693321,-8073305491418787727165,10879648823143329649506,321944197240259725346,31008077644068486632628]
private def r30 : Fin 33 → ℤ := ![0,0,0,8974655930581025231553527,0,6951223773568007963280985,-558625883703125291277801,-4940787853132714267473990,814550969359152395732639,-360188335753320316918954,683900523525969958197255,-596766198985378390300414,639118220476483449579967,-3282858264215866425537221,368558177503856662438780,-1733147833226319242039592,684395178504007937824571,-1006820068919275034289465,-115199803796364731840133,-345453680172508785909046,10468126011229130954687,-1056547075489649258113390,200629905603763388232384,73707988982147950445558,-340852912175801182390669,632423415296274281104850,-44626278828989572677111,-10234413009865412550375,26807323188344287931561,-24967169775584942334780,12427390138692524941084,6854430695044671685543,-45280991226599349458520]
private def r31 : Fin 33 → ℤ := ![0,0,0,-7642667487379505715969472,0,-12274082414444584300061006,323245460177412819424024,2906242790923446977932954,1697776359409638695113416,-725308740607799256869614,207831962232209517792268,-2438953692761652040642000,138049988049577314445904,2082337653704315343847327,1024536640208189099911106,1351155030633578114178496,-412983535994816649891493,515067088524158595686022,360751151735125213364643,102447312208731002586477,262699209838261549693372,1066015400690406733692283,-275049990442131735012876,288938538983990800819903,355446780690951612646233,-547763946961956801484600,-90789376497950616253828,-24799537733760539565635,-2734599167839143595819,-761938760097901111454,6261335712164363919885,-2529628722926935712625,121394285733555082278728]
private def r32 : Fin 33 → ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1208925819614629174706176]
def r : Fin 33 → Fin 33 → ℤ := ![r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32]
def ji (i j : Fin 33) : I := ⟨jl i j,jh i j⟩
end MultiplicationBudget.Cubic32.Cert


-- Source MatrixCertificates.Degree32CubicChecks0

namespace MultiplicationBudget.Cubic32.Cert
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem centerList : chartList (cp box) = List.ofFn fc := by decide +kernel

theorem column0 : (chartList (inputJet box)).map (fun a=>a.slope 0) =
    List.ofFn (fun k : Fin 33 => ji k 0) := by decide +kernel
theorem slope0 : rowBound (errI (fun k j=>I.point (r k j)) ji 0) ≤ lb := by decide +kernel
theorem residual0 : (dotI (fun j=>I.point (r 0 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row0 : rowBound (fun j=>I.point (r 0 j)) ≤ rb := by decide +kernel

theorem column4 : (chartList (inputJet box)).map (fun a=>a.slope 4) =
    List.ofFn (fun k : Fin 33 => ji k 4) := by decide +kernel
theorem slope4 : rowBound (errI (fun k j=>I.point (r k j)) ji 4) ≤ lb := by decide +kernel
theorem residual4 : (dotI (fun j=>I.point (r 4 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row4 : rowBound (fun j=>I.point (r 4 j)) ≤ rb := by decide +kernel

theorem column8 : (chartList (inputJet box)).map (fun a=>a.slope 8) =
    List.ofFn (fun k : Fin 33 => ji k 8) := by decide +kernel
theorem slope8 : rowBound (errI (fun k j=>I.point (r k j)) ji 8) ≤ lb := by decide +kernel
theorem residual8 : (dotI (fun j=>I.point (r 8 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row8 : rowBound (fun j=>I.point (r 8 j)) ≤ rb := by decide +kernel

theorem column12 : (chartList (inputJet box)).map (fun a=>a.slope 12) =
    List.ofFn (fun k : Fin 33 => ji k 12) := by decide +kernel
theorem slope12 : rowBound (errI (fun k j=>I.point (r k j)) ji 12) ≤ lb := by decide +kernel
theorem residual12 : (dotI (fun j=>I.point (r 12 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row12 : rowBound (fun j=>I.point (r 12 j)) ≤ rb := by decide +kernel

theorem column16 : (chartList (inputJet box)).map (fun a=>a.slope 16) =
    List.ofFn (fun k : Fin 33 => ji k 16) := by decide +kernel
theorem slope16 : rowBound (errI (fun k j=>I.point (r k j)) ji 16) ≤ lb := by decide +kernel
theorem residual16 : (dotI (fun j=>I.point (r 16 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row16 : rowBound (fun j=>I.point (r 16 j)) ≤ rb := by decide +kernel

theorem column20 : (chartList (inputJet box)).map (fun a=>a.slope 20) =
    List.ofFn (fun k : Fin 33 => ji k 20) := by decide +kernel
theorem slope20 : rowBound (errI (fun k j=>I.point (r k j)) ji 20) ≤ lb := by decide +kernel
theorem residual20 : (dotI (fun j=>I.point (r 20 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row20 : rowBound (fun j=>I.point (r 20 j)) ≤ rb := by decide +kernel

theorem column24 : (chartList (inputJet box)).map (fun a=>a.slope 24) =
    List.ofFn (fun k : Fin 33 => ji k 24) := by decide +kernel
theorem slope24 : rowBound (errI (fun k j=>I.point (r k j)) ji 24) ≤ lb := by decide +kernel
theorem residual24 : (dotI (fun j=>I.point (r 24 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row24 : rowBound (fun j=>I.point (r 24 j)) ≤ rb := by decide +kernel

theorem column28 : (chartList (inputJet box)).map (fun a=>a.slope 28) =
    List.ofFn (fun k : Fin 33 => ji k 28) := by decide +kernel
theorem slope28 : rowBound (errI (fun k j=>I.point (r k j)) ji 28) ≤ lb := by decide +kernel
theorem residual28 : (dotI (fun j=>I.point (r 28 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row28 : rowBound (fun j=>I.point (r 28 j)) ≤ rb := by decide +kernel

theorem column32 : (chartList (inputJet box)).map (fun a=>a.slope 32) =
    List.ofFn (fun k : Fin 33 => ji k 32) := by decide +kernel
theorem slope32 : rowBound (errI (fun k j=>I.point (r k j)) ji 32) ≤ lb := by decide +kernel
theorem residual32 : (dotI (fun j=>I.point (r 32 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row32 : rowBound (fun j=>I.point (r 32 j)) ≤ rb := by decide +kernel

end MultiplicationBudget.Cubic32.Cert


-- Source MatrixCertificates.Degree32CubicChecks1

namespace MultiplicationBudget.Cubic32.Cert
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem column1 : (chartList (inputJet box)).map (fun a=>a.slope 1) =
    List.ofFn (fun k : Fin 33 => ji k 1) := by decide +kernel
theorem slope1 : rowBound (errI (fun k j=>I.point (r k j)) ji 1) ≤ lb := by decide +kernel
theorem residual1 : (dotI (fun j=>I.point (r 1 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row1 : rowBound (fun j=>I.point (r 1 j)) ≤ rb := by decide +kernel

theorem column5 : (chartList (inputJet box)).map (fun a=>a.slope 5) =
    List.ofFn (fun k : Fin 33 => ji k 5) := by decide +kernel
theorem slope5 : rowBound (errI (fun k j=>I.point (r k j)) ji 5) ≤ lb := by decide +kernel
theorem residual5 : (dotI (fun j=>I.point (r 5 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row5 : rowBound (fun j=>I.point (r 5 j)) ≤ rb := by decide +kernel

theorem column9 : (chartList (inputJet box)).map (fun a=>a.slope 9) =
    List.ofFn (fun k : Fin 33 => ji k 9) := by decide +kernel
theorem slope9 : rowBound (errI (fun k j=>I.point (r k j)) ji 9) ≤ lb := by decide +kernel
theorem residual9 : (dotI (fun j=>I.point (r 9 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row9 : rowBound (fun j=>I.point (r 9 j)) ≤ rb := by decide +kernel

theorem column13 : (chartList (inputJet box)).map (fun a=>a.slope 13) =
    List.ofFn (fun k : Fin 33 => ji k 13) := by decide +kernel
theorem slope13 : rowBound (errI (fun k j=>I.point (r k j)) ji 13) ≤ lb := by decide +kernel
theorem residual13 : (dotI (fun j=>I.point (r 13 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row13 : rowBound (fun j=>I.point (r 13 j)) ≤ rb := by decide +kernel

theorem column17 : (chartList (inputJet box)).map (fun a=>a.slope 17) =
    List.ofFn (fun k : Fin 33 => ji k 17) := by decide +kernel
theorem slope17 : rowBound (errI (fun k j=>I.point (r k j)) ji 17) ≤ lb := by decide +kernel
theorem residual17 : (dotI (fun j=>I.point (r 17 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row17 : rowBound (fun j=>I.point (r 17 j)) ≤ rb := by decide +kernel

theorem column21 : (chartList (inputJet box)).map (fun a=>a.slope 21) =
    List.ofFn (fun k : Fin 33 => ji k 21) := by decide +kernel
theorem slope21 : rowBound (errI (fun k j=>I.point (r k j)) ji 21) ≤ lb := by decide +kernel
theorem residual21 : (dotI (fun j=>I.point (r 21 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row21 : rowBound (fun j=>I.point (r 21 j)) ≤ rb := by decide +kernel

theorem column25 : (chartList (inputJet box)).map (fun a=>a.slope 25) =
    List.ofFn (fun k : Fin 33 => ji k 25) := by decide +kernel
theorem slope25 : rowBound (errI (fun k j=>I.point (r k j)) ji 25) ≤ lb := by decide +kernel
theorem residual25 : (dotI (fun j=>I.point (r 25 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row25 : rowBound (fun j=>I.point (r 25 j)) ≤ rb := by decide +kernel

theorem column29 : (chartList (inputJet box)).map (fun a=>a.slope 29) =
    List.ofFn (fun k : Fin 33 => ji k 29) := by decide +kernel
theorem slope29 : rowBound (errI (fun k j=>I.point (r k j)) ji 29) ≤ lb := by decide +kernel
theorem residual29 : (dotI (fun j=>I.point (r 29 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row29 : rowBound (fun j=>I.point (r 29 j)) ≤ rb := by decide +kernel

end MultiplicationBudget.Cubic32.Cert


-- Source MatrixCertificates.Degree32CubicChecks2

namespace MultiplicationBudget.Cubic32.Cert
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem column2 : (chartList (inputJet box)).map (fun a=>a.slope 2) =
    List.ofFn (fun k : Fin 33 => ji k 2) := by decide +kernel
theorem slope2 : rowBound (errI (fun k j=>I.point (r k j)) ji 2) ≤ lb := by decide +kernel
theorem residual2 : (dotI (fun j=>I.point (r 2 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row2 : rowBound (fun j=>I.point (r 2 j)) ≤ rb := by decide +kernel

theorem column6 : (chartList (inputJet box)).map (fun a=>a.slope 6) =
    List.ofFn (fun k : Fin 33 => ji k 6) := by decide +kernel
theorem slope6 : rowBound (errI (fun k j=>I.point (r k j)) ji 6) ≤ lb := by decide +kernel
theorem residual6 : (dotI (fun j=>I.point (r 6 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row6 : rowBound (fun j=>I.point (r 6 j)) ≤ rb := by decide +kernel

theorem column10 : (chartList (inputJet box)).map (fun a=>a.slope 10) =
    List.ofFn (fun k : Fin 33 => ji k 10) := by decide +kernel
theorem slope10 : rowBound (errI (fun k j=>I.point (r k j)) ji 10) ≤ lb := by decide +kernel
theorem residual10 : (dotI (fun j=>I.point (r 10 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row10 : rowBound (fun j=>I.point (r 10 j)) ≤ rb := by decide +kernel

theorem column14 : (chartList (inputJet box)).map (fun a=>a.slope 14) =
    List.ofFn (fun k : Fin 33 => ji k 14) := by decide +kernel
theorem slope14 : rowBound (errI (fun k j=>I.point (r k j)) ji 14) ≤ lb := by decide +kernel
theorem residual14 : (dotI (fun j=>I.point (r 14 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row14 : rowBound (fun j=>I.point (r 14 j)) ≤ rb := by decide +kernel

theorem column18 : (chartList (inputJet box)).map (fun a=>a.slope 18) =
    List.ofFn (fun k : Fin 33 => ji k 18) := by decide +kernel
theorem slope18 : rowBound (errI (fun k j=>I.point (r k j)) ji 18) ≤ lb := by decide +kernel
theorem residual18 : (dotI (fun j=>I.point (r 18 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row18 : rowBound (fun j=>I.point (r 18 j)) ≤ rb := by decide +kernel

theorem column22 : (chartList (inputJet box)).map (fun a=>a.slope 22) =
    List.ofFn (fun k : Fin 33 => ji k 22) := by decide +kernel
theorem slope22 : rowBound (errI (fun k j=>I.point (r k j)) ji 22) ≤ lb := by decide +kernel
theorem residual22 : (dotI (fun j=>I.point (r 22 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row22 : rowBound (fun j=>I.point (r 22 j)) ≤ rb := by decide +kernel

theorem column26 : (chartList (inputJet box)).map (fun a=>a.slope 26) =
    List.ofFn (fun k : Fin 33 => ji k 26) := by decide +kernel
theorem slope26 : rowBound (errI (fun k j=>I.point (r k j)) ji 26) ≤ lb := by decide +kernel
theorem residual26 : (dotI (fun j=>I.point (r 26 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row26 : rowBound (fun j=>I.point (r 26 j)) ≤ rb := by decide +kernel

theorem column30 : (chartList (inputJet box)).map (fun a=>a.slope 30) =
    List.ofFn (fun k : Fin 33 => ji k 30) := by decide +kernel
theorem slope30 : rowBound (errI (fun k j=>I.point (r k j)) ji 30) ≤ lb := by decide +kernel
theorem residual30 : (dotI (fun j=>I.point (r 30 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row30 : rowBound (fun j=>I.point (r 30 j)) ≤ rb := by decide +kernel

end MultiplicationBudget.Cubic32.Cert


-- Source MatrixCertificates.Degree32CubicChecks3

namespace MultiplicationBudget.Cubic32.Cert
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem column3 : (chartList (inputJet box)).map (fun a=>a.slope 3) =
    List.ofFn (fun k : Fin 33 => ji k 3) := by decide +kernel
theorem slope3 : rowBound (errI (fun k j=>I.point (r k j)) ji 3) ≤ lb := by decide +kernel
theorem residual3 : (dotI (fun j=>I.point (r 3 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row3 : rowBound (fun j=>I.point (r 3 j)) ≤ rb := by decide +kernel

theorem column7 : (chartList (inputJet box)).map (fun a=>a.slope 7) =
    List.ofFn (fun k : Fin 33 => ji k 7) := by decide +kernel
theorem slope7 : rowBound (errI (fun k j=>I.point (r k j)) ji 7) ≤ lb := by decide +kernel
theorem residual7 : (dotI (fun j=>I.point (r 7 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row7 : rowBound (fun j=>I.point (r 7 j)) ≤ rb := by decide +kernel

theorem column11 : (chartList (inputJet box)).map (fun a=>a.slope 11) =
    List.ofFn (fun k : Fin 33 => ji k 11) := by decide +kernel
theorem slope11 : rowBound (errI (fun k j=>I.point (r k j)) ji 11) ≤ lb := by decide +kernel
theorem residual11 : (dotI (fun j=>I.point (r 11 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row11 : rowBound (fun j=>I.point (r 11 j)) ≤ rb := by decide +kernel

theorem column15 : (chartList (inputJet box)).map (fun a=>a.slope 15) =
    List.ofFn (fun k : Fin 33 => ji k 15) := by decide +kernel
theorem slope15 : rowBound (errI (fun k j=>I.point (r k j)) ji 15) ≤ lb := by decide +kernel
theorem residual15 : (dotI (fun j=>I.point (r 15 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row15 : rowBound (fun j=>I.point (r 15 j)) ≤ rb := by decide +kernel

theorem column19 : (chartList (inputJet box)).map (fun a=>a.slope 19) =
    List.ofFn (fun k : Fin 33 => ji k 19) := by decide +kernel
theorem slope19 : rowBound (errI (fun k j=>I.point (r k j)) ji 19) ≤ lb := by decide +kernel
theorem residual19 : (dotI (fun j=>I.point (r 19 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row19 : rowBound (fun j=>I.point (r 19 j)) ≤ rb := by decide +kernel

theorem column23 : (chartList (inputJet box)).map (fun a=>a.slope 23) =
    List.ofFn (fun k : Fin 33 => ji k 23) := by decide +kernel
theorem slope23 : rowBound (errI (fun k j=>I.point (r k j)) ji 23) ≤ lb := by decide +kernel
theorem residual23 : (dotI (fun j=>I.point (r 23 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row23 : rowBound (fun j=>I.point (r 23 j)) ≤ rb := by decide +kernel

theorem column27 : (chartList (inputJet box)).map (fun a=>a.slope 27) =
    List.ofFn (fun k : Fin 33 => ji k 27) := by decide +kernel
theorem slope27 : rowBound (errI (fun k j=>I.point (r k j)) ji 27) ≤ lb := by decide +kernel
theorem residual27 : (dotI (fun j=>I.point (r 27 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row27 : rowBound (fun j=>I.point (r 27 j)) ≤ rb := by decide +kernel

theorem column31 : (chartList (inputJet box)).map (fun a=>a.slope 31) =
    List.ofFn (fun k : Fin 33 => ji k 31) := by decide +kernel
theorem slope31 : rowBound (errI (fun k j=>I.point (r k j)) ji 31) ≤ lb := by decide +kernel
theorem residual31 : (dotI (fun j=>I.point (r 31 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row31 : rowBound (fun j=>I.point (r 31 j)) ≤ rb := by decide +kernel

end MultiplicationBudget.Cubic32.Cert


-- Source MatrixCertificates.Degree32CubicResult

namespace MultiplicationBudget.Cubic32.Cert
open Polynomial MatrixCertificates.Dyadic
set_option maxRecDepth 24000

private theorem center_eq (i : Fin 33) : chart (cp box) i = fc i := by
  simp only [chart,centerList,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]

private theorem columns (j : Fin 33) : (chartList (inputJet box)).map (fun a=>a.slope j) =
    List.ofFn (fun k : Fin 33 => ji k j) := by
  fin_cases j
  · exact column0
  · exact column1
  · exact column2
  · exact column3
  · exact column4
  · exact column5
  · exact column6
  · exact column7
  · exact column8
  · exact column9
  · exact column10
  · exact column11
  · exact column12
  · exact column13
  · exact column14
  · exact column15
  · exact column16
  · exact column17
  · exact column18
  · exact column19
  · exact column20
  · exact column21
  · exact column22
  · exact column23
  · exact column24
  · exact column25
  · exact column26
  · exact column27
  · exact column28
  · exact column29
  · exact column30
  · exact column31
  · exact column32

private theorem jac_eq (i : Fin 33) : (chart (inputJet box) i).slope = ji i := by
  funext j
  have h := congrArg (fun l : List I=>l[i.val]?.getD 0) (columns j)
  simp only [List.getElem?_map,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some] at h
  unfold chart
  cases hx : (chartList (inputJet box))[i.val]? <;> simpa [hx] using h

private theorem slope_bound (i : Fin 33) : rowBound (errI (fun k j=>I.point (r k j)) ji i) ≤ lb := by
  fin_cases i
  · exact slope0
  · exact slope1
  · exact slope2
  · exact slope3
  · exact slope4
  · exact slope5
  · exact slope6
  · exact slope7
  · exact slope8
  · exact slope9
  · exact slope10
  · exact slope11
  · exact slope12
  · exact slope13
  · exact slope14
  · exact slope15
  · exact slope16
  · exact slope17
  · exact slope18
  · exact slope19
  · exact slope20
  · exact slope21
  · exact slope22
  · exact slope23
  · exact slope24
  · exact slope25
  · exact slope26
  · exact slope27
  · exact slope28
  · exact slope29
  · exact slope30
  · exact slope31
  · exact slope32

private theorem residual_bound (i : Fin 33) : (dotI (fun j=>I.point (r i j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by
  fin_cases i
  · exact residual0
  · exact residual1
  · exact residual2
  · exact residual3
  · exact residual4
  · exact residual5
  · exact residual6
  · exact residual7
  · exact residual8
  · exact residual9
  · exact residual10
  · exact residual11
  · exact residual12
  · exact residual13
  · exact residual14
  · exact residual15
  · exact residual16
  · exact residual17
  · exact residual18
  · exact residual19
  · exact residual20
  · exact residual21
  · exact residual22
  · exact residual23
  · exact residual24
  · exact residual25
  · exact residual26
  · exact residual27
  · exact residual28
  · exact residual29
  · exact residual30
  · exact residual31
  · exact residual32

private theorem row_bound (i : Fin 33) : rowBound (fun j=>I.point (r i j)) ≤ rb := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32

theorem sparse_cube (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33, |(targetPoly κ).coeff i.val - p.coeff i.val| ≤ scaled eta) :
    Computes (inputs ℝ) 6 p :=
  covers_of_bounds box κ eta eb rb lb r fc ji
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    center_eq jac_eq slope_bound residual_bound row_bound p hd near

end MultiplicationBudget.Cubic32.Cert

namespace MultiplicationBudget
open Polynomial

/-- All 33 coefficients may vary independently in a closed cube of radius
2⁻²⁶ around this sparse polynomial of degree 32. Six products suffice. -/
theorem six_products_near_cubic (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33,
      |(X^32 + C (-(788978928213 : ℝ)/70368744177664)*X^3 : ℝ[X]).coeff i.val - p.coeff i.val|
        ≤ (1:ℝ)/2^26) : Computes (inputs ℝ) 6 p := by
  apply Cubic32.Cert.sparse_cube p hd
  have hk : Cubic32.scaled Cubic32.Cert.κ = -(788978928213 : ℝ)/70368744177664 := by
    norm_num [Cubic32.scaled,Cubic32.Cert.κ,MatrixCertificates.Dyadic.scale]
  have he : Cubic32.scaled Cubic32.Cert.eta = (1:ℝ)/2^26 := by
    norm_num [Cubic32.scaled,Cubic32.Cert.eta,MatrixCertificates.Dyadic.scale]
  simpa only [Cubic32.targetPoly,hk,he] using near

end MultiplicationBudget

#print axioms MultiplicationBudget.six_products_near_cubic


-- Source MatrixCertificates.MultiplicationCubicTail

/-! A local-to-global transfer for the cubic coefficient. A neighborhood
hypothesis at one nonzero cubic monomial perturbation is sufficient on
the monic centered slice; the resulting targets have unrestricted nonzero
leading coefficient and unrestricted degree-31 coefficient. -/
namespace MultiplicationBudget.CubicTail
open Polynomial Filter Topology
noncomputable section

def anchor (κ : ℝ) : ℝ[X] := X^32+C κ*X^3

def lowerCoeffs (p : ℝ[X]) : Fin 31→ℝ := fun i=>p.coeff i

def AtMostSix (p : ℝ[X]) : Prop := ∃ n ≤ 6, Computes (inputs ℝ) n p

/-- A relative coefficient neighborhood on the monic centered slice. Only
its 31 freely variable coordinates belong to the neighborhood. -/
def LocalCover (κ : ℝ) (S : Set ℝ[X]) : Prop :=
  ∃ U ∈ 𝓝 (lowerCoeffs (anchor κ)), ∀ q : ℝ[X],
    q.natDegree≤32 → q.coeff 32=1 → q.coeff 31=0 → lowerCoeffs q ∈ U → q∈S

private theorem affine_input {p : ℝ[X]} {n : ℕ} (h : Computes (inputs ℝ) n p) (a b : ℝ) :
    Computes (inputs ℝ) n (p.comp (C a*X+C b)) := by
  rw [comp_eq_aeval]
  apply h.linearImage
  change inputs ℝ ≤ Submodule.comap (aeval (C a*X+C b)).toLinearMap (inputs ℝ)
  apply Submodule.span_le.mpr
  intro q hq
  rcases hq with h | h
  · subst q
    change aeval (C a*X+C b) 1 ∈ inputs ℝ
    rw [map_one]; exact Submodule.subset_span (by simp)
  · obtain rfl : q=X := h
    change aeval (C a*X+C b) X ∈ inputs ℝ
    rw [aeval_X]
    have hx : (X:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
    have h1 : (1:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
    exact (inputs ℝ).add_mem (by simpa only [← smul_eq_C_mul] using (inputs ℝ).smul_mem a hx)
      (by simpa [smul_eq_C_mul] using (inputs ℝ).smul_mem b h1)

private def shift (p : ℝ[X]) : ℝ := -p.coeff 31 / (32*p.coeff 32)

/-- Coefficients extend polynomially in the contraction parameter t,
including t=0. The shift removes the degree-31 coefficient for every t. -/
private def path (p : ℝ[X]) (κ t : ℝ) : ℝ[X] :=
  (∑ i ∈ Finset.range 33, C (p.coeff i / p.coeff 32 * t^(32-i))*(X+C (shift p*t))^i) +
    C κ*(X+C (shift p*t))^3

private theorem path_coeff (p : ℝ[X]) (κ t : ℝ) (j : ℕ) :
    (path p κ t).coeff j =
      (∑ i ∈ Finset.range 33, (p.coeff i / p.coeff 32 * t^(32-i)) *
        ((shift p*t)^(i-j)*(i.choose j : ℝ))) +
      κ*((shift p*t)^(3-j)*((3:ℕ).choose j : ℝ)) := by
  simp only [path,coeff_add,finset_sum_coeff,coeff_C_mul,coeff_X_add_C_pow]

private theorem path_normal (p : ℝ[X]) (lc : p.coeff 32≠0) (κ t : ℝ) :
    (path p κ t).natDegree≤32 ∧ (path p κ t).coeff 32=1 ∧ (path p κ t).coeff 31=0 := by
  have low (j : ℕ) (hj : 31≤j) : ∑ i ∈ Finset.range 31,
      (p.coeff i / p.coeff 32*t^(32-i))*((shift p*t)^(i-j)*(i.choose j : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hi).trans_le hj)]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun j hi => ?_),?_,?_⟩
  · rw [path_coeff,Finset.sum_eq_zero (fun i h => by
      simp [Nat.choose_eq_zero_of_lt (show i<j by have := Finset.mem_range.mp h; omega)])]
    simp [Nat.choose_eq_zero_of_lt (show 3<j by omega)]
  · rw [path_coeff,Finset.sum_range_succ,Finset.sum_range_succ,low 32 (by decide)]
    norm_num [lc]
  · rw [path_coeff,Finset.sum_range_succ,Finset.sum_range_succ,low 31 (by decide)]
    norm_num [shift,lc]
    field_simp; ring

private theorem at_zero (p : ℝ[X]) (lc : p.coeff 32≠0) (κ : ℝ) : path p κ 0=anchor κ := by
  unfold path anchor
  rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun i hi => by
    have nz : 32-i≠0 := by have h := Finset.mem_range.mp hi; omega
    simp [zero_pow nz])]
  simp [lc]

private theorem path_cont (p : ℝ[X]) (κ : ℝ) : Continuous fun t=>lowerCoeffs (path p κ t) := by
  apply continuous_pi
  intro i
  simp only [lowerCoeffs,path_coeff]
  fun_prop

private theorem undo (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0)
    (κ t : ℝ) (ht : t≠0) :
    (p.coeff 32/t^32) • (path p κ t).comp (C t*X+C (-(shift p*t))) =
      p+C (κ*p.coeff 32/t^29)*X^3 := by
  let L := p.coeff 32
  change (L/t^32) • _ = p+C (κ*L/t^29)*X^3
  have hL : L≠0 := lc
  have inner : C t*X+C (-(shift p*t))+C (shift p*t) = C t*X := by simp
  rw [smul_eq_C_mul]
  simp only [path,add_comp,sum_comp,mul_comp,pow_comp,C_comp,X_comp,inner]
  rw [mul_add,Finset.mul_sum]
  have term (i : ℕ) (hi : i∈Finset.range 33) :
      C (L/t^32)*(C (p.coeff i / p.coeff 32*t^(32-i))*(C t*X)^i) = C (p.coeff i)*X^i := by
    have ex : 32-i+i=32 := by have := Finset.mem_range.mp hi; omega
    have poweq : t^(32-i)*t^i=t^32 := by rw [← pow_add,ex]
    have id : (L/t^32)*(p.coeff i/L*t^(32-i))*t^i=p.coeff i := by
      field_simp; linear_combination p.coeff i*poweq
    rw [mul_pow,← map_pow]
    calc _ = C ((L/t^32)*(p.coeff i/L*t^(32-i))*t^i)*X^i := by simp only [map_mul]; ring
         _ = _ := by rw [id]
  rw [Finset.sum_congr rfl term,← p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree<33)]
  congr 1
  have id : (L/t^32)*κ*t^3=κ*L/t^29 := by field_simp
  rw [mul_pow,← map_pow,←id]
  simp only [map_mul]; ring

private theorem small_odd_root (δ r : ℝ) (hd : 0<δ) (hr : |r|<δ^29) :
    ∃ t : ℝ, |t|<δ ∧ t^29=r := by
  have h := intermediate_value_Ioo (a:=-δ) (b:=δ) (f:=fun t : ℝ => t^29)
    (by linarith) (continuous_id.pow 29).continuousOn
  have inside : r ∈ Set.Ioo ((-δ)^29) (δ^29) := by
    have ⟨lo,hi⟩ := abs_lt.mp hr
    exact ⟨by simpa only [show (-δ)^29 = -(δ^29) by ring] using lo,hi⟩
  obtain ⟨t,ht,eq⟩ := h inside
  exact ⟨t,abs_lt.mpr ht,eq⟩

/-- From one local hypothesis at X^32 + κ X³, both unbounded directions
of each real cubic-coefficient line consist of actual six-product outputs.
No normalization assumption is made on the fixed leading coefficient. -/
theorem large_additive_cubic_of_local {κ : ℝ} (hk : κ≠0) (loc : LocalCover κ {q | AtMostSix q})
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → AtMostSix (p+C b*X^3) := by
  obtain ⟨U,near,cover⟩ := loc
  have h0 : lowerCoeffs (path p κ 0)=lowerCoeffs (anchor κ) := by rw [at_zero p lc κ]
  have small := (path_cont p κ).continuousAt (x:=0)
  have event : ∀ᶠ t : ℝ in 𝓝 0, lowerCoeffs (path p κ t)∈U :=
    small.preimage_mem_nhds (h0 ▸ near)
  obtain ⟨δ,hd,ball⟩ := Metric.mem_nhds_iff.mp event
  let A := κ*p.coeff 32
  have ha : A≠0 := mul_ne_zero hk lc
  let N := |A| / δ^29
  have hn : 0<N := div_pos (abs_pos.mpr ha) (pow_pos hd _)
  refine ⟨N,hn,?_⟩
  intro b hb
  have hba : 0 < |b| := hn.trans hb
  have bne := abs_pos.mp hba
  have ratio : |A/b| < δ^29 := by
    rw [abs_div,div_lt_iff₀ hba]
    have h := (div_lt_iff₀ (pow_pos hd 29)).mp hb
    simpa only [mul_comm] using h
  obtain ⟨t,ht,e⟩ := small_odd_root δ (A/b) hd ratio
  have nt : t≠0 := by intro z; subst t; exact (div_ne_zero ha bne) (by simpa using e.symm)
  have hval : A/t^29=b := by rw [e]; field_simp
  obtain ⟨bound,mon,center⟩ := path_normal p lc κ t
  obtain ⟨n,hn,prog⟩ := cover _ bound mon center (ball (by simpa [Metric.mem_ball,Real.dist_eq] using ht))
  have found := (affine_input prog t (-(shift p*t))).scaleOutput (p.coeff 32/t^32)
  rw [undo p hp lc κ t nt] at found
  change κ*p.coeff 32/t^29=b at hval
  rw [hval] at found
  exact ⟨n,hn,found⟩

/-- Replace exactly the cubic coefficient of the given polynomial. -/
def withCubic (p : ℝ[X]) (b : ℝ) : ℝ[X] := p+C (b-p.coeff 3)*X^3

theorem withCubic_coeff (p : ℝ[X]) (b : ℝ) (i : ℕ) :
    (withCubic p b).coeff i = if i=3 then b else p.coeff i := by
  simp only [withCubic,coeff_add,coeff_C_mul_X_pow]
  by_cases eq : i=3 <;> simp [eq]

theorem large_cubic_of_local {κ : ℝ} (hk : κ≠0) (loc : LocalCover κ {q | AtMostSix q})
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → AtMostSix (withCubic p b) := by
  obtain ⟨M,hm,allB⟩ := large_additive_cubic_of_local hk loc p hp lc
  refine ⟨M+|p.coeff 3|,by positivity,?_⟩
  intro b hb
  apply allB
  have tri : |b| ≤ |b-p.coeff 3|+|p.coeff 3| := by
    simpa only [sub_add_cancel] using abs_add_le (b-p.coeff 3) (p.coeff 3)
  linarith

/-- A neighborhood certificate for any of the three actual degree-32 wire
schedules supplies the local hypothesis. The threshold depends on the
other fixed coefficients; either sign of the leading coefficient is allowed. -/
theorem large_cubic_of_local_chart (s : Rank32.Shape) {κ : ℝ} (hk : κ≠0)
    (loc : LocalCover κ (Set.range (fun z : Fin 35→ℝ => Rank32.wire s (fun i=>C (z i)) X)))
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → AtMostSix (withCubic p b) := by
  apply large_cubic_of_local hk _ p hp lc
  obtain ⟨U,hu,cover⟩ := loc
  refine ⟨U,hu,?_⟩
  intro q bound mon center near
  obtain ⟨z,rfl⟩ := cover q bound mon center near
  exact ⟨6,le_rfl,Rank32.wire_computes s z⟩

/-- The full ambient coefficient-cube interface for a local certificate.
The bound excludes the cubic and leading coefficients from the constraints
on A. A may in particular be taken as the maximum of 1 and the 31
remaining lower coefficient ratios. -/
theorem large_cubic_bound_of_cube {κ ε : ℝ} (hk : κ≠0) (hε : 0<ε)
    (cube : ∀ q : ℝ[X], q.natDegree≤32 →
      (∀ i : Fin 33, |(anchor κ).coeff i-q.coeff i| ≤ ε) → Computes (inputs ℝ) 6 q)
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0)
    (A : ℝ) (hA : 1≤A)
    (major : ∀ i : Fin 32, i.val≠3 → |p.coeff i/p.coeff 32| ≤ ε*A)
    (b : ℝ) (hb : |κ*p.coeff 32| * A^29 < |b|) :
    Computes (inputs ℝ) 6 (withCubic p b) := by
  let L := p.coeff 32
  have nz : κ*L≠0 := mul_ne_zero hk lc
  have pa : 0<A := by linarith
  have p29 : 0<A^29 := pow_pos pa _
  have bpos : 0 < |b| := (mul_pos (abs_pos.mpr nz) p29).trans hb
  have bn := abs_pos.mp bpos
  have ratio : |(κ*L)/b| < (1/A)^29 := by
    rw [abs_div,div_pow,one_pow,div_lt_div_iff₀ bpos p29]
    simpa only [one_mul] using hb
  obtain ⟨t,ht,pt⟩ := small_odd_root (1/A) ((κ*L)/b) (one_div_pos.mpr pa) ratio
  have nt : t≠0 := by intro z; subst t; exact (div_ne_zero nz bn) (by simpa using pt.symm)
  have t1 : |t| ≤ 1 := ht.le.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hA |>.trans (by norm_num))
  let P := withCubic p b
  let q := (t^32/L) • P.comp (C t⁻¹*X)
  have coeff (i : ℕ) : q.coeff i=(t^32/L)*(P.coeff i*t⁻¹^i) := by simp [q,coeff_smul]
  have norm (i : ℕ) (h : i≤32) : q.coeff i=P.coeff i/L*t^(32-i) := by
    rw [coeff,inv_pow]
    have poweq : t^(32-i)*t^i=t^32 := by rw [←pow_add,Nat.sub_add_cancel h]
    rw [←poweq]; field_simp
  have localProgram : Computes (inputs ℝ) 6 q := by
    apply cube
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [coeff,show P.coeff i=p.coeff i by simp only [P,withCubic_coeff,if_neg (by omega : i≠3)],
        coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi),zero_mul,mul_zero]
    · intro i
      have le : i.val≤32 := by omega
      rw [norm i le]
      by_cases top : i.val=32
      · simp [anchor,top,P,withCubic_coeff,L,lc,coeff_X_pow,hε.le]
      by_cases cubic : i.val=3
      · have id : b/L*t^29=κ := by rw [pt]; field_simp [show L≠0 from lc,bn]
        simpa [anchor,cubic,P,withCubic_coeff,coeff_X_pow,coeff_C_mul_X_pow,id] using hε.le
      have positive : 1≤32-i.val := by omega
      have power : |t| ^ (32-i.val)≤|t| := by
        simpa only [pow_one] using (pow_le_pow_of_le_one (abs_nonneg t) t1 (m:=1) (n:=32-i.val) positive)
      have small : (ε*A)* |t| ≤ ε := by
        have h := (lt_div_iff₀ pa).mp ht
        calc ε*A* |t| = ε*(|t| * A) := by ring
             _ ≤ ε*1 := mul_le_mul_of_nonneg_left h.le hε.le
             _ = _ := mul_one _
      have zero : (anchor κ).coeff i=0 := by
        simp only [anchor,coeff_add,coeff_C_mul_X_pow,coeff_X_pow,if_neg top,if_neg cubic,add_zero]
      rw [zero,zero_sub,abs_neg,abs_mul,abs_pow]
      have hi : i.val < 32 := by omega
      change |(withCubic p b).coeff i/L| * |t| ^ (32-i.val)≤ε
      rw [withCubic_coeff,if_neg cubic]
      exact ((mul_le_mul (major ⟨i.val,hi⟩ cubic) power (pow_nonneg (abs_nonneg _) _) (mul_nonneg hε.le pa.le))).trans small
  have result := (localProgram.rescaleInput t).scaleOutput (L/t^32)
  have recover : (L/t^32) • q.comp (C t*X)=P := by
    ext i
    simp only [coeff_smul,smul_eq_mul,comp_C_mul_X_coeff,coeff,inv_pow]
    field_simp [L,lc]
  rw [recover] at result; exact result

/-- A concrete threshold computed solely from the fixed coefficients.
The degree-three coordinate is omitted from the finite maximum. -/
def scaleFor (p : ℝ[X]) (ε : ℝ) : ℝ :=
  max 1 (Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 32 => if i.val=3 then 0 else |p.coeff i/p.coeff 32| / ε))

theorem large_cubic_explicit {κ ε : ℝ} (hk : κ≠0) (hε : 0<ε)
    (cube : ∀ q : ℝ[X], q.natDegree≤32 →
      (∀ i : Fin 33, |(anchor κ).coeff i-q.coeff i| ≤ ε) → Computes (inputs ℝ) 6 q)
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0)
    (b : ℝ) (hb : |κ*p.coeff 32| * (scaleFor p ε)^29 < |b|) :
    Computes (inputs ℝ) 6 (withCubic p b) := by
  apply large_cubic_bound_of_cube hk hε cube p hp lc (scaleFor p ε) (le_max_left ..) _ b hb
  intro i hi
  let f (j : Fin 32) := if j.val=3 then (0:ℝ) else |p.coeff j/p.coeff 32| / ε
  have upper : f i ≤ Finset.univ.sup' Finset.univ_nonempty f := Finset.le_sup' _ (Finset.mem_univ i)
  apply (div_le_iff₀' hε).mp
  exact (by simpa only [f,if_neg hi] using upper.trans (le_max_right 1 _))

#print axioms large_cubic_explicit
#print axioms large_cubic_bound_of_cube
#print axioms large_cubic_of_local
#print axioms large_cubic_of_local_chart
end
end MultiplicationBudget.CubicTail

namespace MultiplicationBudget
open Polynomial
noncomputable section

/-- Cubic coefficient of the certified local target. -/
def certifiedCubic : ℝ := -(788978928213 : ℝ)/70368744177664
/-- Uniform coefficient radius of the local cube. -/
def certifiedRadius : ℝ := (1:ℝ)/2^26

/-- A computable sufficient threshold from the certified full coefficient cube. -/
def cubicTailThreshold (p : ℝ[X]) : ℝ :=
  |certifiedCubic*p.coeff 32| * (CubicTail.scaleFor p certifiedRadius)^29

/-- Unconditional exact six-product coverage beyond the displayed threshold. -/
theorem six_products_large_cubic_explicit
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0)
    (b : ℝ) (hb : cubicTailThreshold p < |b|) : Computes (inputs ℝ) 6 (CubicTail.withCubic p b) := by
  apply CubicTail.large_cubic_explicit (κ:=certifiedCubic) (ε:=certifiedRadius)
    (by norm_num [certifiedCubic]) (by norm_num [certifiedRadius]) _ p hp lc b hb
  exact six_products_near_cubic

/-- On each degree-32 line obtained by varying only the cubic coefficient,
both sufficiently distant rays consist of actual outputs. -/
theorem six_products_large_cubic
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → Computes (inputs ℝ) 6 (CubicTail.withCubic p b) := by
  refine ⟨cubicTailThreshold p,?_,six_products_large_cubic_explicit p hp lc⟩
  have k : certifiedCubic≠0 := by norm_num [certifiedCubic]
  have a : 1≤CubicTail.scaleFor p certifiedRadius := le_max_left ..
  exact mul_pos (abs_pos.mpr (mul_ne_zero k lc)) (pow_pos (by linarith) 29)

/-- Every assignment of all noncubic coefficients with a nonzero leading
term occurs in exactly-degree-32 programs on both cubic tails. -/
theorem six_products_match_non_cubic_coefficients (v : Fin 33→ℝ) (lead : v (Fin.last 32)≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → ∃ q : ℝ[X],
      q.natDegree=32 ∧ Computes (inputs ℝ) 6 q ∧
      ∀ i : Fin 33, q.coeff i = if i.val=3 then b else v i := by
  let p : ℝ[X] := ∑ j : Fin 33, C (v j)*X^j.val
  have entries (i : Fin 33) : p.coeff i=v i := by
    simp only [p,finset_sum_coeff,coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne; simp [show i.val≠j.val from fun h=>ne (Fin.ext h.symm)]
    · simp
  have hp : p.natDegree≤32 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [p,finset_sum_coeff,coeff_C_mul_X_pow]
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (by omega : i≠j.val)
  have lc : p.coeff 32≠0 := (entries (Fin.last 32)) ▸ lead
  obtain ⟨N,hn,tail⟩ := six_products_large_cubic p hp lc
  refine ⟨N,hn,fun b hb => ⟨CubicTail.withCubic p b,?_,tail b hb,?_⟩⟩
  · apply Nat.le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [CubicTail.withCubic_coeff,if_neg (by omega : i≠3),coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)]
    · apply le_natDegree_of_ne_zero
      simpa only [CubicTail.withCubic_coeff,if_neg (by decide : (32:ℕ)≠3)] using lc
  · intro i; rw [CubicTail.withCubic_coeff,entries]

#print axioms six_products_match_non_cubic_coefficients
#print axioms six_products_large_cubic_explicit
#print axioms six_products_large_cubic
end
end MultiplicationBudget


-- Source MatrixCertificates.Taylor32Result

namespace MultiplicationBudget.Taylor32
open Polynomial

theorem normalized_six : Computes (inputs ℝ) 6 normalized :=
  covers normalized normalized_degree normalized_near

theorem six_products : Computes (inputs ℝ) 6 expPoly := by
  let a : ℝ := 1/24
  let b : ℝ := 24^32 / (Nat.factorial 32 : ℝ)
  have inverse : (C 24 * X - 1 : ℝ[X]).comp (C a*X+C a) = X := by
    simp only [sub_comp,mul_comp,C_comp,X_comp,one_comp,mul_add,← mul_assoc,← C_mul]
    norm_num [a]
  have undo : b • normalized.comp (C a*X+C a) = expPoly := by
    simp only [normalized,smul_eq_C_mul,mul_comp,C_comp,comp_assoc,inverse,comp_X,
      ← mul_assoc,← C_mul]
    norm_num [b]
  exact undo ▸ (MultiplicationBudget.CubicTail.affine_input normalized_six a a).scaleOutput b

end MultiplicationBudget.Taylor32

#print axioms MultiplicationBudget.Taylor32.six_products


-- Source MatrixCertificates.Taylor32Root

namespace MultiplicationBudget.Taylor32
open Polynomial Degree30
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def rootRat : List ℚ := [(-168607107156363890485 / 4038858263648368852992),(-877746020838175741 / 15776790092376440832),(-1632568546521545 / 32462531054272512),(-98963895857695 / 4565043429507072),(89822675013445 / 3043362286338048),(6393326509 / 65229815808),(1388725983625 / 7925422620672),(1728377999 / 6879707136),(17440472435 / 55037657088),(52387613 / 143327232),(9408097 / 23887872),(50003 / 124416),(32767 / 82944),(155 / 432),(31 / 72),0,1]
private def castList (l : List ℚ) := l.map ((↑) : ℚ → ℝ)
private theorem cast_add (a b : List ℚ) : castList (padd a b) = padd (castList a) (castList b) := by
  induction a generalizing b with
  | nil => simp [castList,padd]
  | cons v l ih => cases b with
    | nil => simp [castList,padd]
    | cons w u => simp only [padd,castList,List.map_cons,Rat.cast_add]; exact congrArg _ (ih u)
private theorem cast_scale (v : ℚ) (l : List ℚ) : castList (pscale v l) = pscale (v:ℝ) (castList l) := by
  simp [castList,pscale,List.map_map,Function.comp_def]
private theorem cast_mul (a b : List ℚ) : castList (pmul a b) = pmul (castList a) (castList b) := by
  induction a with
  | nil => simp [castList,pmul]
  | cons v l ih =>
    rw [pmul,cast_add,cast_scale]
    have h0 : castList (0 :: pmul l b) = (0:ℝ) :: castList (pmul l b) := by simp [castList]
    have hc : castList (v::l) = (v:ℝ) :: castList l := rfl
    rw [hc,pmul,h0,ih]
private theorem cast_idx (l : List ℚ) (i : ℕ) :
    (castList l)[i]?.getD 0 = ((l[i]?.getD 0 : ℚ):ℝ) := by
  induction l generalizing i with
  | nil => simp [castList]
  | cons v l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private def candidateRoot := readPoly (castList rootRat)
private def squareRat := pmul rootRat rootRat
private theorem square_coeff (i : ℕ) :
    (candidateRoot^2).coeff i = ((squareRat[i]?.getD 0 : ℚ):ℝ) := by
  rw [candidateRoot,pow_two,←read_mul,←cast_mul,read_coeff,cast_idx]; rfl
private theorem root_at16 : candidateRoot.coeff 16 = 1 := by
  rw [candidateRoot,read_coeff,cast_idx]
  exact_mod_cast (by decide +kernel : rootRat[16]?.getD 0 = 1)
private theorem high_match : ∀ i : Fin 33, 16 ≤ i.val → coeffQ i.val = squareRat[i.val]?.getD 0 := by decide +kernel
private theorem mismatch : coeffQ 15 ≠ squareRat[15]?.getD 0 := by decide +kernel

/-- The normalized Taylor polynomial has a nonzero degree-fifteen error
after the unique choice of its monic polynomial square root at infinity. -/
theorem no_square_error_le_fourteen (s : ℝ[X]) (hm : s.Monic) (hd : s.natDegree=16) :
    ¬ (normalized-s^2).natDegree ≤ 14 := by
  have hb : (normalized-candidateRoot^2).natDegree ≤ 15 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_sub,square_coeff]
    by_cases h : k < 33
    · rw [normalized_coeff, high_match ⟨k,h⟩ (show 16 ≤ k from hk),sub_self]
    · have hk' : normalized.natDegree < k := lt_of_le_of_lt normalized_degree (by omega)
      have hlen : squareRat.length = 33 := by decide +kernel
      rw [coeff_eq_zero_of_natDegree_lt hk', List.getElem?_eq_none (by omega : squareRat.length ≤ k)]
      simp
  intro he
  by_cases h : s=candidateRoot
  · rw [h] at he
    have hh := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt he (by decide : 14<15))
    rw [coeff_sub,normalized_coeff,square_coeff,sub_eq_zero] at hh
    exact mismatch (by exact_mod_cast hh)
  · have hs : s.coeff 16 = 1 := by rw [←hd]; exact hm.coeff_natDegree
    have nz : (s+candidateRoot).coeff 16 ≠ 0 := by rw [coeff_add,hs,root_at16]; norm_num
    have nzp : s+candidateRoot≠0 := by intro eq; exact nz (by rw [eq,coeff_zero])
    have l := le_natDegree_of_ne_zero nz
    have upper : ((s-candidateRoot)*(s+candidateRoot)).natDegree ≤ 15 := by
      rw [show (s-candidateRoot)*(s+candidateRoot)=(normalized-candidateRoot^2)-(normalized-s^2) by ring]
      exact (natDegree_sub_le ..).trans (max_le hb (he.trans (by decide)))
    rw [natDegree_mul (sub_ne_zero.mpr h) nzp] at upper
    omega

#print axioms no_square_error_le_fourteen
end
end MultiplicationBudget.Taylor32


-- Source MatrixCertificates.MultiplicationPivotCount

/-! The degrees and real scalar counts of normalized factor templates.
Expansion of the finite set of six-gate strictly growing paths is checked
inside the kernel; there is no table of exceptional paths to trust. -/
namespace MultiplicationBudget.PivotCount

structure Step where
  i : ℕ
  j : ℕ
  deriving DecidableEq

def deg (ds : List ℕ) (s : Step) :=
  ds[s.i]?.getD 0 + ds[s.j]?.getD 0

def cost (s : Step) := (s.i-1) + (s.j-1)

def admissible (ds : List ℕ) (s : Step) : Prop :=
  0 < s.i ∧ s.i≤s.j ∧ s.j < ds.length ∧ ds.getLast?.getD 0 < deg ds s

/-- A normalization parameter is attached to each nonconstant lower generator
in each factor; the last generator has coefficient one in that factor. -/
inductive Grows : ℕ → List ℕ → ℕ → List ℕ → ℕ → Prop where
  | stop (ds : List ℕ) (c : ℕ) : Grows 0 ds c ds c
  | step {n ds c out k} (s : Step) (allowed : admissible ds s)
      (rest : Grows n (ds ++ [deg ds s]) (c+cost s) out k) :
      Grows (n+1) ds c out k

def check : ℕ → List ℕ → ℕ → Bool
  | 0, ds, c => decide (32 < ds.getLast?.getD 0 → c+ds.length < ds.getLast?.getD 0 + 1)
  | n+1, ds, c =>
    (List.range ds.length).all fun i =>
    (List.range ds.length).all fun j =>
      let s : Step := ⟨i,j⟩
      if 0 < i ∧ i ≤ j ∧ ds.getLast?.getD 0 < deg ds s then
        check n (ds ++ [deg ds s]) (c+cost s) else true

theorem sound {n ds c out k} (prog : Grows n ds c out k) (hc : check n ds c = true) :
    32 < out.getLast?.getD 0 → k+out.length < out.getLast?.getD 0+1 := by
  induction prog with
  | stop ds c => exact of_decide_eq_true hc
  | @step n ds c out k s allowed rest ih =>
    obtain ⟨hi,hij,hj,hd⟩ := allowed
    rw [check,List.all_eq_true] at hc
    have h := hc s.i (List.mem_range.mpr (lt_of_le_of_lt hij hj))
    rw [List.all_eq_true] at h
    have hh := h s.j (List.mem_range.mpr hj)
    cases s
    simp only [hi,hij,hd, and_self, if_true] at hh
    exact ih hh

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem six_parameter_bound {out : List ℕ} {k : ℕ}
    (h : Grows 6 [0,1] 0 out k) (high : 32 < out.getLast?.getD 0) :
    k+out.length < out.getLast?.getD 0+1 :=
  sound h (by decide +kernel) high

end MultiplicationBudget.PivotCount


-- Source MatrixCertificates.MultiplicationNormalizedFactors

/-! A normalization which preserves every available polynomial. Generators are
stored newest first, with the free scalar generator kept implicit. -/
namespace MultiplicationBudget.Normal
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def spanList : List K[X] → Space K
  | [] => Submodule.span K {1}
  | b::bs => spanList bs ⊔ Submodule.span K {b}

def linearPart {A : Type*} [CommRing A] : List A[X] → List A → A[X]
  | b::bs, c::cs => c • b + linearPart bs cs
  | _, _ => 0

def factor {A : Type*} [CommRing A] (bs : List A[X]) (i : ℕ) (cs : List A) : A[X] :=
  match bs.drop (bs.length-i) with
  | [] => 1
  | b::tail => b + linearPart tail cs

theorem tail_le (b : K[X]) (bs : List K[X]) : spanList bs ≤ spanList (b::bs) := le_sup_left

theorem head_mem (b : K[X]) (bs : List K[X]) : b ∈ spanList (b::bs) :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

theorem one_mem (bs : List K[X]) : (1:K[X]) ∈ spanList bs := by
  induction bs with
  | nil => exact Submodule.subset_span (Set.mem_singleton _)
  | cons b bs ih => exact tail_le b bs ih

theorem c_mem (bs : List K[X]) (a : K) : C a ∈ spanList bs := by
  convert (spanList bs).smul_mem a (one_mem bs) using 1
  simp [smul_eq_C_mul]

private theorem split_sup {V : Space K} {b p : K[X]}
    (hp : p ∈ V ⊔ Submodule.span K {b}) :
    ∃ q ∈ V, ∃ c : K, p = c • b + q := by
  obtain ⟨q,hq,w,hw,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨q,hq,c,add_comm ..⟩

theorem repr_linear {bs : List K[X]} {p : K[X]} (h : p ∈ spanList bs) :
    ∃ a : K, ∃ cs : List K, cs.length=bs.length ∧ p=C a+linearPart bs cs := by
  induction bs generalizing p with
  | nil =>
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨c,[],rfl,by simp [smul_eq_C_mul,linearPart]⟩
  | cons b bs ih =>
    obtain ⟨q,hq,c,rfl⟩ := split_sup h
    obtain ⟨a,cs,hl,he⟩ := ih hq
    exact ⟨a,c::cs,by simp [hl],by simp only [linearPart,he]; abel⟩

theorem linearPart_mem (bs : List K[X]) (v : List K) : linearPart bs v ∈ spanList bs := by
  induction bs generalizing v with
  | nil => cases v <;> exact Submodule.zero_mem _
  | cons b bs ih =>
    cases v with
    | nil => exact Submodule.zero_mem _
    | cons c cs =>
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (head_mem b bs)) (tail_le _ _ (ih cs))

theorem factor_top {A : Type*} [CommRing A] (b : A[X]) (bs : List A[X]) (cs : List A) :
    factor (b::bs) (bs.length+1) cs = b+linearPart bs cs := by
  simp [factor]

theorem factor_tail {A : Type*} [CommRing A] (b : A[X]) (bs : List A[X])
    {i : ℕ} (hi : i≤bs.length) (cs : List A) :
    factor (b::bs) i cs = factor bs i cs := by
  unfold factor
  have h : (b::bs).length-i=(bs.length-i)+1 := by simp; omega
  rw [h,List.drop_succ_cons]

theorem factor_mem (bs : List K[X]) (i : ℕ) (hi : i ≤ bs.length) (cs : List K) :
    factor bs i cs ∈ spanList bs := by
  induction bs with
  | nil => simpa [factor] using one_mem ([] : List K[X])
  | cons b bs ih =>
    by_cases eq : i=bs.length+1
    · subst i
      rw [factor_top]
      exact Submodule.add_mem _ (head_mem b bs) (tail_le b bs (linearPart_mem bs cs))
    · have h : i≤bs.length := by simp at hi; omega
      rw [factor_tail _ _ h]
      exact tail_le _ _ (ih h)

/-- After removing a scalar and pulling out a nonzero leading factor,
at most i−1 free scalars remain. This construction permits redundant
generators and the identically-zero factor. -/
theorem repr_factor {bs : List K[X]} {p : K[X]} (h : p ∈ spanList bs) :
    ∃ i ≤ bs.length, ∃ a c : K, ∃ v : List K,
      v.length=i-1 ∧ p=C a+c • factor bs i v := by
  induction bs generalizing p with
  | nil =>
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨0,le_rfl,c,0,[],rfl,by simp [smul_eq_C_mul]⟩
  | cons b bs ih =>
    obtain ⟨q,hq,c,he⟩ := split_sup h
    by_cases hc : c=0
    · subst c
      simp only [zero_smul, zero_add] at he
      obtain ⟨i,hi,a,c,v,hl,hv⟩ := ih hq
      exact ⟨i,by simp; omega,a,c,v,hl,by rw [factor_tail _ _ hi,he,hv]⟩
    · obtain ⟨a,v,hl,hv⟩ := repr_linear ((spanList bs).smul_mem c⁻¹ hq)
      have e := congrArg (fun z : K[X]=>c • z) hv
      simp [smul_smul,hc,smul_add] at e
      refine ⟨bs.length+1,le_rfl,c*a,c,v,by simpa using hl,?_⟩
      rw [factor_top,he,e,smul_add,map_mul]
      simp only [smul_eq_C_mul]
      ring

theorem include_product {bs : List K[X]} {u v : K[X]} {i j : ℕ}
    (hi : i≤bs.length) (hj : j≤bs.length) (a b c d : K) (xs ys : List K)
    (hu : u=C a+b • factor bs i xs) (hv : v=C c+d • factor bs j ys) :
    spanList bs ⊔ Submodule.span K {u*v} ≤
      spanList (factor bs i xs*factor bs j ys :: bs) := by
  let w := factor bs i xs*factor bs j ys
  refine sup_le (tail_le w bs) (Submodule.span_le.mpr ?_)
  rintro _ (rfl : _=u*v)
  let S := spanList (w::bs)
  have h1 : C (a*c) ∈ S := c_mem _ _
  have h2 : (a*d) • factor bs j ys ∈ S := S.smul_mem _ (tail_le w bs (factor_mem bs j hj ys))
  have h3 : (b*c) • factor bs i xs ∈ S := S.smul_mem _ (tail_le w bs (factor_mem bs i hi xs))
  have h4 : (b*d) • w ∈ S := S.smul_mem _ (head_mem w bs)
  convert S.add_mem (S.add_mem (S.add_mem h1 h2) h3) h4 using 1
  dsimp [w]
  rw [hu,hv]
  simp only [smul_eq_C_mul,map_mul]
  ring

theorem inputs_le : inputs K ≤ spanList ([Polynomial.X] : List K[X]) := by
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | h
  · exact one_mem _
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact head_mem Polynomial.X []

end
end MultiplicationBudget.Normal


-- Source MatrixCertificates.MultiplicationUpperDegrees

/-! A newest-first monic echelon basis is compatible with its increasing
list of degrees, written oldest first with an initial zero for the scalar. -/
namespace MultiplicationBudget.Normal
open Polynomial

variable {K : Type*} [Field K]

inductive Compatible : List K[X] → List ℕ → Prop
  | nil : Compatible [] [0]
  | cons {bs ds} (tail : Compatible bs ds) (b : K[X]) (monic : b.Monic)
      (larger : ds.getLast?.getD 0 < b.natDegree) :
      Compatible (b :: bs) (ds ++ [b.natDegree])

theorem compatible_start : Compatible ([Polynomial.X] : List K[X]) [0,1] := by
  simpa using Compatible.cons Compatible.nil (X : K[X]) monic_X (by simp)

namespace Compatible
variable {bs : List K[X]} {ds : List ℕ}

theorem length_eq (h : Compatible bs ds) : ds.length = bs.length+1 := by
  induction h with
  | nil => rfl
  | cons h b hm hg ih => simp [ih]

theorem zero_mem (h : Compatible bs ds) : 0 ∈ ds := by
  induction h with
  | nil => simp
  | cons h b _ _ ih => exact List.mem_append_left _ ih

theorem mem_le_last (h : Compatible bs ds) {k : ℕ} (hk : k ∈ ds) :
    k ≤ ds.getLast?.getD 0 := by
  induction h with
  | nil => simpa using hk
  | cons h b hm hg ih =>
      simp only [List.getLast?_append, List.getLast?_singleton]
      rw [List.mem_append] at hk
      rcases hk with hk|hk
      · exact (ih hk).trans hg.le
      · exact (List.mem_singleton.mp hk).le

theorem lookup_zero (h : Compatible bs ds) : ds[0]?.getD 0 = 0 := by
  induction h with
  | nil => rfl
  | cons h b hm hg ih =>
    rw [List.getElem?_append_left (by rw [h.length_eq]; omega)]
    exact ih

theorem degree_le_last (h : Compatible bs ds) {k : ℕ} (hk : k ∈ ds) :
    k ≤ ds.getLast?.getD 0 := h.mem_le_last hk
theorem lookup_le (h : Compatible bs ds) {i : ℕ} (hi : i ≤ bs.length) :
    ds[i]?.getD 0 ≤ ds.getLast?.getD 0 := by
  have hl : i < ds.length := by rw [h.length_eq]; omega
  rw [List.getElem?_eq_getElem hl, Option.getD_some]
  exact h.mem_le_last (List.getElem_mem hl)

private theorem span_tail_split {p b : K[X]} (hp : p ∈ spanList (b::bs)) :
    ∃ v ∈ spanList bs, ∃ c : K, p = v + c • b := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨v, hv, c, rfl⟩

theorem span_degree_mem (h : Compatible bs ds) {p : K[X]} (hp : p ∈ spanList bs) :
    p.natDegree ∈ ds := by
  induction h generalizing p with
  | nil =>
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hp
    simp [smul_eq_C_mul]
  | cons h b hm hg ih =>
    obtain ⟨v,hv,c,rfl⟩ := span_tail_split hp
    by_cases hc : c = 0
    · simpa [hc] using List.mem_append_left [b.natDegree] (ih hv)
    · have dsb : (c • b).natDegree = b.natDegree := by rw [smul_eq_C_mul,natDegree_C_mul hc]
      have lt : v.natDegree < (c • b).natDegree := by
        rw [dsb]; exact lt_of_le_of_lt (h.mem_le_last (ih hv)) hg
      rw [natDegree_add_eq_right_of_natDegree_lt lt,dsb]; simp

theorem span_degree_le (h : Compatible bs ds) {p : K[X]} (hp : p ∈ spanList bs) :
    p.natDegree ≤ ds.getLast?.getD 0 := h.mem_le_last (h.span_degree_mem hp)

theorem factor_spec (h : Compatible bs ds) {i : ℕ} (hi : i ≤ bs.length) (xs : List K) :
    (factor bs i xs).Monic ∧ (factor bs i xs).natDegree = ds[i]?.getD 0 := by
  induction h generalizing i with
  | nil =>
    obtain rfl : i=0 := by simpa using hi
    simp [factor]
  | @cons bs ds h b hm hg ih =>
    by_cases smaller : i ≤ bs.length
    · rw [factor_tail _ _ smaller, List.getElem?_append_left (by rw [h.length_eq]; omega)]
      exact ih smaller
    · obtain rfl : i = bs.length+1 := by simp at hi; omega
      rw [factor_top, List.getElem?_append_right (by rw [h.length_eq])]
      have lt : (linearPart bs xs).natDegree < b.natDegree :=
        lt_of_le_of_lt (h.span_degree_le (linearPart_mem bs xs)) hg
      exact ⟨hm.add_of_left (degree_lt_degree lt), by simp [natDegree_add_eq_left_of_natDegree_lt lt,h.length_eq]⟩

theorem product_degree (h : Compatible bs ds) {i j : ℕ} (hi : i ≤ bs.length)
    (hj : j ≤ bs.length) (xs ys : List K) :
    (factor bs i xs * factor bs j ys).natDegree = PivotCount.deg ds ⟨i,j⟩ := by
  obtain ⟨hm,hd⟩ := h.factor_spec hi xs
  obtain ⟨hn,he⟩ := h.factor_spec hj ys
  rw [natDegree_mul hm.ne_zero hn.ne_zero,hd,he]; rfl

theorem product_compat (h : Compatible bs ds) {i j : ℕ} (hi : i ≤ bs.length)
    (hj : j ≤ bs.length) (xs ys : List K) (grow : ds.getLast?.getD 0 < PivotCount.deg ds ⟨i,j⟩) :
    Compatible (factor bs i xs * factor bs j ys :: bs) (ds ++ [PivotCount.deg ds ⟨i,j⟩]) := by
  rw [← h.product_degree hi hj xs ys] at grow ⊢
  exact .cons h _ ((h.factor_spec hi xs).1.mul (h.factor_spec hj ys).1) grow

theorem product_span_bound (h : Compatible bs ds) {i j : ℕ} (hi : i ≤ bs.length)
    (hj : j ≤ bs.length) (xs ys : List K) (nongrow : PivotCount.deg ds ⟨i,j⟩ ≤ ds.getLast?.getD 0)
    {p : K[X]} (hp : p ∈ spanList (factor bs i xs * factor bs j ys :: bs)) :
    p.natDegree ≤ ds.getLast?.getD 0 := by
  obtain ⟨v,hv,c,rfl⟩ := span_tail_split hp
  apply (natDegree_add_le ..).trans
  apply max_le (h.span_degree_le hv)
  exact (natDegree_smul_le c _).trans ((h.product_degree hi hj xs ys).le.trans nongrow)

end Compatible

theorem remaining_bound {V : Space K} {n : ℕ} {p : K[X]} (prog : Computes V n p)
    (B : ℕ) (hb : ∀ v ∈ V, v.natDegree ≤ B) : p.natDegree ≤ 2^n*B := by
  induction prog generalizing B with
  | finish hp => simpa using hb _ hp
  | @gate V n p f g hf hg rest ih =>
    have hb' : ∀ v ∈ V ⊔ Submodule.span K {f*g}, v.natDegree ≤ 2*B := by
      intro v hv
      obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
      apply (natDegree_add_le ..).trans
      exact max_le (by have := hb y hy; omega) ((natDegree_smul_le c _).trans
        (natDegree_mul_le.trans (by have := hb f hf; have := hb g hg; omega)))
    simpa only [pow_succ,Nat.mul_assoc] using ih (2*B) hb'

end MultiplicationBudget.Normal


-- Source MatrixCertificates.Taylor32Five

namespace MultiplicationBudget.TaylorLower
open Polynomial
noncomputable section

private abbrev extend (W : Space ℝ) (b : ℝ[X]) := W ⊔ Submodule.span ℝ {b}
private abbrev Bounded (W : Space ℝ) (d : ℕ) := ∀ f ∈ W, f.natDegree ≤ d

private theorem split {W : Space ℝ} {b f : ℝ[X]} (h : f ∈ extend W b) :
    ∃ l ∈ W, ∃ a : ℝ, f = a • b + l := by
  obtain ⟨l, hl, u, hu, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨l, hl, a, add_comm ..⟩

private theorem boundExt {W : Space ℝ} {d : ℕ} {b : ℝ[X]}
    (hw : Bounded W d) (hb : b.natDegree ≤ d) : Bounded (extend W b) d := by
  intro f hf
  obtain ⟨l,hl,a,rfl⟩ := split hf
  exact (natDegree_add_le ..).trans (max_le ((natDegree_smul_le ..).trans hb) (hw l hl))

private theorem doubleGate {W : Space ℝ} {d : ℕ} (hw : Bounded W d) {f g : ℝ[X]}
    (hf : f ∈ W) (hg : g ∈ W) : Bounded (extend W (f*g)) (d+d) :=
  boundExt (fun y hy => (hw y hy).trans (by omega))
    (natDegree_mul_le.trans (add_le_add (hw f hf) (hw g hg)))

private theorem transfer {V W : Space ℝ} {p : ℝ[X]} {n : ℕ} (pr : Computes V n p)
    (h : V ≤ W) : Computes W n p := by
  induction pr generalizing W with
  | finish hp => exact .finish (h hp)
  | gate hf hg _ ih => exact .gate (h hf) (h hg) (ih (sup_le_sup_right h _))

private theorem makeOctic {p : ℝ[X]} {W : Space ℝ} (b4 : Bounded W 4)
    (pr : Computes W 3 p) (hd : p.natDegree=32) :
    ∃ U : Space ℝ, ∃ b : ℝ[X], Bounded U 4 ∧ b.Monic ∧ b.natDegree=8 ∧
      Computes (extend U b) 2 p := by
  cases pr with
  | @gate _ _ _ a b ha hb r =>
    let t := a*b
    have dt : t.natDegree ≤ 8 := natDegree_mul_le.trans (add_le_add (b4 _ ha) (b4 _ hb))
    have d8 : t.natDegree = 8 := by
      by_contra! bad
      have sw : Bounded W 7 := fun f hf => (b4 f hf).trans (by decide)
      have := Normal.remaining_bound r 7 (boundExt sw (by change t.natDegree ≤ 7; omega))
      omega
    have nz : t ≠ 0 := fun h => by simp [h] at d8
    have lc := leadingCoeff_ne_zero.mpr nz
    let u := C t.leadingCoeff⁻¹ * t
    have mon : u.Monic := by
      unfold u Monic
      simp [leadingCoeff_mul,lc]
    have du : u.natDegree = 8 := by simpa [u,natDegree_C_mul (inv_ne_zero lc)] using d8
    refine ⟨W,u,b4,mon,du,transfer r (sup_le le_sup_left (Submodule.span_le.mpr ?_))⟩
    rintro _ (rfl : _ = a*b)
    have hm : u ∈ extend W u := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    have h := (extend W u).smul_mem t.leadingCoeff hm
    change t ∈ extend W u
    have eq : t.leadingCoeff • u = t := by
      rw [smul_eq_C_mul,show u = C t.leadingCoeff⁻¹ * t from rfl,← mul_assoc,←map_mul,mul_inv_cancel₀ lc,map_one,one_mul]
    exact eq ▸ h

private theorem octic {p : ℝ[X]} (pr : Computes (inputs ℝ) 5 p) (hd : p.natDegree=32) :
    ∃ W : Space ℝ, ∃ b : ℝ[X], Bounded W 4 ∧ b.Monic ∧ b.natDegree=8 ∧
      Computes (extend W b) 2 p := by
  have start : Bounded (inputs ℝ) 1 := fun f hf => by
    simpa using Normal.compatible_start.span_degree_le (Normal.inputs_le hf)
  cases pr with
  | gate hf hg r =>
    have b2 := doubleGate start hf hg
    cases r with
    | gate hu hv r =>
      have b4 := doubleGate b2 hu hv
      exact makeOctic b4 r hd

private theorem nextGate {p b : ℝ[X]} {W : Space ℝ} {q d n : ℕ}
    (pr : Computes (extend W b) (n+1) p) (hw : Bounded W q) (db : b.natDegree=d)
    (small : q ≤ d) (full : 2^n*(q+d) < p.natDegree) :
    ∃ l ∈ W, ∃ r ∈ W, Computes (extend (extend W b) ((b+l)*(b+r))) n p := by
  cases pr with
  | @gate _ _ _ f g hf hg pr =>
    have h0 : Bounded (extend W b) d := boundExt (fun y hy => (hw y hy).trans small) db.le
    obtain ⟨l,hl,a,ef⟩ := split hf
    obtain ⟨r,hr,c,eg⟩ := split hg
    have big : q+d < (f*g).natDegree := by
      by_contra! bad
      exact (Nat.not_lt_of_ge (Normal.remaining_bound pr _ (boundExt
        (fun v hv => (h0 v hv).trans (by omega)) bad))) full
    have na : a ≠ 0 := by
      rintro rfl
      simp only [zero_smul,zero_add] at ef
      exact (Nat.not_lt_of_ge (natDegree_mul_le.trans (add_le_add (ef ▸ hw l hl) (h0 g hg)))) big
    have nc : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul,zero_add] at eg
      have t := natDegree_mul_le (p:=f) (q:=g)
      have t' := h0 f hf
      have t'' := hw r hr
      rw [eg] at t big
      omega
    refine ⟨a⁻¹ • l,W.smul_mem _ hl,c⁻¹ • r,W.smul_mem _ hr,transfer pr ?_⟩
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ (rfl : _ = f*g)
    let t := (b+a⁻¹ • l)*(b+c⁻¹ • r)
    have ht : t ∈ extend (extend W b) t := Submodule.mem_sup_right (Submodule.mem_span_singleton_self t)
    have e : f*g = (a*c) • t := by
      have F : f = a • (b+a⁻¹ • l) := by simp [smul_add,smul_smul,na,ef]
      have G : g = c • (b+c⁻¹ • r) := by simp [smul_add,smul_smul,nc,eg]
      rw [F,G]
      simp only [t,smul_eq_C_mul,map_mul]
      ring
    rw [e]
    exact (extend (extend W b) t).smul_mem _ ht


private theorem perturb {b v : ℝ[X]} {d : ℕ} (hm : b.Monic) (hd : b.natDegree = d)
    (hv : v.natDegree < d) : (b+v).Monic ∧ (b+v).natDegree=d := by
  have h : v.natDegree < b.natDegree := hd ▸ hv
  exact ⟨hm.add_of_left (degree_lt_degree h),(natDegree_add_eq_left_of_natDegree_lt h).trans hd⟩

private theorem doubleTop {b l r : ℝ[X]} {d : ℕ} (hm : b.Monic) (hd : b.natDegree=d)
    (pos : 1 < d) (hl : l.natDegree < d-1) (hr : r.natDegree < d-1) :
    ((b+l)*(b+r)).Monic ∧ ((b+l)*(b+r)).natDegree = d+d ∧
    ((b+l)*(b+r)).coeff (d+d-1) = 2*b.coeff (d-1) := by
  obtain ⟨ml,dl⟩ := perturb hm hd (by omega : l.natDegree < d)
  obtain ⟨mr,dr⟩ := perturb hm hd (by omega : r.natDegree < d)
  have dd := natDegree_mul ml.ne_zero mr.ne_zero
  rw [dl,dr] at dd
  have h := ml.nextCoeff_mul mr
  rw [nextCoeff_of_natDegree_pos (by omega),nextCoeff_of_natDegree_pos (by omega),
    nextCoeff_of_natDegree_pos (by omega),dd,dl,dr,coeff_add,coeff_add,
    coeff_eq_zero_of_natDegree_lt hl,coeff_eq_zero_of_natDegree_lt hr] at h
  exact ⟨ml.mul mr,dd,by linarith⟩

private theorem readout {W : Space ℝ} {g p : ℝ[X]} {d : ℕ} (hp : p ∈ extend W g)
    (hm : p.Monic) (hd : p.natDegree=d) (mg : g.Monic) (dg : g.natDegree=d)
    (hw : ∀ v ∈ W, v.natDegree < d) : ∃ z ∈ W, p = g+z := by
  obtain ⟨z,hz,a,e⟩ := split hp
  have h := congrArg (fun f : ℝ[X] => f.coeff d) e
  change p.coeff d = (a • g+z).coeff d at h
  rw [coeff_add,coeff_smul,coeff_eq_zero_of_natDegree_lt (hw z hz),
    ←hd,coeff_natDegree,hm,hd,←dg,coeff_natDegree,mg] at h
  have ha : a=1 := by simpa using h.symm
  exact ⟨z,hz,by simpa [ha] using e⟩

private theorem square15 {h : ℝ[X]} (hb : h.natDegree ≤ 8) (hc : h.coeff 7 = 0) :
    (h^2).coeff 15 = 0 := by
  rw [pow_two,coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have sum := Finset.mem_antidiagonal.mp hij
  rcases ij with ⟨i,j⟩
  change i+j=15 at sum
  change h.coeff i * h.coeff j = 0
  by_cases hi : 8 < i
  · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi),zero_mul]
  by_cases hj : 8 < j
  · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt hj),mul_zero]
  rcases (show i=7 ∨ j=7 by omega) with rfl|rfl <;> simp [hc]

private theorem patch {p m : ℝ[X]} (hm : m.Monic) (hd : m.natDegree=16) (mc : m.coeff 15=0)
    (hb : (p-m^2).natDegree ≤ 16) (hc : (p-m^2).coeff 15=0) :
    ∃ s : ℝ[X], s.Monic ∧ s.natDegree=16 ∧ s.coeff 15=0 ∧ (p-s^2).natDegree ≤ 14 := by
  let k := (p-m^2).coeff 16/2
  let s := m + C k
  obtain ⟨ms,ds⟩ := perturb hm hd (show (C k).natDegree < 16 by simp)
  refine ⟨s,ms,ds,by simp [s,mc],?_⟩
  have em : p-s^2 = (p-m^2) - C (2*k)*m - C (k*k) := by
    simp only [s,map_mul,map_ofNat]
    ring
  rw [em,natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C]
  rw [if_neg (by omega)]
  by_cases h15 : j=15
  · subst j; simp [hc,mc]
  by_cases h16 : j=16
  · subst j
    have m16 : m.coeff 16 = 1 := by rw [←hd,coeff_natDegree,hm]
    simp [k,m16]
    ring
  rw [coeff_eq_zero_of_natDegree_lt (p:=p-m^2) (by omega),
    coeff_eq_zero_of_natDegree_lt (p:=m) (by omega)]
  ring


theorem five_centered_square {p : ℝ[X]} (prog : Computes (inputs ℝ) 5 p)
    (hm : p.Monic) (hd : p.natDegree=32) (hc : p.coeff 31=0) :
    ∃ s : ℝ[X], s.Monic ∧ s.natDegree=16 ∧ s.coeff 15=0 ∧ (p-s^2).natDegree ≤ 14 := by
  obtain ⟨W,b,b4,mb,db,pr⟩ := octic prog hd
  have b8 : Bounded (extend W b) 8 := boundExt (fun v hv => (b4 v hv).trans (by decide)) db.le
  obtain ⟨l,hl,r,hr,pr⟩ := nextGate pr b4 db (by decide) (by rw [hd]; decide)
  let g := (b+l)*(b+r)
  have dl := b4 _ hl
  have dr := b4 _ hr
  obtain ⟨mg,dg',cg'⟩ := doubleTop mb db (by decide) (by omega : l.natDegree<8-1)
    (by omega : r.natDegree<8-1)
  have dg : g.natDegree = 16 := dg'
  have cg : g.coeff 15 = 2*b.coeff 7 := cg'
  obtain ⟨u,hu,v,hv,pr⟩ := nextGate pr b8 dg (by decide) (by rw [hd]; decide)
  let f := (g+u)*(g+v)
  have du := b8 _ hu
  have dv := b8 _ hv
  obtain ⟨mf,df',cf'⟩ := doubleTop mg dg (by decide) (by omega : u.natDegree<16-1)
    (by omega : v.natDegree<16-1)
  have cf : f.coeff 31 = 2*g.coeff 15 := cf'
  have df : f.natDegree = 32 := df'
  have b16 : Bounded (extend (extend W b) g) 16 :=
    boundExt (fun y hy => (b8 y hy).trans (by decide)) dg.le
  have hp : p ∈ extend (extend (extend W b) g) f := by cases pr with | finish hp => exact hp
  obtain ⟨z,hz,ep⟩ := readout hp hm hd mf df (fun y hy => (b16 y hy).trans_lt (by decide))
  have dz := b16 z hz
  have z31 : z.coeff 31=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g15 : g.coeff 15=0 := by rw [ep,coeff_add,z31,cf] at hc; linarith
  have b7 : b.coeff 7=0 := by linarith
  have strip7 (y : ℝ[X]) (hy : y ∈ extend W b) : y.coeff 7=0 := by
    obtain ⟨w,hw,c,rfl⟩ := split hy
    have dw := b4 w hw
    simp [coeff_smul,b7,coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree<7)]
  have z15 : z.coeff 15=0 := by
    obtain ⟨w,hw,c,e⟩ := split hz
    have dw := b8 w hw
    simp [e,coeff_smul,g15,coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree<15)]
  let a := (1/2 : ℝ) • (u+v)
  let h := (1/2 : ℝ) • (u-v)
  have a8 : a ∈ extend W b := (extend W b).smul_mem _ ((extend W b).add_mem hu hv)
  have h8 : h ∈ extend W b := (extend W b).smul_mem _ ((extend W b).sub_mem hu hv)
  have da := b8 a a8
  have dh := b8 h h8
  let m := g+a
  obtain ⟨mm,dm⟩ := perturb mg dg (by omega : a.natDegree<16)
  have m15 : m.coeff 15=0 := by simp [m,g15,coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree<15)]
  have err : p-m^2 = z-h^2 := by
    rw [ep]
    dsimp only [m,a,h,f]
    simp only [smul_eq_C_mul]
    have two : C (1/2 : ℝ) + C (1/2 : ℝ) = 1 := by rw [←map_add]; norm_num
    linear_combination (norm := ring) -(g*(u+v) + (2*C (1/2 : ℝ)+1)*u*v)*two
  apply patch mm dm m15
  · rw [err]
    exact (natDegree_sub_le ..).trans (max_le dz ((natDegree_pow_le ..).trans (by omega)))
  · rw [err,coeff_sub,z15,square15 dh (strip7 h h8),sub_zero]

end
end MultiplicationBudget.TaylorLower
#print axioms MultiplicationBudget.TaylorLower.five_centered_square


-- Source MatrixCertificates.Taylor32Cost

namespace MultiplicationBudget.Taylor32
open Polynomial

private theorem pad_to {V : Space ℝ} {p : ℝ[X]} {m n : ℕ}
    (prog : Computes V m p) (h : m ≤ n) : Computes V n p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using prog
  | succ d ih =>
    exact .gate (f:=(0:ℝ[X])) (g:=0) (Submodule.zero_mem _) (Submodule.zero_mem _)
      (by simpa using ih)

/-- The real degree-32 Taylor polynomial of the exponential has exact cost
six when additions and scalar multiplications of registers are free. -/
theorem exact_cost :
    Computes (inputs ℝ) 6 expPoly ∧
      ∀ n, Computes (inputs ℝ) n expPoly → 6 ≤ n := by
  refine ⟨six_products, ?_⟩
  intro n prog
  by_contra hn
  have h5 : Computes (inputs ℝ) 5 expPoly := pad_to prog (by omega)
  have h : Computes (inputs ℝ) 5 normalized := by
    simpa [normalized, sub_eq_add_neg] using
      ((MultiplicationBudget.CubicTail.affine_input h5 24 (-1)).scaleOutput ((Nat.factorial 32 : ℝ) / 24^32))
  have top : normalized.coeff 32 = 1 := by
    rw [normalized_coeff]
    exact_mod_cast (by decide +kernel : coeffQ 32 = 1)
  have nextCoeff : normalized.coeff 31 = 0 := by
    rw [normalized_coeff]
    exact_mod_cast (by decide +kernel : coeffQ 31 = 0)
  have deg : normalized.natDegree = 32 :=
    le_antisymm normalized_degree (le_natDegree_of_ne_zero (by rw [top]; norm_num))
  have mon : normalized.Monic := by
    change normalized.coeff normalized.natDegree = 1
    rwa [deg]
  obtain ⟨s, sm, sd, _, bound⟩ := TaylorLower.five_centered_square h mon deg nextCoeff
  exact no_square_error_le_fourteen s sm sd bound

#print axioms exact_cost
end MultiplicationBudget.Taylor32

