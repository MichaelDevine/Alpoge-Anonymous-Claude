import Mathlib.RingTheory.WittVector.Basic

noncomputable section
namespace ExplicitBounds
open MvPolynomial

section

variable (p : ℕ)

private def IsMvpolyPolyWeightedHomogLePred (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

private theorem weighted_homog_sum_mem_of_mvpoly_poly_lem_6 {σ : Type*} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ)
    (e n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n)
    (hf : ∀ i ∈ s, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ s, C ((p : ℤ) ^ i) * f i ^ p ^ (n - i)) (e * p ^ n) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  convert (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((hf i hi).pow (p ^ (n - i))) using 1
  rw [smul_eq_mul, zero_add, mul_left_comm, ← pow_add, Nat.sub_add_cancel (hs i hi)]

private theorem poly_weighted_homog_eq_lem (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := weighted_homog_sum_mem_of_mvpoly_poly_lem_6 p (IsMvpolyPolyWeightedHomogLePred p b) (fun i => X (c, i))
    (if c = b then 1 else 0) n (Finset.range (n + 1))
    (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) fun i _ => by
      convert isWeightedHomogeneous_X ℤ (IsMvpolyPolyWeightedHomogLePred p b) (c, i) using 1
      split_ifs <;> simp [IsMvpolyPolyWeightedHomogLePred, *]
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow]

private theorem witt_weighted_homog_prop_of_prime_lem [Fact p.Prime] (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h_step_hyp_2004 : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n)) (X 0 * X 1 : MvPolynomial _ ℤ) :=
    wittStructureInt_prop p _ n
  have hsum : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  rw [hsum, map_mul, bind₁_X_right, bind₁_X_right, Finset.sum_range_succ, Nat.sub_self, pow_zero,
    pow_one] at h_step_hyp_2004
  have mvpoly_poly_tot_deg_le_lem_206 : IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
      (p ^ n) := by
    convert (poly_weighted_homog_eq_lem p b 0 n).mul
      (poly_weighted_homog_eq_lem p b 1 n) using 1
    fin_cases b <;> simp
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := weighted_homog_sum_mem_of_mvpoly_poly_lem_6 p (IsMvpolyPolyWeightedHomogLePred p b) (WittVector.wittMul p) 1 n
    (Finset.range n) (fun i hi => (Finset.mem_range.mp hi).le)
    fun i hi => by simpa using ih i (Finset.mem_range.mp hi)
  rw [one_mul] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have htop : IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b)
      (C ((p : ℤ) ^ n) * WittVector.wittMul p n) (p ^ n) := by
    rw [← mem_weightedHomogeneousSubmodule] at mvpoly_poly_tot_deg_le_lem_206 polynomial_rings_le_of_mvpoly_poly_lem_152 ⊢
    rw [eq_sub_of_add_eq' h_step_hyp_2004]
    exact Submodule.sub_mem _ mvpoly_poly_tot_deg_le_lem_206 polynomial_rings_le_of_mvpoly_poly_lem_152
  intro m hm
  apply htop
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

theorem sum_eq_zero_of_witt_prime_lem (p : ℕ) [Fact p.Prime] (j : ℕ) {a : Fin 2 × ℕ →₀ ℕ}
    (ha : a ∈ (WittVector.wittMul p j).support) (b : Fin 2) :
    (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0 := by
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := fun x hx => by
    have core_arithmetic_eq_lem_15176 : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars_iff_mem_support x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    exact Finset.mem_range.mp
      (Finset.mem_product.mp (wittStructureInt_vars p (X 0 * X 1) j core_arithmetic_eq_lem_15176)).2
  refine ⟨?_, fun i hi => by_contra fun h => by have := hsupp (b, i) h; omega⟩
  have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
    Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
  rw [← witt_weighted_homog_prop_of_prime_lem p b j (mem_support_iff.mp ha), Finsupp.weight_apply,
    Finsupp.sum_of_support_subset a hsub (fun x c => c • IsMvpolyPolyWeightedHomogLePred p b x) fun _ _ => zero_smul _ _,
    Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases b <;> simp [IsMvpolyPolyWeightedHomogLePred]

end ExplicitBounds
