import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def IsMvpolyPolyWeightedHomogLePred (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem weighted_homog_prop_of_mvpoly_poly_lem_2 {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ) (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem weighted_homog_sum_mem_of_mvpoly_poly_lem_6 {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i)) (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact weighted_homog_prop_of_mvpoly_poly_lem_2 p w (f i) e i n hi' (hf i hi')

theorem poly_weighted_homog_eq_lem (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := weighted_homog_sum_mem_of_mvpoly_poly_lem_6 p (IsMvpolyPolyWeightedHomogLePred p b) (fun i => X (c, i)) (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (IsMvpolyPolyWeightedHomogLePred p b) (c, i) using 1
      simp only [IsMvpolyPolyWeightedHomogLePred]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem witt_weighted_homog_prop_lem (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h_step_hyp_2004 : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at h_step_hyp_2004
  have hA := poly_weighted_homog_eq_lem p b 0 n
  have hB := poly_weighted_homog_eq_lem p b 1 n
  have hAB : IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n)) (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := weighted_homog_prop_of_mvpoly_poly_lem_2 p (IsMvpolyPolyWeightedHomogLePred p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (IsMvpolyPolyWeightedHomogLePred p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n) (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← h_step_hyp_2004]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

theorem witt_subspace_ne_zero_lem_238 : IsWittPrimeSuppEqZeroPred := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have core_arithmetic_eq_lem_15176 : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j core_arithmetic_eq_lem_15176
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := witt_weighted_homog_prop_lem p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • IsMvpolyPolyWeightedHomogLePred p b x) (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [IsMvpolyPolyWeightedHomogLePred, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega

end Arithmetic2.E.WittSubspaceNs908
