module
public import Proofs.PolynomialRings.CoreArithmeticNs758MvpolyPolyIdeal
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart19
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct

private lemma polynomial_rings_prop_of_surj_lem_2 {B T S σ : Type} [CommRing B] [CommRing T] [CommRing S]
    [Algebra B T] [Algebra B S] (x : σ → S) (hx : Function.Surjective (aeval (R := B) x)) :
    RingHom.ker (aeval (R := T) fun a => (1 : T) ⊗ₜ[B] x a) =
      (RingHom.ker (aeval (R := B) x)).map (MvPolynomial.map (algebraMap B T)) := by
  set e := algebraTensorAlgEquiv (σ := σ) B T
  have hcomp : (aeval (R := T) fun a => (1 : T) ⊗ₜ[B] x a).toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id B T) (aeval (R := B) x)).toRingHom.comp
        e.symm.toAlgHom.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun t => ?_) fun a => ?_
    · have : e.symm (C t) = t ⊗ₜ[B] 1 := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        rfl
      simp [this, Algebra.TensorProduct.algebraMap_apply]
    · simp [e]
  have mvpoly_poly_coeff_eq_lem_106 : (e.toRingEquiv : T ⊗[B] MvPolynomial σ B →+* MvPolynomial σ T).comp
      (Algebra.TensorProduct.includeRight (R := B) (A := T)).toRingHom =
        MvPolynomial.map (algebraMap B T) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun a => ?_
    · simp [e, Algebra.smul_def]
    · simp [e]
  have det_exists_lem_30 : RingHom.ker (aeval (R := T) fun a => (1 : T) ⊗ₜ[B] x a) =
      (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id B T) (aeval (R := B) x))).comap
        e.toRingEquiv.symm := by
    ext p
    simp only [RingHom.mem_ker, Ideal.mem_comap]
    exact Eq.congr_left (DFunLike.congr_fun hcomp p)
  rw [det_exists_lem_30, Algebra.TensorProduct.lTensor_ker _ hx, Ideal.comap_symm]
  change Ideal.map (e.toRingEquiv : T ⊗[B] MvPolynomial σ B →+* MvPolynomial σ T)
    (Ideal.map (Algebra.TensorProduct.includeRight (R := B) (A := T)).toRingHom _) = _
  rw [Ideal.map_map, mvpoly_poly_coeff_eq_lem_106]

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private lemma surj_prop_lem_6 (y : ι → K) (c : ι) :
    Function.Surjective (aeval (R := B) (mvpolyPolyDef_1100 (B := B) y c)) := by
  intro z
  have hz : (z : K) ∈ (aeval (R := B) fun a => y a / y c).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact z.2
  obtain ⟨G, hG⟩ := hz
  refine ⟨G, Subtype.ext ?_⟩
  rw [← hG, ← Subalgebra.coe_val, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_130 (y : ι → K) (c : ι) (G : MvPolynomial ι B) :
    ((aeval (mvpolyPolyDef_1100 (B := B) y c) G : artin_galois_eq_lem_7100 B y c) : K) =
      ∑ i ∈ Finset.range (G.totalDegree + 1), (y c)⁻¹ ^ i * aeval y (homogeneousComponent i G) := by
  conv_lhs => rw [← sum_homogeneousComponent G]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun i _ =>
    matrix_linear_prop_of_mvpoly_poly_lem_74 c (homogeneousComponent_isHomogeneous i G)

private lemma polynomial_rings_prop_lem_580 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : IsMvpolyPolyIdealEqZeroPred10 B y)
    (c : ι) : RingHom.ker (aeval (R := B) (mvpolyPolyDef_1100 (B := B) y c)) =
      primePrimeDef B y ⊔ Ideal.span {X c - 1} := by
  apply le_antisymm
  · intro G hG
    rw [RingHom.mem_ker] at hG
    set D := G.totalDegree
    set H := ∑ i ∈ Finset.range (D + 1), X c ^ (D - i) * homogeneousComponent i G
    have hH : H ∈ primePrimeDef B y := by
      rw [RingHom.mem_ker, map_sum]
      have h0 := congrArg Subtype.val hG
      rw [polynomial_rings_prop_of_mvpoly_poly_lem_130, ZeroMemClass.coe_zero] at h0
      calc ∑ i ∈ Finset.range (D + 1), aeval y (X c ^ (D - i) * homogeneousComponent i G)
          = y c ^ D * ∑ i ∈ Finset.range (D + 1),
              (y c)⁻¹ ^ i * aeval y (homogeneousComponent i G) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [map_mul, map_pow, aeval_X, ← mul_assoc]
            congr 1
            rw [← pow_sub_mul_pow (y c) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), inv_pow,
              mul_inv_cancel_right₀ (pow_ne_zero i (hy c))]
        _ = 0 := by rw [h0, mul_zero]
    have hGH : G - H ∈ Ideal.span {X c - 1} := by
      have hsum : G - H =
          ∑ i ∈ Finset.range (D + 1), (1 - X c ^ (D - i)) * homogeneousComponent i G := by
        simp only [H, D, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
      rw [Ideal.mem_span_singleton, hsum]
      refine Finset.dvd_sum fun i _ => ?_
      refine Dvd.dvd.mul_right ?_ _
      simpa [one_pow] using (sub_dvd_pow_sub_pow (X c : MvPolynomial ι B) 1 (D - i)).neg_right
    simpa using Ideal.add_mem _ (Ideal.mem_sup_left hH) (Ideal.mem_sup_right hGH)
  · refine sup_le (fun G hG => ?_) ?_
    · rw [RingHom.mem_ker] at hG ⊢
      refine Subtype.ext ?_
      rw [polynomial_rings_prop_of_mvpoly_poly_lem_130, ZeroMemClass.coe_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [hg G hG i, mul_zero]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      refine Subtype.ext ?_
      simp [mvpolyPolyDef_1100, div_self (hy c)]

theorem polynomial_rings_eq_lem_7160 : IsPolynomialRingsNeZeroPred14 := by
  intro B K ι T _ _ _ _ _ y c hy hg
  rw [show (fun a => (1 : T) ⊗ₜ[B] (⟨_, submodule_abs_mem_lem_46 y a c⟩ : artin_galois_eq_lem_7100 B y c)) =
      fun a => (1 : T) ⊗ₜ[B] mvpolyPolyDef_1100 (B := B) y c a from rfl,
    polynomial_rings_prop_of_surj_lem_2 _ (surj_prop_lem_6 y c), polynomial_rings_prop_lem_580 hy hg,
    Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  simp

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
