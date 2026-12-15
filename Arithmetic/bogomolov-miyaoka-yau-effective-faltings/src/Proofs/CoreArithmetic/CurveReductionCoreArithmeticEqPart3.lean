module
public import Proofs.MatrixLinear.CurveReductionCoeff52
public import Proofs.ArtinGalois.CurveReductionHelpersArtinGaloisEq
public import Proofs.CoreArithmetic.CurveReductionCoreArithmetic1944

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial Arithmetic2.CurveReduction.WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K]
  [CharP K p] [CommRing A] [Algebra (WittSubspaceCarryNs p k) A] {σ : WittSubspaceNs8} {x : σ.AbsVariant6 → WittSubspaceCarryNs p k}
  {M : CoreArithmeticNs3300 p k K A} {z : A}
  {β : CoreArithmeticNs2576 σ} {y : β.CoeffAbsVariant → WittSubspaceCarryNs p k}

open WittSubspaceNs8 CoreArithmeticNs2576

namespace WittSubspaceNs8.CoreArithmeticNs3212

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] [CharP K p] in
theorem core_arithmetic_eq_lem_9080 (M : CoreArithmeticNs3300 p k K A) (y : β.CoeffAbsVariant → WittSubspaceCarryNs p k) :
    M.red (aeval M.coord (coeffSumDef_10 y)) = aeval M.ArtinGaloisStruct12 (coeffSumDef_10 (coeffDef_52 y)) := by
  rw [M.core_arithmetic_eq_lem_9278, ← polynomial_rings_eq_lem_6918]

omit [Fact p.Prime] [IsAlgClosed k] [CoreArithmeticNs2252 k K] [CharP K p] in
private theorem val_le_of_mvpoly_poly_lem_2 {P : CoreArithmeticNs226 k K} {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (abs_le_lem_1042 P a) (pow_le_one' ht n)

variable (h : CoreArithmeticNs3212 x M z) (hy : MatrixLinearNs118 y x)
include h

omit [CharP K p] in
private theorem core_arithmetic_eq_lem_18250 {c : σ.Γ} {P : CoreArithmeticNs226 k K} (hc : (h.artin_galois_eq_lem_7100 c).CoreArithmeticNs3170 P) (s : σ.CoreArithmeticStepNs2) :
    P.1 (σ.artinGaloisDef_68 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) s) =
      P.1 (M.red (aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c s))) *
        WithZero.exp (((σ.wt s : ℤ) • submoduleSuppDef k M.ArtinGaloisStruct12) P) := by
  rw [h.witt_subspace_eq_lem_2302.value c s, h.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198.artin_galois_eq_lem_6346 ((h.matrix_linear_iff_lem_998 c P).1 hc),
    M.core_arithmetic_eq_lem_23876, h.matrix_linear_eq_lem_1500, h.matrix_linear_eq_lem_2034, matrix_linear_eq_lem_14076]

omit [CharP K p] in
private theorem val_iff_lem_6 {c : σ.Γ} {P : CoreArithmeticNs226 k K} (hc : (h.artin_galois_eq_lem_7100 c).CoreArithmeticNs3170 P) (s : σ.CoreArithmeticStepNs2) :
    P.1 (M.red (aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c s))) = 1 ↔
      ArtinGaloisNs998 ((σ.wt s : ℤ) • submoduleSuppDef k M.ArtinGaloisStruct12)
        (σ.artinGaloisDef_68 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) s) P := by
  rw [ArtinGaloisNs998, h.core_arithmetic_eq_lem_18250 hc s]
  constructor
  · intro e
    rw [e, one_mul]
  · intro e
    exact (mul_eq_right₀ WithZero.exp_ne_zero).1 e

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] h in
private theorem core_arithmetic_eq_lem_4602 (c : σ.Γ) (j : Fin 3) :
    σ.artinGaloisDef_68 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) (σ.s c j) =
      σ.artinGaloisDef_798 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) c j := by
  change σ.artinGaloisDef_1272 _ _ _ (σ.wt (σ.s c j)) _ = σ.artinGaloisDef_1272 _ _ _ 4 _
  rw [σ.prop_fld_1860]

omit [CharP K p] in
private theorem core_arithmetic_iff_lem_782 {c : σ.Γ} {P : CoreArithmeticNs226 k K} (hc : (h.artin_galois_eq_lem_7100 c).CoreArithmeticNs3170 P) (j : Fin 3) :
    P.1 (M.red (aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s σ.polynomial_rings_eq_lem_6236 j)))) = 1 ↔
      ArtinGaloisNs998 (((4 : ℕ) : ℤ) • submoduleSuppDef k M.ArtinGaloisStruct12)
        (σ.artinGaloisDef_798 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) σ.polynomial_rings_eq_lem_6236 j)
        P := by
  rw [h.val_iff_lem_6 hc, σ.prop_fld_1860, core_arithmetic_eq_lem_4602]

theorem matrix_linear_mem_lem_1166 {P : CoreArithmeticNs226 k K} (hP : P.1 M.ArtinGaloisStruct12 ≤ 1) : M.coord ∈ M.artinGaloisDef_962 (matrixLinearDef_334 x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.core_arithmetic_eventually_of_abs_lem P
  have hA := h.witt_subspace_eq_lem_2302.toMatrixLinearNs52
  have hex := ((hA.artin_galois_eq_lem_7100 σ.polynomial_rings_eq_lem_6236).toIsChart.artin_galois_iff_lem_610 P).1
    (by rw [← artinGaloisDef_1550, hA.prop_fld_1428]; exact hP)
  have hmul := h.matrix_linear_eq_lem_3764 c σ.polynomial_rings_eq_lem_6236
  rw [h.matrix_linear_dvd_lem_64.1] at hmul
  exact CoreArithmeticNs3300.matrix_linear_mem_lem_1126 (hc.artin_galois_mem_lem_1024 _) ((h.core_arithmetic_iff_lem_782 hc 0).2 hex)
    (hc.artin_galois_mem_lem_1024 _) hmul

include hy

omit [CharP K p] in
theorem core_arithmetic_prop_lem_1658 : β.ArtinGaloisNs1884 M.ArtinGaloisStruct12
    (σ.artinGaloisDef_68 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)))
    (coeffSumDef_10 (coeffDef_52 y)) (coreArithmeticDef_1636 (coeffDef_52 y)) :=
  (hy.map wittSubspaceDef_76).core_arithmetic_prop_lem_1658 h.witt_subspace_eq_lem_2302

theorem core_arithmetic_prop_lem_3938 (i : Fin β.r) {P : CoreArithmeticNs226 k K}
    (hP : P.1 (M.red (aeval M.coord (coeffSumDef_10 y)) - algebraMap k K (wittSubspaceDef_76 (coreArithmeticDef_1636 y i))) < 1) :
    M.CoreArithmeticNs2582 (matrixLinearDef_334 x M.coord z) P
      (aeval M.coord (coeffSumDef_10 y) - algebraMap (WittSubspaceCarryNs p k) A (coreArithmeticDef_1636 y i)) := by
  rw [core_arithmetic_eq_lem_9080] at hP
  obtain ⟨e, -, -, h_le_hyp_11142, h_le_hyp_11420, htop, hbot⟩ := (h.core_arithmetic_prop_lem_1658 hy).IsAbsExistsPred328 P i hP
  obtain ⟨c, hc⟩ := h.core_arithmetic_eventually_of_abs_lem P
  obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := h.factor_zeros_in_closed_ball c
  have hfac : (aeval M.coord (coeffSumDef_10 y) - algebraMap (WittSubspaceCarryNs p k) A (coreArithmeticDef_1636 y i)) *
      aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (β.bot i e)) =
      aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (β.top i e)) *
        aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c β.eta) ^ (e.val + 1) := by
    obtain ⟨q, hq⟩ := hy.identities.factor i e
    have e0 := congrArg (aevalAeval M.coord z) hq
    rw [map_sub, map_mul (aevalAeval M.coord z) (mvpolyPolyDef_326 x), h.aeval_eq_zero, zero_mul, sub_eq_zero] at e0
    simp only [map_mul, map_pow, core_arithmetic_eq_lem_15176, aevalAeval_C, map_sub, aeval_C, β.submodule_eq_zero_of_abs_lem] at e0
    refine (hκ.pow (σ.wt (β.bot i e))).mul_right_cancel ?_
    rw [β.submodule_eq_zero_of_abs_lem]
    linear_combination e0
  have hw := h.core_arithmetic_eq_lem_18250 hc β.eta
  have h_diff_hyp : M.red (aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c β.eta)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hw
    exact h_le_hyp_11142 ((Valuation.zero_iff _).1 hw)
  have val_fld_588 : P.nat_deg_exists_lem (M.red (aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c β.eta))) ≤ 1 := by
    rw [P.sum_eq_zero_lem_206 h_le_hyp_11142, P.sum_eq_zero_lem_206 h_diff_hyp, ← WithZero.exp_add] at hw
    have := WithZero.exp_injective hw
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  exact CoreArithmeticNs3300.core_arithmetic_prop_lem_2056 hfac (hc.artin_galois_mem_lem_1024 _) ((h.val_iff_lem_6 hc _).2 hbot)
    (hc.artin_galois_mem_lem_1024 _) ((h.val_iff_lem_6 hc _).2 htop) (hc.artin_galois_mem_lem_1024 _) h_diff_hyp val_fld_588

omit hy in
theorem core_arithmetic_prop_lem_1998 (y : β.CoeffAbsVariant → WittSubspaceCarryNs p k) {P : CoreArithmeticNs226 k K} (hP : 1 < P.1 M.ArtinGaloisStruct12) :
    M.CoreArithmeticNs2582 (matrixLinearDef_334 x M.coord z) P (aeval M.coord (coeffSumDef_10 y)) := by
  have hA := h.witt_subspace_eq_lem_2302.toMatrixLinearNs52
  obtain ⟨c, hc⟩ := h.core_arithmetic_eventually_of_abs_lem P
  have hmul : M.coord * aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s σ.polynomial_rings_eq_lem_6236 0)) =
      aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s σ.polynomial_rings_eq_lem_6236 1)) := by
    have hm := h.matrix_linear_eq_lem_3764 c σ.polynomial_rings_eq_lem_6236
    rwa [h.matrix_linear_dvd_lem_64.1] at hm
  have hex := ((hA.artin_galois_eq_lem_7100 σ.polynomial_rings_eq_lem_6236).toIsChart.free P).resolve_left fun e => (not_le.2 hP) (by
    rw [← hA.prop_fld_1428]
    exact ((hA.artin_galois_eq_lem_7100 σ.polynomial_rings_eq_lem_6236).toIsChart.artin_galois_iff_lem_610 P).2 e)
  have h1 := (h.core_arithmetic_iff_lem_782 hc 1).2 hex
  have hN1 : IsUnit (aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s σ.polynomial_rings_eq_lem_6236 1))) :=
    M.prop_fld_2280 _ fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have huw : M.coord * (aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s σ.polynomial_rings_eq_lem_6236 0)) *
      Ring.inverse (aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s σ.polynomial_rings_eq_lem_6236 1)))) = 1 := by
    rw [← mul_assoc, hmul, Ring.mul_inverse_cancel _ hN1]
  have hw := CoreArithmeticNs3300.matrix_linear_mem_lem_1126 (hc.artin_galois_mem_lem_1024 _) h1 (hc.artin_galois_mem_lem_1024 _)
    (u := aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s σ.polynomial_rings_eq_lem_6236 0)) *
      Ring.inverse (aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s σ.polynomial_rings_eq_lem_6236 1))))
    (by rw [mul_assoc, Ring.inverse_mul_cancel _ hN1, mul_one])
  have hrw := eq_inv_of_mul_eq_one_right (by rw [← map_mul, huw, map_one] : M.red M.coord * M.red _ = 1)
  have h_ne_zero_hyp_416 : M.ArtinGaloisStruct12 ≠ 0 := fun e => by simp [e] at hP
  refine CoreArithmeticNs3300.core_arithmetic_prop_lem_146 huw hw ?_ (CoreArithmeticNs3300.core_arithmetic_prop_lem_1738 hw ?_ ?_) (deg_nat_deg_eq_lem_10 y)
  · rw [hrw, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hP
  · rw [hrw]
    exact inv_ne_zero h_ne_zero_hyp_416
  · rw [hrw, ← zpow_neg_one, P.artin_galois_eq_zero_lem_668]
    have := hA.discr_log_prime_le_lem P
    linarith

theorem sum_eq_lem_2384 (hk : ArtinGaloisNs1268 k (σ.coreArithmeticDef_362 * β.d)) (F : MatrixLinearNs2676 M (matrixLinearDef_334 x M.coord z))
    {f : K} (hf : f ∈ submoduleDef_316 k M.ArtinGaloisStruct12 (p + 1)) :
    F.matrixLinearDef_586 f = ∑ i, sumDef_82 k (aeval M.ArtinGaloisStruct12 (coeffSumDef_10 (coeffDef_52 y)))
      (IsCoreArithmeticEqZeroPred12 (aeval M.ArtinGaloisStruct12 (coeffSumDef_10 (coeffDef_52 y))) (wittSubspaceDef_76 (coreArithmeticDef_1636 y i))
        (f / matrixLinearDef_196 k M.ArtinGaloisStruct12 (aeval M.ArtinGaloisStruct12 (coeffSumDef_10 (coeffDef_52 y))) ^ (p + 1) *
          coreArithmeticDef_1944 (coreArithmeticDef_1636 y i) (aeval M.ArtinGaloisStruct12 (coeffSumDef_10 (coeffDef_52 y))))) := by
  have hB := h.core_arithmetic_prop_lem_1658 hy
  have core_arithmetic_exists_lem_828 := β.d_pos
  have hn := σ.polynomial_rings_le_lem_472
  have hξ : ∀ P : CoreArithmeticNs226 k K, P.1 (M.red (aeval M.coord (coeffSumDef_10 y))) ≤ 1 → P.1 M.ArtinGaloisStruct12 ≤ 1 := by
    intro P ht
    by_contra hP
    have h1 := (hB.infinity P hP).2
    rw [core_arithmetic_eq_lem_9080] at ht
    have := (P.val_eq_zero_lem_16 _).2 ht
    omega
  rw [← core_arithmetic_eq_lem_9080 M y]
  refine F.core_arithmetic_prop_of_inj_lem_48 h.IsMvpolyPolyExistsPred114 h.matrix_linear_eq_lem_10104 (by rw [core_arithmetic_eq_lem_9080]; exact hB.IsMvpolyPolyExistsPred114)
    hB.injective (fun i P hP => ⟨h.core_arithmetic_prop_lem_3938 hy i hP, ?_⟩)
    (fun P hP => ⟨h.core_arithmetic_prop_lem_1998 y (lt_of_not_ge fun c => (not_le.2 hP) ?_), ?_⟩)
    (fun P h1 hP => ⟨?_, ?_⟩) hf
  · rw [core_arithmetic_eq_lem_9080] at hP ⊢
    obtain ⟨e, he, -⟩ := hB.IsAbsExistsPred328 P i hP
    have := hk (e.val + 1) (Nat.succ_pos _) (by have := e.isLt; omega)
    have matrix_linear_eq_zero_lem_1192 : P.nat_deg_exists_lem (aeval M.ArtinGaloisStruct12 (coeffSumDef_10 (coeffDef_52 y)) - algebraMap k K (wittSubspaceDef_76 (y (.value i)))) =
        e.val + 1 := he
    rw [matrix_linear_eq_zero_lem_1192]
    exact_mod_cast this
  · rw [core_arithmetic_eq_lem_9080]
    exact val_le_of_mvpoly_poly_lem_2 c _
  · have hP' : ¬P.1 M.ArtinGaloisStruct12 ≤ 1 := fun c => (not_le.2 hP) (by rw [core_arithmetic_eq_lem_9080]; exact val_le_of_mvpoly_poly_lem_2 c _)
    rw [core_arithmetic_eq_lem_9080, (hB.infinity P hP').2]
    have := hk β.d core_arithmetic_exists_lem_828 (Nat.le_mul_of_pos_left _ (by omega))
    push_cast
    exact neg_ne_zero.2 this
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (h.matrix_linear_mem_lem_1166 (hξ P hP))) (aeval_mem_adjoin_singleton _ _)
  · have hs : IsDerivCoeffExistsPred2 k (M.red (aeval M.coord (coeffSumDef_10 y))) := by rw [core_arithmetic_eq_lem_9080]; exact hB.IsMvpolyPolyExistsPred114
    rw [artin_galois_ne_zero_lem_34 hs P, core_arithmetic_eq_lem_9080]
    refine hB.discr_log_prime_le_lem P (hξ P hP) fun i => ?_
    have := (h1 i).ge
    rw [core_arithmetic_eq_lem_9080] at this
    exact not_lt.2 this

end WittSubspaceNs8.CoreArithmeticNs3212

end Arithmetic2.CurveReduction
