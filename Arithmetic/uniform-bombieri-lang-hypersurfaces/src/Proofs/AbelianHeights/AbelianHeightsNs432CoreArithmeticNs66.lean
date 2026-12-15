import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs432FinrankEq244
import Proofs.AbelianHeights.AbelianHeightsNs432AbelianHeightsEq
import Proofs.AbelianHeights.AbelianHeightsNs240CyclicIdealNormIdeal
import Proofs.ArtinGalois.FArtinGaloisLe
import Proofs.ArtinGalois.ArtinGaloisNs3058ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisAbsNsAbsArtinGaloisEq
import Proofs.AbelianHeights.AbelianHeightsNs270AbelianHeightsNe
import Proofs.CoreArithmetic.VCoreArithmeticEqPart2
import Proofs.CoreArithmetic.VCoreArithmeticEqPart5
import Proofs.ArtinGalois.ArtinGaloisNs1862ArtinGaloisEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F.AbelianHeightsNs432

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section


def CoreArithmeticNs66 {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (sumDef_200 : Fin 5 → E) (MatrixLinearNs2044 p : ℕ) : Prop :=
  τ (sumDef_200 0) ≠ ι (sumDef_200 0) ∧ ∃ polynomial_rings_lt_lem_158 : HeightOneSpectrum (𝓞 (ArtinGaloisFramesNs ι τ)), (p : 𝓞 (ArtinGaloisFramesNs ι τ)) ∈ polynomial_rings_lt_lem_158.asIdeal ∧
    Real.log p ≤ Real.log (Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 (ArtinGaloisFramesNs.right ι τ (sumDef_200 0) - ArtinGaloisFramesNs.left ι τ (sumDef_200 0)))⁻¹ ∧
    ∀ k ≤ MatrixLinearNs2044, Core.WittSubspaceNs48 polynomial_rings_lt_lem_158 (fun i => ArtinGaloisFramesNs.left ι τ (sumDef_200 i)) (fun i => ArtinGaloisFramesNs.right ι τ (sumDef_200 i)) k

theorem abelian_heights_mem_lem_116 {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (S : Subfield towerBound) (l : towerBound)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) (hl : l ∈ S) (hsx : matrixLinearDef_1608 l C ∈ S) (core_arithmetic_eq_lem_1284 : lin_indep_iff_of_mvpoly_poly_lem l C ∈ S)
    (polynomial_rings_eq_lem_2624 : matrix_linear_iff_of_mvpoly_poly_lem_2 l C ∈ S) (i : Fin 5) : derivCoeffSumDef l C i ∈ S := by
  have hn : ∀ n : ℕ, (n : towerBound) ∈ S := fun n => natCast_mem S n
  have matrix_linear_eq_lem_2406 : polynomial_rings_le_lem_2 l ∈ S := by unfold polynomial_rings_le_lem_2; exact neg_mem (add_mem (one_mem S) hl)
  fin_cases i
  · exact hl
  · show a l ∈ S
    unfold a
    exact div_mem (one_mem S) (mul_mem (mul_mem (by exact_mod_cast hn 2) hl) (sub_mem hl (one_mem S)))
  · show P l C ∈ S
    unfold P p
    exact add_mem (div_mem (sub_mem (div_mem matrix_linear_eq_lem_2406 (by exact_mod_cast hn 3)) hsx) (hn _)) hl
  · show Q l C ∈ S
    unfold Q
    refine div_mem (sub_mem (pow_mem matrix_linear_eq_lem_2406 2) (mul_mem (by exact_mod_cast hn 3)
      (sub_mem hl (mul_mem (by exact_mod_cast hn 5) core_arithmetic_eq_lem_1284)))) (mul_mem (by exact_mod_cast hn 9) (pow_mem (hn _) 2))
  · show R l C ∈ S
    unfold R
    have h2 : (2 : towerBound) ∈ S := by exact_mod_cast hn 2
    have h3 : (3 : towerBound) ∈ S := by exact_mod_cast hn 3
    have h4 : (4 : towerBound) ∈ S := by exact_mod_cast hn 4
    have h5 : (5 : towerBound) ∈ S := by exact_mod_cast hn 5
    have h7 : (7 : towerBound) ∈ S := by exact_mod_cast hn 7
    have h_eq_hyp_3496 : (27 : towerBound) ∈ S := by exact_mod_cast hn 27
    have h_mem_hyp_1610 : l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C ∈ S := sub_mem hl (mul_mem h5 core_arithmetic_eq_lem_1284)
    refine div_mem (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem matrix_linear_eq_lem_2406 3)) h_eq_hyp_3496)
      (div_mem (mul_mem matrix_linear_eq_lem_2406 h_mem_hyp_1610) h3)) (sub_mem (mul_mem (mul_mem (neg_mem h4) matrix_linear_eq_lem_2406) core_arithmetic_eq_lem_1284) (mul_mem h7 polynomial_rings_eq_lem_2624)))
      (mul_mem h2 (pow_mem (hn _) 3))

theorem abelian_heights_le_lem_956 (h_step_hyp_54766 : Core.Core) (val_fld_4420 : AbelianHeightsNs446.L.ArtinGaloisNs1838) (h_step_hyp_56208 : G.ArtinGaloisNs170) : DiscrPrimeStruct2 := by
  intro K _ _ W _ N T hS val_fld_3076 fr absSumDef_12 h_le_hyp_4358
  by_cases h1 : affineHeight fr.lam ≤ (Core.abelianHeightsDef_240 absSumDef_12 : ℝ)
  · exact Or.inl h1
  by_cases h2 : (N : ℝ) ≤ 16 * (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) ^ 9
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro Ps hPs
  have hN : 0 < N := hS.1
  obtain ⟨hNF, h_eq_hyp_8870, hsub, hfr⟩ := AbelianHeightsNs446.F.artin_galois_mem_lem_450 K W N T hS fr
  obtain ⟨hl, core_arithmetic_le_lem_1384, h_step_hyp_384, hx, hy⟩ := hfr fr (Set.mem_insert _ _)
  let _ : NumberField (SchemesCurvesNs922 fr T) := hNF
  have _ : IsGalois ℚ (SchemesCurvesNs922 fr T) := h_eq_hyp_8870
  let ι : CoreArithmeticNs2718 W →+* SchemesCurvesNs922 fr T :=
    (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)).codRestrict (SchemesCurvesNs922 fr T) (fun x => hsub x x.2)
  let φ : SchemesCurvesNs922 fr T →+* AlgebraicClosure K := algebraMap (SchemesCurvesNs922 fr T) (AlgebraicClosure K)
  have matrix_linear_le_lem_250 : ∀ P Q : ArtinGaloisNs1088 W, fr.IsConvexMeasureExistsPred2 (P + Q) = fr.IsConvexMeasureExistsPred2 P + fr.IsConvexMeasureExistsPred2 Q := (AbelianHeightsNs446.C.abelian_heights_eq_lem_3244 K W fr).2.1
  let h_step_hyp_9138 : ArtinGaloisNs1088 W →+ (CoreArithmeticNs2748 fr.lam).toAffine.Point := AddMonoidHom.mk' fr.IsConvexMeasureExistsPred2 matrix_linear_le_lem_250
  have h_inj_hyp_26 : Function.Injective fr.IsConvexMeasureExistsPred2 := (AbelianHeightsNs446.C.abelian_heights_eq_lem_3244 K W fr).2.2.1
  have h_step_hyp_52660 : addOrderOf (fr.IsConvexMeasureExistsPred2 T) = N := by
    have := addOrderOf_injective h_step_hyp_9138 h_inj_hyp_26 T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_282 (SchemesCurvesNs922 fr T) (AlgebraicClosure K) φ ⟨fr.lam, hl⟩
  have h_le_hyp_7224 : m core_arithmetic_le_lem_1384 = fr.IsConvexMeasureExistsPred2 T := by
    have h_step_hyp_14092 : addOrderOf (m core_arithmetic_le_lem_1384) = N := by rw [addOrderOf_injective m hm core_arithmetic_le_lem_1384, h_step_hyp_384]
    revert hx hy h_step_hyp_14092
    rcases core_arithmetic_le_lem_1384 with _ | ⟨x, y, hxy⟩
    · intro _ _ h_step_hyp_14092
      change addOrderOf (m 0) = N at h_step_hyp_14092
      change m 0 = fr.IsConvexMeasureExistsPred2 T
      rw [map_zero] at h_step_hyp_14092 ⊢
      have hN1 : N = 1 := by rw [← h_step_hyp_14092, addOrderOf_zero]
      rw [hN1] at h_step_hyp_52660
      exact (AddMonoid.addOrderOf_eq_one_iff.mp h_step_hyp_52660).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy h_step_hyp_52660
      rcases fr.IsConvexMeasureExistsPred2 T with _ | ⟨x', y', hxy'⟩
      · intro h_step_hyp_52660 _ _
        exfalso
        change addOrderOf (0 : (CoreArithmeticNs2748 fr.lam).toAffine.Point) = N at h_step_hyp_52660
        rw [addOrderOf_zero] at h_step_hyp_52660
        rw [← h_step_hyp_52660] at h_step_hyp_384
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp h_step_hyp_384)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  rcases core_arithmetic_le_lem_1384 with _ | ⟨x1, core_arithmetic_le_lem_1694, h⟩
  · exfalso
    change addOrderOf (0 : (CoreArithmeticNs2748 (⟨fr.lam, hl⟩ : SchemesCurvesNs922 fr T)).toAffine.Point) = N at h_step_hyp_384
    rw [addOrderOf_zero] at h_step_hyp_384
    omega
  let lL : SchemesCurvesNs922 fr T := ⟨fr.lam, hl⟩
  let C := AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)
  have h_step_hyp_40406 : Nat.card C = N := by rw [Nat.card_zmultiples, h_step_hyp_384]
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have h_ne_zero_hyp_608 : lL ≠ 0 := fun h0 => (AbelianHeightsNs446.C.abelian_heights_eq_lem_454 K W fr).1 (congrArg Subtype.val h0)
  have val_fld_1682 : lL ≠ 1 := fun h0 => (AbelianHeightsNs446.C.abelian_heights_eq_lem_454 K W fr).2 (congrArg Subtype.val h0)
  have h_step_hyp_54974 : ∀ i, φ (derivCoeffSumDef lL C i) = derivCoeffSumDef fr.lam (fr.ArtinGaloisNs2926 N T N) i := by
    intro i
    have := (AbelianHeightsNs446.F.artin_galois_eq_lem_700 (SchemesCurvesNs922 fr T) (AlgebraicClosure K) φ lL m hms C).2.1 i
    rw [AddMonoidHom.map_zmultiples, h_le_hyp_7224] at this
    rw [← this]
    show _ = derivCoeffSumDef fr.lam (AddSubgroup.zmultiples (fr.IsConvexMeasureExistsPred2 ((N / N) • T))) i
    rw [Nat.div_self hN, one_smul]
    rfl
  have h_step_hyp_40776 : ∀ matrixLinearDef_936 : (CoreArithmeticNs2718 W)[X], ∀ i, (matrixLinearDef_936.map (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K))).coeff i ∈ CoreArithmeticNs2718 W :=
    fun matrixLinearDef_936 i => by rw [Polynomial.coeff_map]; exact (matrixLinearDef_936.coeff i).2
  have hf : f fr.lam = (f fr.artinGaloisDef_810).map (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)) := by
    unfold f
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  have hsym := AbelianHeightsNs446.F.artin_galois_eq_lem_7430 K W N T hS fr N dvd_rfl
  have hsx : matrixLinearDef_1608 fr.lam (fr.ArtinGaloisNs2926 N T N) ∈ CoreArithmeticNs2718 W := by
    have := hsym X (fun i => by
      rw [show (X : (AlgebraicClosure K)[X]) = (X : (CoreArithmeticNs2718 W)[X]).map (algebraMap _ _) by simp]
      exact h_step_hyp_40776 _ i)
    simpa [matrixLinearDef_1608] using this
  have core_arithmetic_eq_lem_1284 : lin_indep_iff_of_mvpoly_poly_lem fr.lam (fr.ArtinGaloisNs2926 N T N) ∈ CoreArithmeticNs2718 W := by
    have := hsym (derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map]; exact h_step_hyp_40776 _ i)
    simpa [lin_indep_iff_of_mvpoly_poly_lem] using this
  have polynomial_rings_eq_lem_2624 : matrix_linear_iff_of_mvpoly_poly_lem_2 fr.lam (fr.ArtinGaloisNs2926 N T N) ∈ CoreArithmeticNs2718 W := by
    have := hsym (2 * f fr.lam + X * derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map, show (2 * (f fr.artinGaloisDef_810).map (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)) +
          X * ((derivative (f fr.artinGaloisDef_810)).map (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)))) =
          (2 * f fr.artinGaloisDef_810 + X * derivative (f fr.artinGaloisDef_810)).map (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)) by
        simp [Polynomial.map_add, Polynomial.map_mul]]
      exact h_step_hyp_40776 _ i)
    simpa [matrix_linear_iff_of_mvpoly_poly_lem_2] using this
  have h_step_hyp_32710 : ∀ i, derivCoeffSumDef fr.lam (fr.ArtinGaloisNs2926 N T N) i ∈ CoreArithmeticNs2718 W := fun i =>
    abelian_heights_mem_lem_116 (CoreArithmeticNs2718 W).toSubfield fr.lam _ fr.artinGaloisDef_810.2 hsx core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624 i
  let sumDef_200 : Fin 5 → CoreArithmeticNs2718 W := fun i => ⟨derivCoeffSumDef fr.lam (fr.ArtinGaloisNs2926 N T N) i, h_step_hyp_32710 i⟩
  have hy0 : ∀ i, ι (sumDef_200 i) = derivCoeffSumDef lL C i := fun i => Subtype.ext (h_step_hyp_54974 i).symm
  have h_step_hyp_44328 : sumDef_200 0 = fr.artinGaloisDef_810 := Subtype.ext rfl
  have h_step_hyp_34574 : ι fr.artinGaloisDef_810 = lL := Subtype.ext rfl

  have hyv : (fun i => ι (sumDef_200 i)) = derivCoeffSumDef lL C := funext hy0
  have h_step_hyp_58940 : CoreArithmeticNs3170 sumDef_200 := (AbelianHeightsNs446.G.artin_galois_eq_lem_9416 (CoreArithmeticNs2718 W) (SchemesCurvesNs922 fr T) ι sumDef_200 0).1.mp (by
    rw [hyv]; exact AbelianHeightsNs446.V.core_arithmetic_eq_lem_3390 _ lL h_ne_zero_hyp_608 val_fld_1682 C)
  have h_le_hyp_2630 : ¬ affineHeight (sumDef_200 0) ≤ (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) := by
    rw [h_step_hyp_44328, AbelianHeightsNs240.log_le_lem_396]; exact h1
  have h_not_hyp_146 : ¬ Core.MatrixLinearNs1300 sumDef_200 (Core.abelianHeightsDef_240 absSumDef_12) := by
    intro hL
    have hL' := (AbelianHeightsNs446.G.artin_galois_eq_lem_9416 (CoreArithmeticNs2718 W) (SchemesCurvesNs922 fr T) ι sumDef_200 (Core.abelianHeightsDef_240 absSumDef_12)).2.mpr hL
    rw [hyv] at hL'
    have := val_fld_4420 (SchemesCurvesNs922 fr T) N (Core.abelianHeightsDef_240 absSumDef_12) lL x1 core_arithmetic_le_lem_1694 h h_ne_zero_hyp_608 val_fld_1682 val_fld_3076 h_step_hyp_384 hL'
    exact h2 (by exact_mod_cast this)
  have h_step_hyp_1130 : affineHeight lL = affineHeight fr.lam := (AbelianHeightsNs446.G.abelian_heights_eq_lem_3204 (SchemesCurvesNs922 fr T) (AlgebraicClosure K) φ lL).symm
  have hB : Height.logHeight (G.abelianHeightsDef_340 sumDef_200) / (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) ≤
      5 * affineHeight fr.lam + 25 * Real.log (6 * N) := by
    have h3 := AbelianHeightsNs446.G.abelian_heights_eq_lem_746 (CoreArithmeticNs2718 W) (SchemesCurvesNs922 fr T) ι (Fin 6) (G.abelianHeightsDef_340 sumDef_200) (abelian_heights_ne_zero_lem_176 sumDef_200)
    rw [abelian_heights_eq_lem_2072, hyv, abelian_heights_eq_lem_1154] at h3
    rw [← h3]
    have core_arithmetic_eq_lem_23628 := AbelianHeightsNs446.V.core_arithmetic_eq_lem_19360 (SchemesCurvesNs922 fr T) lL h_ne_zero_hyp_608 val_fld_1682 C
    have h_step_hyp_30152 : nat_deg_exists_lem lL C = N := h_step_hyp_40406
    rw [h_step_hyp_30152, h_step_hyp_1130] at core_arithmetic_eq_lem_23628
    exact core_arithmetic_eq_lem_23628
  have key : ∀ p ∈ Ps, ∃ τ : CoreArithmeticNs2718 W →+* SchemesCurvesNs922 fr T, CoreArithmeticNs66 ι τ sumDef_200 (Core.abelianHeightsDef_240 absSumDef_12) p := by
    intro p hp
    obtain ⟨hpp, hMp, h_le_hyp_4154, hpd, hunit⟩ := hPs p hp
    have hp2 : p ≠ 2 := by rintro rfl; exact h_le_hyp_4154 ⟨3 * N, by ring⟩
    rcases AbelianHeightsNs446.F.artin_galois_eq_lem_2232 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 (SchemesCurvesNs922 fr T) ι p hpp hp2 hpd with
      ⟨v, h_step_hyp_45388, h_step_hyp_23802⟩ | ⟨s, hs, w, h_eq_hyp_6708, hcong, core_arithmetic_prop_lem_2620⟩
    · exfalso
      obtain ⟨polynomial_rings_lt_lem_158, c, hc, hwc⟩ := h_step_hyp_56208 (CoreArithmeticNs2718 W) (SchemesCurvesNs922 fr T) ι v
      have hmem := ideal_mem_of_prime_spectrum_lem_6 ι v polynomial_rings_lt_lem_158 c hc hwc p h_step_hyp_45388
      obtain ⟨hu1, hu2⟩ := hunit polynomial_rings_lt_lem_158 hmem
      obtain ⟨hA1, -⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 (CoreArithmeticNs2718 W) polynomial_rings_lt_lem_158
      have e1 : Core.primeSpectrumPrimeSpectrumDef_4 v (ι fr.artinGaloisDef_810) = 1 := by rw [hwc, (hA1 _).mpr hu1, one_pow]
      have e2 : Core.primeSpectrumPrimeSpectrumDef_4 v (1 - ι fr.artinGaloisDef_810) = 1 := by
        rw [show (1 : SchemesCurvesNs922 fr T) - ι fr.artinGaloisDef_810 = ι (1 - fr.artinGaloisDef_810) by rw [map_sub, map_one], hwc,
          (hA1 _).mpr hu2, one_pow]
      rcases h_step_hyp_23802 with hb | hb
      · exact hb e1
      · exact hb e2
    · rw [h_step_hyp_34574] at hs hcong
      obtain ⟨polynomial_rings_lt_lem_158, h_eq_hyp_4474, h_mem_hyp_168, h_step_hyp_32024⟩ := abelian_heights_prop_of_prime_lem_48 h_step_hyp_56208 ι sumDef_200 lL x1 core_arithmetic_le_lem_1694 h N val_fld_3076 h_step_hyp_384 hy0 p hpp h_le_hyp_4154
        (Core.abelianHeightsDef_240 absSumDef_12) hMp s hs w h_eq_hyp_6708 hcong core_arithmetic_prop_lem_2620
      refine ⟨(s : SchemesCurvesNs922 fr T →+* SchemesCurvesNs922 fr T).comp ι, ?_, polynomial_rings_lt_lem_158, h_eq_hyp_4474, h_mem_hyp_168, h_step_hyp_32024⟩
      rw [h_step_hyp_44328]
      show s (ι fr.artinGaloisDef_810) ≠ ι fr.artinGaloisDef_810
      rw [h_step_hyp_34574]
      exact hs
  classical
  let h_step_hyp_16362 : ℕ → (CoreArithmeticNs2718 W →+* SchemesCurvesNs922 fr T) := fun p => if hp : p ∈ Ps then Classical.choose (key p hp) else ι
  have h_step_hyp_34902 : ∀ p (hp : p ∈ Ps), CoreArithmeticNs66 ι (h_step_hyp_16362 p) sumDef_200 (Core.abelianHeightsDef_240 absSumDef_12) p := by
    intro p hp
    have : h_step_hyp_16362 p = Classical.choose (key p hp) := dif_pos hp
    rw [this]
    exact Classical.choose_spec (key p hp)
  have h_ne_zero_hyp_280 : 0 ≤ affineHeight fr.lam := ArtinGaloisNs1472.witt_subspace_le_lem_930 _
  have h_log_le_hyp_998 : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hK : (0 : ℝ) < absSumDef_12 := by exact_mod_cast (show (0 : ℕ) < absSumDef_12 by omega)
  have h_step_hyp_61424 : 0 ≤ (10 * fr.H + 50 * Real.log (6 * N)) / absSumDef_12 + (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) := by
    have : 0 ≤ fr.H := by unfold Frame.H; linarith
    positivity
  have hcard : (Ps.image h_step_hyp_16362).card ≤ Module.finrank ℚ (CoreArithmeticNs2718 W) := by
    have := Finset.card_le_card_of_injOn (s := Ps.image h_step_hyp_16362)
      (t := (Finset.univ : Finset (CoreArithmeticNs2718 W →+* AlgebraicClosure (SchemesCurvesNs922 fr T))))
      (fun τ => (algebraMap (SchemesCurvesNs922 fr T) (AlgebraicClosure (SchemesCurvesNs922 fr T))).comp τ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro a _ b _ hab
        exact RingHom.ext fun x =>
          (algebraMap (SchemesCurvesNs922 fr T) (AlgebraicClosure (SchemesCurvesNs922 fr T))).injective (DFunLike.congr_fun hab x))
    rw [Finset.card_univ, NumberField.Embeddings.card] at this
    exact this
  have hfin := log_sum_le_of_card_lem_4 Ps h_step_hyp_16362 (Module.finrank ℚ (CoreArithmeticNs2718 W)) hcard
    ((Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) ^ 2 * ((10 * fr.H + 50 * Real.log (6 * N)) / absSumDef_12 + (Core.abelianHeightsDef_240 absSumDef_12 : ℝ)))
    (by positivity) (by
      intro τ hτ
      obtain ⟨p0, hp0, h_step_hyp_38940⟩ := Finset.mem_image.mp hτ
      have hspec : ∀ p ∈ Ps.filter (fun p => h_step_hyp_16362 p = τ), CoreArithmeticNs66 ι τ sumDef_200 (Core.abelianHeightsDef_240 absSumDef_12) p := by
        intro p hpf
        obtain ⟨hp, hpτ⟩ := Finset.mem_filter.mp hpf
        have := h_step_hyp_34902 p hp
        rw [hpτ] at this
        exact this
      have h_eq_hyp_3022 : p0 ∈ Ps.filter (fun p => h_step_hyp_16362 p = τ) := Finset.mem_filter.mpr ⟨hp0, h_step_hyp_38940⟩
      let h_prime_spectrum_hyp : ℕ → HeightOneSpectrum (𝓞 (ArtinGaloisFramesNs ι τ)) := fun p =>
        if hpf : p ∈ Ps.filter (fun p => h_step_hyp_16362 p = τ) then Classical.choose (hspec p hpf).2
        else Classical.choose (hspec p0 h_eq_hyp_3022).2
      have hw : ∀ p (hpf : p ∈ Ps.filter (fun p => h_step_hyp_16362 p = τ)),
          (p : 𝓞 (ArtinGaloisFramesNs ι τ)) ∈ (h_prime_spectrum_hyp p).asIdeal ∧
          Real.log p ≤ Real.log (Core.primeSpectrumPrimeSpectrumDef_4 (h_prime_spectrum_hyp p) (ArtinGaloisFramesNs.right ι τ (sumDef_200 0) - ArtinGaloisFramesNs.left ι τ (sumDef_200 0)))⁻¹ ∧
          ∀ k ≤ Core.abelianHeightsDef_240 absSumDef_12, Core.WittSubspaceNs48 (h_prime_spectrum_hyp p) (fun i => ArtinGaloisFramesNs.left ι τ (sumDef_200 i))
            (fun i => ArtinGaloisFramesNs.right ι τ (sumDef_200 i)) k := by
        intro p hpf
        have : h_prime_spectrum_hyp p = Classical.choose (hspec p hpf).2 := dif_pos hpf
        rw [this]
        exact Classical.choose_spec (hspec p hpf).2
      have hinj : Set.InjOn h_prime_spectrum_hyp (Ps.filter (fun p => h_step_hyp_16362 p = τ) : Finset ℕ) := by
        intro a ha b hb hab
        have ha' := (hw a ha).1
        have hb' := (hw b hb).1
        rw [hab] at ha'
        have hpa := (hPs a (Finset.mem_filter.mp ha).1).1
        have hpb := (hPs b (Finset.mem_filter.mp hb).1).1
        obtain ⟨-, -, -, -, val_fld_2448, -⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 (ArtinGaloisFramesNs ι τ) (h_prime_spectrum_hyp b)
        have := ((val_fld_2448 b hpb hb').2 a).mp (by simpa using ha')
        have hba : b ∣ a := by exact_mod_cast this
        exact ((Nat.prime_dvd_prime_iff_eq hpb hpa).mp hba).symm
      have hb := abelian_heights_prop_of_log_height_finrank_lem_6 h_step_hyp_54766 AbelianHeightsNs446.G.abelian_heights_eq_lem_1254 AbelianHeightsNs446.G.artin_galois_eq_lem_9416 ι τ sumDef_200 h_step_hyp_58940 (hspec p0 h_eq_hyp_3022).1 absSumDef_12
        h_le_hyp_4358 h_le_hyp_2630 h_not_hyp_146 _ hB _ h_prime_spectrum_hyp hinj (fun p hp => (hw p hp).2.1) (fun p hp => (hw p hp).2.2)
      have IsPolyCoeffNatDegLePred6 : (Module.finrank ℚ (ArtinGaloisFramesNs ι τ) : ℝ) ≤ (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) ^ 2 := by
        exact_mod_cast finrank_le_lem_194 ι τ
      have h2B : 2 * (5 * affineHeight fr.lam + 25 * Real.log (6 * N)) / absSumDef_12 + (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) ≤
          (10 * fr.H + 50 * Real.log (6 * N)) / absSumDef_12 + (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) := by
        have : 2 * (5 * affineHeight fr.lam + 25 * Real.log (6 * N)) ≤ 10 * fr.H + 50 * Real.log (6 * N) := by
          unfold Frame.H; linarith
        have := div_le_div_of_nonneg_right this hK.le
        linarith
      calc _ ≤ _ := hb
        _ ≤ (Module.finrank ℚ (ArtinGaloisFramesNs ι τ) : ℝ) *
            ((10 * fr.H + 50 * Real.log (6 * N)) / absSumDef_12 + (Core.abelianHeightsDef_240 absSumDef_12 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2B (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 h_step_hyp_61424)
  calc _ ≤ _ := hfin
    _ = _ := by ring


end

end AbelianHeightsNs446.F.AbelianHeightsNs432

namespace AbelianHeightsNs446.F

theorem abelian_heights_eq_lem_2254 (h_step_hyp_54766 : Core.Core) (val_fld_4420 : AbelianHeightsNs446.L.ArtinGaloisNs1838) : DiscrPrimeStruct2 :=
  AbelianHeightsNs432.abelian_heights_le_lem_956 h_step_hyp_54766 val_fld_4420 AbelianHeightsNs446.G.artin_galois_eq_lem_9186

end AbelianHeightsNs446.F
