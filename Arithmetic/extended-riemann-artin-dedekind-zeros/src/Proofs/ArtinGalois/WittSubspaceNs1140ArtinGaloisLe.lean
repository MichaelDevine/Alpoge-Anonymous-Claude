module

public import Proofs.ArtinGalois.WittSubspaceNs1140ArtinGaloisExists
public import Proofs.ArtinGalois.WittSubspaceNs1140ArtinGaloisEq
public import Proofs.ArtinGalois.WittSubspaceNs1140ArtinGaloisLt
public import Proofs.ZetaLSeries.WittSubspaceNs1140ZetaLseriesDiff
public import Proofs.ArtinGalois.ArtinGaloisNs2638NormEq426
public import Proofs.ArtinGalois.WittSubspaceNs1140CoreArithmeticEq
public import Proofs.ZetaLSeries.WittSubspaceNs1140IdealNormIdeal
public import Proofs.ComplexAnalytic.ComplexAnalyticNs188ComplexAnalyticEq
public import Proofs.CombinatoricsGraph.WittSubspaceNs1140SumEq2554
public import Proofs.ComplexAnalytic.WittSubspaceNs1140ProdNeZero
public import Proofs.CombinatoricsGraph.WittSubspaceNs1140SumProdMem
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem artin_galois_le_lem_432 (k : ℤ) (z : ℂ) (h : (k : ℂ) = z) (hz : 0 ≤ z.re) : 0 ≤ k := by
  have h1 : ((k : ℂ)).re = z.re := by rw [h]
  have h2 : (0 : ℝ) ≤ k := by
    rw [← Complex.intCast_re k, h1]
    exact hz
  exact_mod_cast h2

theorem card_sum_eq_lem_8 (hMI : CardSumStruct12) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinGaloisDef_1276 (H i) (ψ i) g) :
    (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = ((∑ i, n i * (coreArithmeticDef_2070 (ψ i) : ℤ) : ℤ) : ℂ) := by
  classical
  simp_rw [hχ]
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hMI Gal(M/ℚ) (H i) (ψ i)]
  unfold coreArithmeticDef_2070
  split_ifs <;> simp

theorem sum_eq_lem_2482 {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinGaloisDef_1276 (H i) (ψ i) g)
    (τ : Gal(M/ℚ)) (ε : ℂ) (a : ι → ℕ)
    (ha : ∀ i, (a i : ℂ) = (artinGaloisDef_1276 (H i) (ψ i) 1 + ε * artinGaloisDef_1276 (H i) (ψ i) τ) / 2) :
    ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = (χ 1 + ε * χ τ) / 2 := by
  push_cast
  rw [hχ 1, hχ τ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha i]
  ring

theorem artin_galois_ne_zero_lem_166 {H : Subgroup Gal(M/ℚ)} {ψ : H →* ℂˣ} {F : ℂ → ℂ}
    (h_eq_hyp_8116 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ coreArithmeticDef_2070 ψ * Complex.exp (repSumDef (artinGaloisDef_1276 H ψ) s))
    (s : ℂ) (hs : 1 < s.re) : F s ≠ 0 := by
  rw [h_eq_hyp_8116 s hs]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.exp_ne_zero _)
  intro h
  have h1 : s = 1 := by linear_combination h
  rw [h1] at hs
  simp at hs

theorem prod_eq_of_sum_lem_56 {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinGaloisDef_1276 (H i) (ψ i) g)
    (m : ℕ) (hm : ∑ i, n i * (coreArithmeticDef_2070 (ψ i) : ℤ) = m) (F : ι → ℂ → ℂ)
    (h_eq_hyp_8116 : ∀ i, ∀ s : ℂ, 1 < s.re →
      F i s = (s - 1) ^ coreArithmeticDef_2070 (ψ i) * Complex.exp (repSumDef (artinGaloisDef_1276 (H i) (ψ i)) s))
    (s : ℂ) (hs : 1 < s.re) :
    ∏ i, F i s ^ n i = (s - 1) ^ m * Complex.exp (repSumDef χ s) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h1 : s = 1 := by linear_combination h
    rw [h1] at hs
    simp at hs
  rw [Finset.prod_congr rfl fun i _ => by rw [h_eq_hyp_8116 i s hs],
    sum_prod_eq_lem_156 (s - 1) hs1 (fun i => coreArithmeticDef_2070 (ψ i)) (fun i => repSumDef (artinGaloisDef_1276 (H i) (ψ i)) s) n]
  have matrixLinearDef_1242 : repSumDef χ s = ∑ i, (n i : ℂ) * repSumDef (artinGaloisDef_1276 (H i) (ψ i)) s := by
    rw [show χ = fun g => ∑ i ∈ Finset.univ, (n i : ℂ) * artinGaloisDef_1276 (H i) (ψ i) g from funext hχ]
    exact CoreArithmeticNs70.sum_mem_lem_414 Finset.univ (fun i => (n i : ℂ)) (fun i => artinGaloisDef_1276 (H i) (ψ i)) hs
  have hm' : ∑ i, (coreArithmeticDef_2070 (ψ i) : ℤ) * n i = m := by
    rw [← hm]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [matrixLinearDef_1242, hm', zpow_natCast]

theorem convexMeasureDef_908 (hH : DiffNormStruct) (hR : InfPlaceGaloisIdealStruct) (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct) (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf)
    (h_step_hyp_36616 : FinrankStruct152) (val_fld_5022 : CardSumStruct2) (hMI : CardSumStruct12)
    (hE : ∀ D : ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef M), ∑ σ, D.matrixLinearDef_20 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.matrixLinearDef_20 γ σ).re) → ∀ γ : ℝ, IsSumLePred104 (D.matrixLinearDef_20 γ))
    {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ)
    (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinGaloisDef_1276 (H i) (ψ i) g)
    (hpos : IsSumLePred22 χ) (m : ℕ) (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (repSumDef χ s) = f s / (s - 1) ^ m := by
  classical
  obtain ⟨φ, τ, hτ, h_mem_hyp_2746⟩ := artin_galois_exists_lem_814 (M := M)
  choose F hF h_eq_hyp_8116 _ using fun i => norm_le_of_diff_lem_4 hH hR (H i) (ψ i)
  choose a b ha hb Ξ h_step_hyp_60028 h_step_hyp_47190 using fun i =>
    artin_galois_lt_of_diff_lem hH hR (H i) (ψ i) (F i) (hF i) (h_eq_hyp_8116 i) φ τ hτ
  have h_analytic_order_hyp : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    zeta_lseries_prop_of_diff_lem hH hR IsConvexMeasureExistsPred82 h_step_hyp_3308 h_step_hyp_36616 (H i) (ψ i) (F i) (hF i) (h_eq_hyp_8116 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (h_step_hyp_60028 i) (h_step_hyp_47190 i)
  obtain ⟨D⟩ := artin_galois_nonempty_lem (M := M) hH hR IsConvexMeasureExistsPred82 h_step_hyp_3308 h_step_hyp_36616 val_fld_5022 hMI
  obtain ⟨PolynomialRingsNs1186, val_fld_1424, h_step_hyp_35166, -⟩ := norm_le_of_diff_lem_4 hH hR (⊤ : Subgroup Gal(M/ℚ)) 1
  have hθ : ∀ γ : ℝ, ∑ σ, D.matrixLinearDef_20 γ σ = (analyticOrderNatAt PolynomialRingsNs1186 (1 / 2 + γ * Complex.I) : ℂ) := by
    intro γ
    rw [core_arithmetic_eq_zero_of_coeff_lem hR hMI D ⊤ 1 PolynomialRingsNs1186 val_fld_1424 h_step_hyp_35166 γ]
    simp [combinatorics_graph_eq_lem_498]
  have h0 : ∑ σ, D.matrixLinearDef_20 0 σ = 0 := by
    rw [hθ 0]
    have coeff_ne_zero_of_val_lem : PolynomialRingsNs1186 (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simpa using zeta_lseries_ne_zero_of_diff_lem PolynomialRingsNs1186 val_fld_1424 h_step_hyp_35166
    have h_step_hyp_49946 : analyticOrderNatAt PolynomialRingsNs1186 (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      by_contra h
      exact coeff_ne_zero_of_val_lem (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    rw [h_step_hyp_49946]
    simp
  have hnn : ∀ γ : ℝ, 0 ≤ (∑ σ, D.matrixLinearDef_20 γ σ).re := fun γ => by
    rw [hθ γ]
    simp
  have h_step_hyp_56208 := hE D h0 hnn
  have h_eq_hyp_2802 : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0 := fun i => artin_galois_ne_zero_lem_166 (h_eq_hyp_8116 i)
  have h_eq_hyp_8354 := card_sum_eq_lem_8 hMI H ψ n χ hχ
  rw [hm] at h_eq_hyp_8354
  have h_mem_hyp_2948 : ∑ i, n i * (coreArithmeticDef_2070 (ψ i) : ℤ) = m := by exact_mod_cast h_eq_hyp_8354.symm
  have hA := sum_eq_lem_2482 H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := sum_eq_lem_2482 H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  obtain ⟨hg1, hg2⟩ := card_sum_le_lem_170 χ hpos τ h_mem_hyp_2746
  have h_le_hyp_1628 : 0 ≤ ∑ i, n i * (b i : ℤ) :=
    artin_galois_le_lem_432 _ _ (by rw [hB]; ring) hg1
  have h_measurable_hyp_14 : 0 ≤ ∑ i, n i * (a i : ℤ) - m :=
    artin_galois_le_lem_432 _ _ (by rw [Int.cast_sub, hA, Int.cast_natCast, ← hm]; ring) hg2
  have h_step_hyp_30152 : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ) := by
    intro z
    by_cases hz : z.re = 1 / 2
    · obtain ⟨γ, rfl⟩ : ∃ γ : ℝ, z = 1 / 2 + γ * Complex.I :=
        ⟨z.im, Complex.ext (by simp [hz]) (by simp)⟩
      have hsum : ((∑ i, n i * (analyticOrderNatAt (F i) (1 / 2 + γ * Complex.I) : ℤ) : ℤ) : ℂ) =
          ∑ g, D.matrixLinearDef_20 γ g * χ g := by
        push_cast
        simp_rw [hχ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [core_arithmetic_eq_zero_of_coeff_lem hR hMI D (H i) (ψ i) (F i) (hF i) (h_eq_hyp_8116 i) γ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      exact artin_galois_le_lem_432 _ _ hsum (hpos _ (h_step_hyp_56208 γ))
    · have key := fun i => analytic_order_exists_of_diff_lem (F i) (Ξ i) (coreArithmeticDef_2070 (ψ i)) (a i) (b i) (hF i) (h_step_hyp_60028 i)
        (h_eq_hyp_2802 i) (h_step_hyp_47190 i) z (h_analytic_order_hyp i z hz)
      have hCA : z = 0 → ∃ k : ℕ, z = -(2 * k : ℂ) := fun h => ⟨0, by simp [h]⟩
      have hk : ∀ i, (analyticOrderNatAt (F i) z : ℤ) =
          (if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0) * (a i : ℤ) +
            (if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0) * (b i : ℤ) -
            (if z = 0 then (1 : ℤ) else 0) * (coreArithmeticDef_2070 (ψ i) : ℤ) := by
        intro i
        rw [key i]
        split_ifs <;> ring
      simp_rw [hk]
      have hsum : ∀ mvpoly_poly_eq_lem_1628 IsZmodLePred10 matrixDef_284 : ℤ, ∑ i, n i * (mvpoly_poly_eq_lem_1628 * (a i : ℤ) + IsZmodLePred10 * (b i : ℤ) - matrixDef_284 * (coreArithmeticDef_2070 (ψ i) : ℤ)) =
          mvpoly_poly_eq_lem_1628 * ∑ i, n i * (a i : ℤ) + IsZmodLePred10 * ∑ i, n i * (b i : ℤ) -
            matrixDef_284 * ∑ i, n i * (coreArithmeticDef_2070 (ψ i) : ℤ) := by
        intro mvpoly_poly_eq_lem_1628 IsZmodLePred10 matrixDef_284
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, h_mem_hyp_2948]
      have hm0 : (0 : ℤ) ≤ m := by positivity
      have h_step_hyp_5688 : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have h_ne_zero_hyp_130 : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have h_exists_hyp_194 : (if z = 0 then (1 : ℤ) else 0) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        by_cases h_step_hyp_21172 : z = 0
        · rw [if_pos h_step_hyp_21172, if_pos (hCA h_step_hyp_21172)]
        · rw [if_neg h_step_hyp_21172]
          split_ifs <;> norm_num
      nlinarith [mul_nonneg h_step_hyp_5688 h_measurable_hyp_14, mul_nonneg h_ne_zero_hyp_130 h_le_hyp_1628, mul_nonneg (sub_nonneg.mpr h_exists_hyp_194) hm0]
  obtain ⟨f, hf, hfe⟩ := prod_ne_zero_of_analytic_order_diff_lem F n hF h_eq_hyp_2802 h_step_hyp_30152
  refine ⟨f, hf, ?_, ?_⟩
  · intro s hs matrix_eq_lem_1888
    by_contra h_step_hyp_45128
    have hFs : ∀ i, F i s ≠ 0 := by
      intro i h_deriv_hyp_28
      apply h_analytic_order_hyp i s h_step_hyp_45128
      rw [h_step_hyp_47190 i s hs, h_deriv_hyp_28, mul_zero]
    rw [hfe s hFs] at matrix_eq_lem_1888
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hFs i)) matrix_eq_lem_1888
  · intro s hs
    have hs1 : (s - 1) ^ m ≠ 0 := by
      refine pow_ne_zero _ fun h => ?_
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    rw [hfe s fun i => h_eq_hyp_2802 i s hs, prod_eq_of_sum_lem_56 H ψ n χ hχ m h_mem_hyp_2948 F h_eq_hyp_8116 s hs]
    field_simp

theorem absDef_546 (hH : DiffNormStruct) (hR : InfPlaceGaloisIdealStruct) (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct) (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf)
    (h_step_hyp_36616 : FinrankStruct152) (hMI : CardSumStruct12) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinGaloisDef_1276 (H i) (ψ i) g) (m : ℕ)
    (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m)
    (hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ MatrixLinearNs1202 MatrixLinearNs1586 : ℕ, (χ 1 + χ τ) / 2 = MatrixLinearNs1202 ∧
      (χ 1 - χ τ) / 2 = MatrixLinearNs1586 ∧ m ≤ MatrixLinearNs1202) :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ (∃ s, g s ≠ 0) ∧
      (∀ s : ℂ, g s = 0 → s.re = 1 / 2) ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → Complex.exp (repSumDef χ s) = f s / (g s * (s - 1) ^ m)) ∧
      ((∀ i, 0 ≤ n i) → ∀ s, g s = 1) := by
  classical
  obtain ⟨φ, τ, hτ, h_mem_hyp_2746⟩ := artin_galois_exists_lem_814 (M := M)
  obtain ⟨MatrixLinearNs1202, MatrixLinearNs1586, h_lt_hyp_628, h_eq_hyp_1912, hmN⟩ := hN τ h_mem_hyp_2746
  choose F hF h_eq_hyp_8116 _ using fun i => norm_le_of_diff_lem_4 hH hR (H i) (ψ i)
  choose a b ha hb Ξ h_step_hyp_60028 h_step_hyp_47190 using fun i =>
    artin_galois_lt_of_diff_lem hH hR (H i) (ψ i) (F i) (hF i) (h_eq_hyp_8116 i) φ τ hτ
  have h_analytic_order_hyp : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    zeta_lseries_prop_of_diff_lem hH hR IsConvexMeasureExistsPred82 h_step_hyp_3308 h_step_hyp_36616 (H i) (ψ i) (F i) (hF i) (h_eq_hyp_8116 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (h_step_hyp_60028 i) (h_step_hyp_47190 i)
  have h_eq_hyp_8354 := card_sum_eq_lem_8 hMI H ψ n χ hχ
  rw [hm] at h_eq_hyp_8354
  have h_mem_hyp_2948 : ∑ i, n i * (coreArithmeticDef_2070 (ψ i) : ℤ) = m := by exact_mod_cast h_eq_hyp_8354.symm
  have hA := sum_eq_lem_2482 H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := sum_eq_lem_2482 H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  have h_card_le_hyp_46 : ∑ i, n i * (a i : ℤ) = MatrixLinearNs1202 := by
    have h1 : ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = ((MatrixLinearNs1202 : ℤ) : ℂ) := by
      rw [hA, Int.cast_natCast, ← h_lt_hyp_628]
      ring
    exact_mod_cast h1
  have h_step_hyp_11636 : ∑ i, n i * (b i : ℤ) = MatrixLinearNs1586 := by
    have h1 : ((∑ i, n i * (b i : ℤ) : ℤ) : ℂ) = ((MatrixLinearNs1586 : ℤ) : ℂ) := by
      rw [hB, Int.cast_natCast, ← h_eq_hyp_1912]
      ring
    exact_mod_cast h1
  obtain ⟨W, hW, h_eq_hyp_1750⟩ := complex_analytic_ne_zero_of_diff_lem_2 m MatrixLinearNs1202 MatrixLinearNs1586 hmN
  have hdiff : ∀ k : ι → ℕ, Differentiable ℂ fun s => ∏ i, Ξ i s ^ k i := fun k =>
    by
      convert Differentiable.finset_prod (u := Finset.univ) (fun i _ => (h_step_hyp_60028 i).pow (k i)) using 1
      ext s
      simp [Finset.prod_apply]
  refine ⟨fun s => (∏ i, Ξ i s ^ (n i).toNat) * W s, fun s => ∏ i, Ξ i s ^ (-n i).toNat,
    (hdiff _).mul hW, hdiff _, ⟨2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (h_analytic_order_hyp i 2 (by norm_num))
  · intro s hs
    by_contra h_step_hyp_45128
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h_analytic_order_hyp i s h_step_hyp_45128)) hs
  · intro s hs matrix_eq_lem_1888
    by_contra h_step_hyp_45128
    rcases mul_eq_zero.mp matrix_eq_lem_1888 with h | h
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h_analytic_order_hyp i s h_step_hyp_45128)) h
    · exact (h_eq_hyp_1750 s hs).2 h
  · intro s hs
    have hs0 : (0 : ℝ) < s.re := by linarith
    have h_step_hyp_45128 : s.re ≠ 1 / 2 := by intro h; linarith
    have h_ne_zero_hyp_590 : ∀ i, Ξ i s ≠ 0 := fun i => h_analytic_order_hyp i s h_step_hyp_45128
    have hs1 : s - 1 ≠ 0 := by
      intro h
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    have log_height_finrank_log_le_lem_8 : s ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hs
      linarith
    have val_fld_2938 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have val_fld_4718 : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hPQ := prod_eq_lem_374 (fun i => Ξ i s) h_ne_zero_hyp_590 n
    have hfac : ∏ i, Ξ i s ^ n i = s ^ (m : ℤ) * Complex.Gammaℝ s ^ (MatrixLinearNs1202 : ℤ) * Complex.Gammaℝ (s + 1) ^ (MatrixLinearNs1586 : ℤ) *
        ((s - 1) ^ m * Complex.exp (repSumDef χ s)) := by
      rw [Finset.prod_congr rfl fun i _ => by rw [h_step_hyp_47190 i s hs0],
        sum_prod_eq_lem_170 s (Complex.Gammaℝ s) (Complex.Gammaℝ (s + 1)) log_height_finrank_log_le_lem_8 val_fld_2938 val_fld_4718 (fun i => coreArithmeticDef_2070 (ψ i)) a b
          (fun i => F i s) n, prod_eq_of_sum_lem_56 H ψ n χ hχ m h_mem_hyp_2948 F h_eq_hyp_8116 s hs]
      have e1 : ∑ i, (coreArithmeticDef_2070 (ψ i) : ℤ) * n i = m := by
        rw [← h_mem_hyp_2948]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, (a i : ℤ) * n i = MatrixLinearNs1202 := by
        rw [← h_card_le_hyp_46]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have matrix_linear_eq_lem_9940 : ∑ i, (b i : ℤ) * n i = MatrixLinearNs1586 := by
        rw [← h_step_hyp_11636]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2, matrix_linear_eq_lem_9940]
    have hWs := (h_eq_hyp_1750 s hs0).1
    have hQ : ∏ i, Ξ i s ^ (-n i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h_ne_zero_hyp_590 i)
    simp only [zpow_natCast] at hfac
    dsimp only
    have hu : (s - 1) ^ m ≠ 0 := pow_ne_zero _ hs1
    have hC : s ^ m * Complex.Gammaℝ s ^ MatrixLinearNs1202 * Complex.Gammaℝ (s + 1) ^ MatrixLinearNs1586 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ log_height_finrank_log_le_lem_8) (pow_ne_zero _ val_fld_2938)) (pow_ne_zero _ val_fld_4718)
    rw [show (∏ i, Ξ i s ^ (n i).toNat) * W s / ((∏ i, Ξ i s ^ (-n i).toNat) * (s - 1) ^ m) =
        ((∏ i, Ξ i s ^ (n i).toNat) / ∏ i, Ξ i s ^ (-n i).toNat) * W s / (s - 1) ^ m by
      field_simp, hPQ, hfac, hWs]
    field_simp
  · intro hn s
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show (-n i).toNat = 0 by have := hn i; omega, pow_zero]

end ArtinDedekindLSeries.WittSubspaceNs1140
