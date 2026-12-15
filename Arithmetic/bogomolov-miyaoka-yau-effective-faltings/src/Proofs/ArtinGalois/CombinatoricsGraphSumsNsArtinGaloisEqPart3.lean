import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.ArtinGalois.WittSubspaceLawsNs2NormLeSum

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial EffectiveForm
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

theorem artin_galois_eq_lem_8828 (hL : Val.CoreArithmeticNs134) (hT : IsWittSubspaceExistsPred80) (hV : WittSubspaceVanishingNs2) (hB : ArtinGaloisNs76) : IsNormExistsPred90 := by
  obtain ⟨c₁, t₁, hT⟩ := hT
  refine ⟨fun p => p.1 * (1 + (p.1 * (p.2.2 * p.1) + 1) * 2 ^ (p.1 * (p.2.2 * p.1)) * |c₁ p|),
    by fun_prop, fun N₀ N w => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hT N₀ N w
  refine ⟨N₀ * (1 + (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁|), by rw [e₁], ?_⟩
  clear e₁
  intro K _ _ _ F s b h_subset_hyp_210 IsPolyCoeffNatDegLePred6 hN hw χ r R φ hφ h_step_hyp_29500 h_eq_hyp_6110
  set B₁ : ℝ := (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁| with hB₁
  have h_le_hyp_13314 : 0 ≤ B₁ := by positivity
  set σ : ArtinGaloisStruct462 →+* ℂ := χ.comp (algebraMap ArtinGaloisStruct462 K) with hσ
  let vA : AbsoluteValue ArtinGaloisStruct462 ℝ :=
    { toFun := fun a => ‖χ (algebraMap ArtinGaloisStruct462 K a)‖
      map_mul' := by intro a c; simp only [map_mul, norm_mul]
      nonneg' := fun a => norm_nonneg _
      eq_zero' := by intro a; simp
      add_le' := by intro a c; simp only [map_add]; exact norm_add_le _ _ }
  have h_det_lt_hyp_2 : ∀ a, vA a = ‖σ a‖ := fun a => rfl
  have log_height_abs_le_lem : ∀ j : ℕ, vA j = j := by
    intro j; rw [h_det_lt_hyp_2, map_natCast, Complex.norm_natCast]
  obtain ⟨h_not_hyp_46, hfin, h_lt_hyp_842, -, -⟩ := hL.coreArithmeticDef_992 ArtinGaloisStruct462 K F s b h_subset_hyp_210
  have det_eq_lem_132 := h_subset_hyp_210.two
  have h_le_hyp_5486 := hA₁ K F s b h_subset_hyp_210 IsPolyCoeffNatDegLePred6 hN hw vA φ hφ h_step_hyp_29500
  set T : ℂ := χ F.x with hT
  have h_le_hyp_12414 : ∀ l, T - σ (b l) ≠ 0 := by
    intro l h
    have h' : χ (F.x - algebraMap ArtinGaloisStruct462 K (b l)) = 0 := by rw [map_sub]; exact h
    rw [map_eq_zero] at h'
    apply h_not_hyp_46
    rw [sub_eq_zero.mp h']
    exact isAlgebraic_algebraMap (b l)
  obtain ⟨i₀, -, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image Finset.univ (fun l => ‖T - σ (b l)‖)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i₀, fun ρ hρ => ?_⟩
  have h_le_hyp_10960 : ρ = ‖T - σ (b i₀)‖ := by rw [hρ, map_sub]; rfl
  have h_lt_hyp_894 : 0 < ρ := by rw [h_le_hyp_10960]; exact norm_pos_iff.mpr (h_le_hyp_12414 i₀)
  refine ⟨h_lt_hyp_894, ?_⟩
  have h_step_hyp_9326 : CoreArithmeticNs1634 (fun z : ℂ => ‖z‖) (fun l => σ (b l)) r R := by
    refine ⟨h_eq_hyp_6110.1, fun i j hij => ?_⟩
    have h := h_eq_hyp_6110.2 i j hij
    simp only [← map_sub σ]
    exact h
  have hR : 0 < R := by
    have h := h_eq_hyp_6110.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    linarith [h_eq_hyp_6110.1, h.1, h.2]
  set μ : ℝ := min 1 (min (ρ / r) (R / ρ)) with hμ
  have hμ0 : 0 ≤ μ := by
    have := h_eq_hyp_6110.1
    exact le_min zero_le_one (le_min (by positivity) (by positivity))
  have hμ1 : μ ≤ 1 := min_le_left _ _
  set P : ℝ := ∏ l ∈ Finset.univ.erase i₀, ‖T - σ (b l)‖ with hP
  have hP0 : 0 < P := Finset.prod_pos fun l _ => norm_pos_iff.mpr (h_le_hyp_12414 l)
  set ψ : K := φ * derivDef_8 F b ^ w with hψ
  set L := IntermediateField.adjoin ArtinGaloisStruct462 {F.x} with h_log_abs_hyp_20
  have : CharZero ArtinGaloisStruct462 := inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 L).injective
  have : FiniteDimensional L K := hfin
  set h_step_hyp_62352 : L →+* ℂ := χ.comp (algebraMap L K) with h_step_hyp_15156
  have htv : ∀ i, 1 ≤ i → i ≤ N₀ →
      ‖h_step_hyp_62352 (Algebra.trace L K (ψ ^ i))‖ ≤ B₁ * (P ^ w) ^ i * μ := by
    intro i hi1 convexMeasureDef_912
    obtain ⟨h_eq_hyp_5470, h_step_hyp_61358⟩ := hL.primeDef_30 ArtinGaloisStruct462 K F s b h_subset_hyp_210 w φ hφ i
    set p := mvpoly_poly_eq_lem_4 F (ψ ^ i) with hp
    have zmodDef_48 : h_step_hyp_62352 (Algebra.trace L K (ψ ^ i)) = (p.map σ).eval T := by
      rw [← h_eq_hyp_5470]
      show χ (algebraMap L K (aeval (IntermediateField.AdjoinSimple.gen ArtinGaloisStruct462 F.x) p)) = _
      rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen,
        artin_galois_eq_lem_398]
    have h_eq_hyp_8192 := ((h_le_hyp_5486 i hi1 convexMeasureDef_912).2 log_height_abs_le_lem)
    have h_step_hyp_22750 : MatrixLinearNs44 (fun z : ℂ => ‖z‖) (fun l => σ (b l)) (p.map σ) (w * i) 1 A₁ := by
      intro i' j hj
      have h := h_eq_hyp_8192 i' j hj
      simp only [h_det_lt_hyp_2] at h
      simp only [← map_sub σ]
      rw [norm_eq_lem_104]
      exact h
    have h_mem_hyp_1406 : (p.map σ).eval (σ (b i₀)) = 0 := by
      rw [eval_map, eval₂_at_apply, hV K F s b h_subset_hyp_210 w i hw hi1 φ hφ i₀, map_zero]
    have h_nat_deg_le_hyp_20 : (p.map σ).natDegree ≤ (s - 2) * (w * i) := by
      rw [← mul_assoc]; exact (natDegree_map_le).trans h_step_hyp_61358
    have h_le_hyp_14362 := hB s (w * i) (fun l => σ (b l)) (p.map σ) A₁ r R T i₀ det_eq_lem_132
      (Nat.mul_pos hw hi1) h_step_hyp_9326 h_nat_deg_le_hyp_20 h_mem_hyp_1406 h_step_hyp_22750 (fun l => artin_galois_exists_of_submodule_matrix_lem l (Finset.mem_univ _))
    rw [zmodDef_48]
    have h_step_hyp_14074 : s * (w * i) ≤ N₀ * (w * N₀) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ convexMeasureDef_912)
    have hc : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * A₁ ≤ B₁ := by
      have h1 : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) ≤ (N₀ * (w * N₀) + 1 : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr h_step_hyp_14074
        push_cast at h ⊢
        linarith
      have h2 : (2 : ℝ) ^ (s * (w * i)) ≤ 2 ^ (N₀ * (w * N₀)) :=
        pow_le_pow_right₀ (by norm_num) h_step_hyp_14074
      calc _ ≤ ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * |A₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ B₁ := by
            rw [hB₁]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [← h_le_hyp_10960] at h_le_hyp_14362
    refine le_trans h_le_hyp_14362 ?_
    rw [← pow_mul]
    apply mul_le_mul_of_nonneg_right _ hμ0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hc
  obtain ⟨e, he0, hrec, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := hL.matrix_linear_ne_of_mvpoly_poly_lem L K ψ
  set d := Module.finrank L K with hd
  have h_le_hyp_7720 : d ≤ N₀ := by
    have : deg_ne_lem F = d := rfl
    omega
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := h_lt_hyp_842
  have h_step_hyp_31392 : ∀ j : ℕ, (j : ℂ) * χ (algebraMap L K (e j)) =
      -∑ i ∈ Finset.range j, χ (algebraMap L K (e i)) *
        χ (algebraMap L K (Algebra.trace L K (ψ ^ (j - i)))) := by
    intro j
    have h := congrArg χ (congrArg (algebraMap L K) (hrec j))
    simp only [map_mul, map_natCast, map_neg, map_sum] at h
    exact h
  have h_step_hyp_52158 : χ (algebraMap L K (e 0)) = 1 := by rw [he0, map_one, map_one]
  have h_cont_hyp_52 := norm_le_of_sum_lem_48 (fun j => χ (algebraMap L K (e j)))
    (fun i => χ (algebraMap L K (Algebra.trace L K (ψ ^ i)))) d B₁ (P ^ w) μ h_le_hyp_13314
    (pow_nonneg hP0.le w) hμ0 hμ1 h_step_hyp_52158 h_step_hyp_31392 (fun i h1 h2 => htv i h1 (h2.trans h_le_hyp_7720))
  set u : ℝ := μ ^ ((d : ℝ)⁻¹) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hμ0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  have hud : u ^ d = μ := Real.rpow_inv_natCast_pow hμ0 (by omega)
  have hz : χ ψ ^ d = ∑ j ∈ Finset.range d,
      (-χ (algebraMap L K (e (j + 1)))) * χ ψ ^ (d - (j + 1)) := by
    have h := congrArg χ witt_subspace_prop_of_mvpoly_poly_lem_138
    rw [map_sum, map_zero, Finset.sum_range_succ'] at h
    simp only [Algebra.smul_def, map_mul, map_pow] at h
    rw [he0, map_one, map_one, one_mul, Nat.sub_zero] at h
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h
  have h_le_hyp_3070 : 0 ≤ (1 + B₁) * P ^ w := mul_nonneg (by linarith) (pow_nonneg hP0.le w)
  have hzb := norm_le_of_sum_lem_38 (χ ψ) d core_arithmetic_eq_lem_3242 (fun j => -χ (algebraMap L K (e j)))
    ((1 + B₁) * P ^ w * u) (mul_nonneg h_le_hyp_3070 hu0) (by
      intro j h1 h2
      show ‖-χ (algebraMap L K (e j))‖ ≤ _
      rw [norm_neg]
      calc ‖χ (algebraMap L K (e j))‖ ≤ ((1 + B₁) * P ^ w) ^ j * μ := h_cont_hyp_52 j h1 h2
        _ ≤ ((1 + B₁) * P ^ w) ^ j * u ^ j := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg h_le_hyp_3070 j)
            rw [← hud]
            exact pow_le_pow_of_le_one hu0 hu1 h2
        _ = _ := (mul_pow _ _ _).symm) hz
  have h_step_hyp_28732 : χ (derivDef_8 F b) = ∏ l, (T - σ (b l)) := by
    unfold derivDef_8
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => map_sub χ _ _
  have hnz : ‖χ ψ‖ = ‖χ φ‖ * ρ ^ w * P ^ w := by
    rw [hψ, map_mul, map_pow, norm_mul, norm_pow, h_step_hyp_28732, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← h_le_hyp_10960, mul_pow, mul_assoc]
  have h_eq_hyp_998 : 0 < P ^ w := pow_pos hP0 w
  have h1 : ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := by
    rw [hnz] at hzb
    have e' : (d : ℝ) * ((1 + B₁) * P ^ w * u) = (d * (1 + B₁) * u) * P ^ w := by ring
    rw [e'] at hzb
    exact le_of_mul_le_mul_right hzb h_eq_hyp_998
  have h_le_hyp_13176 : (d : ℝ) ≤ N₀ := by exact_mod_cast h_le_hyp_7720
  have hu' : u ≤ μ ^ (1 / (N₀ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge' hμ0 hμ1 (by positivity)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast core_arithmetic_eq_lem_3242) h_le_hyp_13176
  calc ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := h1
    _ ≤ N₀ * (1 + B₁) * μ ^ (1 / (N₀ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h_le_hyp_13176 (by linarith)) hu' hu0 (by positivity)

end Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2
