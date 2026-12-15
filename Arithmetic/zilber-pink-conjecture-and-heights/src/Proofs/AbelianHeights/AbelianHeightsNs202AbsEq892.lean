import Mathlib
import Proofs.ArtinGalois.GArtinGalois778
import Proofs.CoreArithmetic.MatrixLinearNs1640CoreArithmeticEqPart3
import Proofs.CoreArithmetic.MatrixLinearNs1640CoreArithmeticEqPart4
import Proofs.ArtinGalois.ArtinGaloisMainNs2MainArtinGaloisEq
import Proofs.CoreArithmetic.MatrixLinearNs1640CoreArithmeticEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs1640CoreArithmeticEq
import Proofs.WittSubspace.MatrixLinearNs1640WittSubspaceLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.AbelianHeightsNs202

open AbelianHeightsNs446 AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs524

noncomputable section

theorem abs_eq_lem_892 : PolynomialRingsNs360.G.FinrankStruct150 := by
  intro K _ _ W _ N l h_step_hyp_4362 hno hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, h_le_hyp_8582, K1, _, _, h_step_hyp_53702, l1, r, val_fld_1682, hg, core_arithmetic_eq_lem_3242⟩ := artin_galois_eq_lem_9914 K W N l h_step_hyp_4362 hst hN
  have h_step_hyp_60428 : affineHeight l1 = affineHeight l := by
    rw [← core_arithmetic_eq_lem_4716 K1 ℂ h_step_hyp_53702 l1, val_fld_1682, core_arithmetic_eq_lem_4716 _ ℂ ι l]
  have hnn : 0 ≤ affineHeight l := abelian_heights_le_lem_846 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have h_finrank_le_hyp_132 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_le_hyp_11796 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h_log_le_hyp_632 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h_le_hyp_11796
  have h_log_hyp_398 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have core_arithmetic_eq_lem_23628 := log_lt_lem_10
  have hH : 26 ≤ 3 * affineHeight l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_log_hyp_398]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * affineHeight l + 26 * Real.log (6 * (N : ℝ))) ≤
      (logDef_20 (Module.finrank ℚ K) (affineHeight l) N : ℝ) := Nat.le_ceil _
  have infPlaceFinPlaceDiscrDef : tensorLiouvilleDef_12 l1 Λ.N = 3 * affineHeight l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [tensorLiouvilleDef_12, h_step_hyp_60428, h_le_hyp_8582]
  generalize hℓ : logDef_20 (Module.finrank ℚ K) (affineHeight l) N = ℓ at hceil ⊢
  have h_le_hyp_5890 : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have prop_fld_20 : 46000 ≤ ℓ := by exact_mod_cast h_le_hyp_5890
  have h_step_hyp_54196 : 1000 * (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N ≤ ℓ := by
    rw [infPlaceFinPlaceDiscrDef]; nlinarith
  have h_eq_hyp_7622 : Height.logHeight (abelianHeightsDef_556 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ tensorLiouvilleDef_12 l1 Λ.N := by
    have := core_arithmetic_eq_lem_15682 (ι l) Λ K1 h_step_hyp_53702 l1 r val_fld_1682 hg
    rw [infPlaceFinPlaceDiscrDef]; rw [h_le_hyp_8582, h_step_hyp_60428] at this
    rw [h_log_hyp_398]; linarith
  obtain ⟨F, hF0, h_le_hyp_9360, h_irred_hyp_62⟩ := core_arithmetic_eq_lem_18924 (ι l) Λ ℓ K1 h_step_hyp_53702 l1 r val_fld_1682 hg h_eq_hyp_7622 h_step_hyp_54196 prop_fld_20
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have h_mvpoly_poly_hyp_30 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have h_step_hyp_29088 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < abelianHeightsDef_396 ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (h_le_hyp_9360 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have h_step_hyp_45128 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n :=
    hno l h_step_hyp_4362 ι Λ.L1 Λ.logExpDef_12
  have IsConvexMeasureExistsPred82 := core_arithmetic_eq_lem_5184 (ι l) Λ (abelianHeightsDef_396 ℓ) (CoreArithmeticNs1994 ℓ) (abelian_heights_le_lem_378 ℓ (by omega)) _ h_mvpoly_poly_hyp_30 h_step_hyp_29088 h_irred_hyp_62 h_step_hyp_45128
  rw [h_le_hyp_8582] at IsConvexMeasureExistsPred82
  exact IsConvexMeasureExistsPred82.trans (convex_measure_le_lem_52 ℓ (by omega))

theorem finrank_le_lem_302 (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hno : PolynomialRingsNs360.G.IsArtinGaloisExistsPred338 W) (hst : IsAbelianHeightsExistsPred120 W N) :
    (N : ℝ) ≤ abelianHeightsDef_78 * ((Module.finrank ℚ K : ℝ) * (1 + affineHeight W.j)) ^ abelianHeightsDef_546 := by
  obtain ⟨l, h_step_hyp_4362⟩ := WittSubspaceNs576.artin_galois_prop_lem_1264 W
  have := WittSubspaceNs576.polynomial_rings_iff_lem_452 _ _ _ _ Module.finrank_pos (WittSubspaceNs576.witt_subspace_le_lem_930 _)
    (witt_subspace_eq_lem_2756 K W l h_step_hyp_4362) (abs_eq_lem_892 K W N l h_step_hyp_4362 hno hst)
  unfold abelianHeightsDef_78 abelianHeightsDef_546
  exact this

theorem abelian_heights_le_lem_588 : PolynomialRingsNs360.G.IsFinrankLePred48 := by
  intro A B hA hU K _ _ W _ N hno hS
  have hc : (1 : ℝ) ≤ abelianHeightsDef_78 := by unfold abelianHeightsDef_78; exact one_le_pow₀ (by norm_num)
  have hκ : (1 : ℝ) ≤ abelianHeightsDef_546 := by unfold abelianHeightsDef_546; norm_num
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h_finrank_le_hyp_106 : (1024 : ℝ) ≤ (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast abelian_heights_le_lem_1120 hA B hd
  have hdk := AbelianHeightsNs446.F.ArtinGaloisNs1472.abs_le_lem_2072 hA B (Module.finrank ℚ K)
  have h_eq_hyp_2712 := finrank_le_lem_302 K W N hno hS
  have h_step_hyp_49946 := AbelianHeightsNs446.CoreArithmeticNs3310.core_arithmetic_eq_lem_21326 A B hA hU K W N hS
  generalize abelianHeightsDef_78 = c at hc h_eq_hyp_2712 ⊢
  generalize abelianHeightsDef_546 = κ at hκ h_eq_hyp_2712 ⊢
  generalize linear_recurrence_eq_lem_486 = e at h_step_hyp_49946 ⊢
  set k : ℝ := (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have deriv_coeff_nat_deg_le_lem_6 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [deriv_coeff_nat_deg_le_lem_6]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_step_hyp_49946 with h1 | h2
  · have h_eq_hyp_8490 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have IsConvexMeasureExistsPred82 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have matrix_linear_le_lem_2088 : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans matrix_linear_le_lem_2088
    have val_fld_588 : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans IsConvexMeasureExistsPred82
    have hZ2 := Real.self_le_rpow_of_one_le val_fld_588 (by linarith : (1 : ℝ) ≤ 2 * κ)
    have norm_le_lem_26 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have infPlaceFinPlaceDiscrDef : 0 ≤ affineHeight W.j := AbelianHeightsNs446.F.ArtinGaloisNs1472.witt_subspace_le_lem_930 _
    exact AbelianHeightsNs446.F.ArtinGaloisNs1472.artin_galois_le_of_log_lem_4 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX
      (by positivity) hdk infPlaceFinPlaceDiscrDef h2 h_eq_hyp_2712

theorem abelian_heights_eq_lem_2378 : PolynomialRingsNs360.G.ArtinGaloisStruct302 := by
  intro K _ _ W _ l' h_step_hyp_4362
  obtain ⟨ConvexMeasureNs1758, h_step_hyp_35444⟩ := h_step_hyp_4362
  have e1 : (AbelianHeightsNs446.CoreArithmeticNs2748 l').c₄ = (↑ConvexMeasureNs1758.u⁻¹ : AlgebraicClosure K) ^ 4 *
      algebraMap K (AlgebraicClosure K) W.c₄ := by
    rw [← h_step_hyp_35444, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_c₄]
  have e2 : (AbelianHeightsNs446.CoreArithmeticNs2748 l').Δ = (↑ConvexMeasureNs1758.u⁻¹ : AlgebraicClosure K) ^ 12 *
      algebraMap K (AlgebraicClosure K) W.Δ := by
    rw [← h_step_hyp_35444, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ]
  have hu : (↑ConvexMeasureNs1758.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  have hΔ : algebraMap K (AlgebraicClosure K) W.Δ ≠ 0 :=
    (map_ne_zero _).2 W.isUnit_Δ.ne_zero
  rw [e1, e2, WeierstrassCurve.j, map_mul, map_pow]
  simp only [Units.val_inv_eq_inv_val, map_inv₀, WeierstrassCurve.coe_Δ']
  field_simp

end

end PolynomialRingsNs360.G.AbelianHeightsNs202

namespace PolynomialRingsNs360.G

theorem abelian_heights_eq_lem_1590 : ArtinGaloisStruct302 := AbelianHeightsNs202.abelian_heights_eq_lem_2378

theorem abelian_heights_eq_lem_1266 : FinrankStruct150 := AbelianHeightsNs202.abs_eq_lem_892

theorem abelian_heights_eq_lem_2512 : IsFinrankLePred48 := AbelianHeightsNs202.abelian_heights_le_lem_588

end PolynomialRingsNs360.G
