module
public import Proofs.ArtinGalois.WittSubspaceNs1112SizesPolynomialRingsEq
public import Proofs.PolynomialRings.WittSubspaceNs1112WittSubspace618
public import Proofs.CoreArithmetic.WittSubspaceNs1112PolynomialRingsFinrank
public import Proofs.AbelianHeights.WittSubspaceNs1112SuppCoeffLe
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsMvpoly
public import Proofs.WittSubspace.LogCotangentWittSubspaceExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs1112
open NumberField Height Module MvPolynomial GeneratedCotangent Arithmetic2.V.EffectiveForm

theorem schemes_curves_prop_lem_8 {g r e n g₂ Gg ArtinGaloisNs636 A B d : ℕ} (hr : r + 1 ≤ g) (h1 : (g + 1) * (g + 1) ≤ g₂ + 1)
    (h2 : (g + 2) * n ≤ A) (h3 : (g + 1) * (n * Gg * d + ArtinGaloisNs636) ≤ B) {hz hs complexAnalyticDef_134 L mvpolyPolyDef_720 h_step_hyp_38604 h_sum_hyp_164 coreArithmeticDef_2286 : ℝ}
    (h_step_hyp_21172 : 0 ≤ hz) (hbc : 0 ≤ complexAnalyticDef_134) (hL : 1 ≤ L) (h_step_hyp_7972 : mvpolyPolyDef_720 ≤ d * Gg) (h_step_hyp_44052 : 0 ≤ mvpolyPolyDef_720) (h_sum_hyp_338 : h_step_hyp_38604 ≤ complexAnalyticDef_134)
    (h_eventually_hyp_130 : h_sum_hyp_164 ≤ n * h_step_hyp_38604 + (1 / (g₂ + 1 : ℝ) * hz + n * (complexAnalyticDef_134 + mvpolyPolyDef_720) + ArtinGaloisNs636 * L))
    (hS : coreArithmeticDef_2286 ≤ (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (complexAnalyticDef_134 + mvpolyPolyDef_720) + ArtinGaloisNs636 * L))
    (hsplit : e * hz - hs ≤ h_sum_hyp_164 + coreArithmeticDef_2286) :
    (e - 1 / (g + 1) : ℝ) * hz ≤ hs + A * complexAnalyticDef_134 + B * L := by
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have hg2 : (0 : ℝ) < g₂ + 1 := by positivity
  have hR : (r : ℝ) + 2 ≤ g + 1 := by exact_mod_cast (by omega : r + 2 ≤ g + 1)
  have h_eq_hyp_8490 : ((g : ℝ) + 1) * (g + 1) ≤ g₂ + 1 := by exact_mod_cast h1
  have h2' : ((g : ℝ) + 2) * n ≤ A := by exact_mod_cast h2
  have h_eq_hyp_9622 : ((g : ℝ) + 1) * (n * Gg * d + ArtinGaloisNs636) ≤ B := by exact_mod_cast h3
  have h_le_hyp_4022 : (0 : ℝ) ≤ L := by linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_ne_zero_hyp_1754 : 0 ≤ 1 / (g₂ + 1 : ℝ) * hz + n * (complexAnalyticDef_134 + mvpolyPolyDef_720) + ArtinGaloisNs636 * L :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) h_step_hyp_21172) (mul_nonneg core_arithmetic_le_lem_1142 (add_nonneg hbc h_step_hyp_44052)))
      (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4022)
  have f2 : (n : ℝ) * h_step_hyp_38604 ≤ n * complexAnalyticDef_134 := mul_le_mul_of_nonneg_left h_sum_hyp_338 core_arithmetic_le_lem_1142
  have linear_recurrence_eq_lem_228 : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (complexAnalyticDef_134 + mvpolyPolyDef_720) + ArtinGaloisNs636 * L) ≤
      (g + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (complexAnalyticDef_134 + mvpolyPolyDef_720) + ArtinGaloisNs636 * L) := mul_le_mul_of_nonneg_right hR h_ne_zero_hyp_1754
  have linear_recurrence_eq_lem_360 : ((g : ℝ) + 1) / (g₂ + 1) * hz ≤ 1 / (g + 1) * hz := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_hyp_21172
    rw [div_le_div_iff₀ hg2 hg1]
    linarith
  have linear_recurrence_iff_lem_14 : ((g : ℝ) + 2) * n * complexAnalyticDef_134 ≤ A * complexAnalyticDef_134 := mul_le_mul_of_nonneg_right h2' hbc
  have linear_recurrence_eq_lem_320 : mvpolyPolyDef_720 ≤ d * Gg * L := h_step_hyp_7972.trans (le_mul_of_one_le_right (by positivity) hL)
  have h_le_hyp_14674 : ((g : ℝ) + 1) * n * mvpolyPolyDef_720 ≤ (g + 1) * n * (d * Gg * L) :=
    mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_320 (mul_nonneg hg1.le core_arithmetic_le_lem_1142)
  have h_le_hyp_6588 : ((g : ℝ) + 1) * (n * Gg * d + ArtinGaloisNs636) * L ≤ B * L := mul_le_mul_of_nonneg_right h_eq_hyp_9622 h_le_hyp_4022
  have e1 : (e - 1 / (g + 1) : ℝ) * hz = e * hz - 1 / (g + 1) * hz := by ring
  have e2 : (g + 1 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (complexAnalyticDef_134 + mvpolyPolyDef_720) + ArtinGaloisNs636 * L) =
      (g + 1) / (g₂ + 1) * hz + (g + 1) * n * complexAnalyticDef_134 + (g + 1) * n * mvpolyPolyDef_720 + (g + 1) * ArtinGaloisNs636 * L := by ring
  have matrix_linear_eq_lem_9940 : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (complexAnalyticDef_134 + mvpolyPolyDef_720) + ArtinGaloisNs636 * L) =
      (1 / (g₂ + 1 : ℝ) * hz + n * (complexAnalyticDef_134 + mvpolyPolyDef_720) + ArtinGaloisNs636 * L) + (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (complexAnalyticDef_134 + mvpolyPolyDef_720) + ArtinGaloisNs636 * L) := by
    ring
  have matrix_linear_eq_lem_662 : ((g : ℝ) + 2) * n * complexAnalyticDef_134 = n * complexAnalyticDef_134 + (g + 1) * n * complexAnalyticDef_134 := by ring
  have matrix_linear_eq_lem_8308 : ((g : ℝ) + 1) * n * (d * Gg * L) + (g + 1) * ArtinGaloisNs636 * L = (g + 1) * (n * Gg * d + ArtinGaloisNs636) * L := by ring
  rw [e1]
  linarith

theorem witt_subspace_prop_lem_340 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (hT : PolynomialRingsNs54 G) (h_step_hyp_6276 : IsMvpolyPolyExistsPred276 G)
    (h_step_hyp_36616 : IsMvpolyPolyExistsPred280 G) (h_step_hyp_5928 : IsMvpolyPolyEqPred30 G) (h_step_hyp_41416 : IsMvpolyPolyNeZeroPred50 G)
    (h_step_hyp_18370 : IsMvpolyPolyCardLePred10 G (wittSubspaceDef_390 G)) : IsMvpolyPolyEqPred44 G' (wittSubspaceDef_390 G') := by
  intro g k _ _ θ r ι _ ρ hρ ω PolynomialRingsNs712 mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 h_step_hyp_17138 K _ _ o ξ hg h_zmod_eq_hyp_14 ι' _ σ e hσ hcard h_ne_zero_hyp_1246 h_step_hyp_55714 hno
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h_step_hyp_55074 : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hlt : ∀ b, b < G b := (core_arithmetic_eq_lem_4820 G h_step_hyp_55074).1
  obtain ⟨hb1, hb2, h_mem_hyp_4052, -, h_le_hyp_14844, h_step_hyp_34224, h_le_hyp_9744, h_eq_hyp_462, h_step_hyp_34044, h_coeff_hyp_44, -, -⟩ := polynomial_rings_prop_of_finrank_lem matrix_eq_zero_lem_168 g 0
  have h_step_hyp_53530 : r + 1 ≤ g := h_step_hyp_17138.2.2.2.1
  have h_le_hyp_5914 : Fintype.card ι ≤ g := h_step_hyp_17138.2.2.1
  have h_step_hyp_59752 : ξ o = 1 := hg.1.2.1
  have matrix_linear_eq_lem_662 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  have matrix_linear_eq_lem_8308 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have h_eq_hyp_5750 : G (G^[6] g) = G^[7] g := (Function.iterate_succ_apply' G 6 g).symm
  have artin_galois_eq_lem_10278 : g + 1 ≤ G^[4] g := h_le_hyp_14844
  have coreArithmeticDef_2204 : g ≤ G^[3] g := hb1.trans hb2
  have artin_galois_eq_lem_4184 : G^[6] g ≤ G' g := by
    have := hlt (G^[6] g)
    rw [h_eq_hyp_5750] at this
    exact this.le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h_coeff_hyp_44)
  obtain ⟨Φ, T, hΦ₁⟩ := h_step_hyp_36616 g k θ r ι ρ hρ ω PolynomialRingsNs712 mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 h_step_hyp_17138 K o ξ hg
  have hΦ : Φ.PolynomialRingsNs1340 (G^[3] g) (fun _ : Unit => θ) ∅ T := artin_galois_prop_lem_2314 hΦ₁ hb2
  set y := polynomialRingsDef_1208 (fun _ : Unit => θ) ∅ ξ T with hy
  choose σ' h_step_hyp_28720 hσ' using h_ne_zero_hyp_1246
  have h_mem_hyp_918 : ∀ i, IsMvpolyPolyMvpolyExistsPred8 (G^[3] g) (fun _ : Unit => θ) (σ i) := fun i => by
    obtain ⟨p, hp, he⟩ := artin_galois_eq_of_mvpoly_poly_lem_236 ⟨σ' i, h_step_hyp_28720 i, hσ' i⟩
    exact ⟨p, witt_subspace_prop_of_mvpoly_poly_lem_190 coreArithmeticDef_2204 hp, he⟩
  obtain ⟨i₀, hi₀⟩ := WittSubspaceNs620.witt_subspace_exists_of_mvpoly_poly_lem ω hno h_step_hyp_59752
  have he : e ≤ g := by
    have coeff_ne_zero_of_val_lem : σ i₀ ≠ 0 := fun h0 => hi₀ (by rw [h0, map_zero])
    rw [← (hσ i₀).totalDegree coeff_ne_zero_of_val_lem, ← hσ' i₀]
    exact (tot_deg_le_of_mvpoly_poly_lem_114 θ _).trans (h_step_hyp_28720 i₀).1
  have h_finrank_hyp_70 : Fintype.card (↥(∅ : Finset Unit) ⊕ ↥T) ≤ G^[4] g := by
    have : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
    simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Finset.card_empty, zero_add]
    omega
  obtain ⟨h, hh, infPlaceFinPlaceDiscrDef, matrix_linear_exists_lem_288⟩ := mvpoly_poly_ne_zero_lem_8 h_step_hyp_6276 h_step_hyp_17138.1 hg.2.1 y hΦ.2.2.2.2.1 (G^[4] g) h_finrank_hyp_70 (by omega)
    (artin_galois_prop_lem_3028 (by omega) (artin_galois_prop_of_mvpoly_poly_lem_72 h_step_hyp_17138.2.1 y))
    (fun l => artin_galois_prop_lem_3028 h_mem_hyp_4052 (hΦ.2.2.2.2.2.2 l).1)
  obtain ⟨H, m, h_step_hyp_60686, h_step_hyp_15384, h_step_hyp_12052⟩ := mvpoly_poly_exists_lem_282 o h hh
  rw [matrix_linear_eq_lem_8308] at h_step_hyp_60686
  set q' : MvPolynomial (Option (Fin (r + 1))) ℤ := X (some o) * H with hq'
  have h_step_hyp_59358 : Bounded2 (G^[6] g) q' :=
    witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_9744 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (some o)) h_step_hyp_60686)
  set q : MvPolynomial (Fin (r + 1)) k := specialise θ q' with h_step_hyp_4582
  have h_step_hyp_14030 : q = X o * specialise θ H := by
    simp only [h_step_hyp_4582, hq', specialise, map_mul, aeval_X, Option.elim]
  have hqhom : q.IsHomogeneous (1 + m) := by
    rw [h_step_hyp_14030]
    exact (isHomogeneous_X k o).mul (h_step_hyp_15384 k θ)
  have h_eq_hyp_4006 : aeval ξ q ≠ 0 := by
    rw [h_step_hyp_14030, map_mul, aeval_X, h_step_hyp_59752, one_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1264, h_step_hyp_12052 K _ ξ h_step_hyp_59752]
    exact infPlaceFinPlaceDiscrDef
  have hcos := h_step_hyp_18370 (G^[6] g) k θ r ι Unit ρ hρ ω PolynomialRingsNs712 mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 (artin_galois_prop_of_mvpoly_poly_lem_292 h_step_hyp_17138 (by omega)) (fun _ => q)
    (fun _ => ⟨_, hqhom⟩) (by simp only [Fintype.card_unit]; omega) (fun _ => ⟨q', h_step_hyp_59358, rfl⟩)
  refine ⟨q, 1 + m, ⟨q', witt_subspace_prop_of_mvpoly_poly_lem_190 artin_galois_eq_lem_4184 h_step_hyp_59358, rfl⟩, hqhom, h_eq_hyp_4006, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_hyp_1774, h_le_hyp_14040⟩ := polynomial_rings_prop_of_finrank_lem matrix_eq_zero_lem_168 g (finrank ℚ F)
  have hbc := ω.abelian_heights_le_of_mvpoly_poly_lem_22 z
  have hL := PolynomialRingsNs1216.discr_log_abs_le_lem_26 F
  have h_step_hyp_52662 := logHeight_nonneg z
  have h_log_height_eq_hyp := logHeight_nonneg fun i => aeval z (σ i)
  by_cases hqz : aeval z q = 0
  · have hon : P.ArtinGaloisNs2186 fun _ : Unit => q := (PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hcos F E z P hP hon with h' | h'
    · exact Or.inl h'
    · right
      unfold wittSubspaceDef_390 at h' ⊢
      rw [h_eq_hyp_5750] at h'
      have linear_recurrence_eq_lem_486 : (e : ℝ) * logHeight z ≤ (g : ℝ) * (G^[7] g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z +
          G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul (by exact_mod_cast he) h' h_step_hyp_52662 (Nat.cast_nonneg _)
      have c1 : ((g * G^[7] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_coeff_hyp_44
      have c2 : ((g * G (G^[6] g + finrank ℚ F) : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast h_le_hyp_14040
      push_cast at c1 c2
      have linear_recurrence_eq_lem_500 : (g : ℝ) * (G^[7] g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|))
          ≤ G' g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right c1 hbc) (mul_le_mul_of_nonneg_right c2 (by linarith))
      have linear_recurrence_eq_lem_320 : 0 ≤ 1 / (g + 1 : ℝ) * logHeight z := mul_nonneg (by positivity) h_step_hyp_52662
      nlinarith
  · right
    have h_coeff_ne_hyp : z o ≠ 0 := fun h0 => hqz (by rw [h_step_hyp_14030]; simp only [map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self h_coeff_ne_hyp
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact WittSubspaceNs620.artin_galois_eq_zero_of_mvpoly_poly_lem_42 ω hρ hg z hzρ h_coeff_ne_hyp
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, WittSubspaceNs620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_coeff_ne_hyp)) hqz
    have hxh : aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 := by
      rw [← h_step_hyp_12052 F _ x hxo, ← polynomial_rings_eq_of_mvpoly_poly_lem_1264]
      intro h0
      exact hxq (by rw [h_step_hyp_14030, map_mul, h0, mul_zero])
    obtain ⟨wittSubspaceDef_942, hD, h_step_hyp_13444, h_step_hyp_2670⟩ := matrix_linear_exists_lem_288 F x hspec hxh
    have hD' : IsTendstoExistsPred6 (G (G^[3] g)) y wittSubspaceDef_942 := by rw [matrix_linear_eq_lem_662]; exact hD
    have hmem : ∀ a, AlgOfSize (G^[4] g) y a → a ∈ wittSubspaceDef_942.A := fun a ha => (hD a ha).1
    have h_step_hyp_13372 : algebraMap k K θ ∈ wittSubspaceDef_942.A := hmem _ (artin_galois_prop_lem_3028 (by omega) (artin_galois_prop_of_mvpoly_poly_lem_72 h_step_hyp_17138.2.1 y))
    have h_mem_hyp_3902 : ∀ l, ξ l ∈ wittSubspaceDef_942.A := fun l => hmem _ (artin_galois_prop_lem_3028 h_mem_hyp_4052 (hΦ.2.2.2.2.2.2 l).1)
    have h_step_hyp_37382 : ∀ i, wittSubspaceDef_942.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => by
      rw [← hσ' i, (artin_galois_mem_of_mvpoly_poly_lem_78 wittSubspaceDef_942 h_step_hyp_13372 h_step_hyp_13444 ξ h_mem_hyp_3902 (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise θ (σ' i))) (funext h_step_hyp_2670)
    have hsize : ∀ b, ξ b ≠ 0 → ∀ p, IsMvpolyPolyMvpolyExistsPred8 g (fun _ : Unit => θ) p →
        AlgOfSize (G^[3] g) y (aeval (fun l => ξ l / ξ b) p) := fun b hb p hp =>
      CoreArithmeticNs2600.artin_galois_prop_of_mvpoly_poly_lem_342 hT h_step_hyp_55074 hΦ₁ hb (artin_galois_prop_of_mvpoly_poly_lem_288 hb1 hp)
    have h_step_hyp_29082 : aeval x (σ i₀) ≠ 0 := by
      have hs := hsize o (by rw [h_step_hyp_59752]; exact one_ne_zero) _ (artin_galois_eq_of_mvpoly_poly_lem_236 ⟨σ' i₀, h_step_hyp_28720 i₀, hσ' i₀⟩)
      have h_step_hyp_30254 : (fun l => ξ l / ξ o) = ξ := funext fun l => by rw [h_step_hyp_59752, div_one]
      rw [h_step_hyp_30254] at hs
      rw [← h_step_hyp_37382]
      exact (hD _ (artin_galois_prop_lem_3028 h_mem_hyp_4052 hs)).2 hi₀
    have h_step_hyp_260 : ∀ b, x b ≠ 0 → ξ b ≠ 0 ∧ ∀ l, ξ l / ξ b ∈ wittSubspaceDef_942.A ∧ wittSubspaceDef_942.val (ξ l / ξ b) = x l / x b := by
      intro b hxb
      have h_mem_hyp_2296 : ξ b ≠ 0 := fun h0 => hxb (by simpa using hspec (X b) (by simpa using h0))
      refine ⟨h_mem_hyp_2296, fun l => ?_⟩
      have hA : ξ l / ξ b ∈ wittSubspaceDef_942.A := hmem _ (by rw [← matrix_linear_eq_lem_662]; exact CoreArithmeticNs2600.polynomial_rings_prop_lem_174 hT hΦ h_mem_hyp_2296 l)
      refine ⟨hA, ?_⟩
      have hm := WittSubspaceNs620.artin_galois_mem_lem_24 wittSubspaceDef_942 hA (h_mem_hyp_3902 b)
      rw [div_mul_cancel₀ _ h_mem_hyp_2296, h_step_hyp_2670, h_step_hyp_2670] at hm
      rw [eq_div_iff hxb]
      exact hm.symm
    have h_ne_zero_hyp_68 : ∀ b, x b ≠ 0 → ∀ i, wittSubspaceDef_942.val (aeval (fun l => ξ l / ξ b) (σ i)) =
        aeval (fun l => x l / x b) (σ i) := fun b hxb i => by
      obtain ⟨-, hc⟩ := h_step_hyp_260 b hxb
      rw [← hσ' i, (artin_galois_mem_of_mvpoly_poly_lem_78 wittSubspaceDef_942 h_step_hyp_13372 h_step_hyp_13444 _ (fun l => (hc l).1) (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise θ (σ' i))) (funext fun l => (hc l).2)
    obtain ⟨T₀, S, mvpolyPolyDef_574, hT₀, hS, hsplit⟩ := WittSubspaceNs620.coprime_exists_of_sum_lem ω σ hσ x hxo i₀ h_step_hyp_29082
    have h_eventually_hyp_130 := h_step_hyp_5928 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ h_zmod_eq_hyp_14 ι' σ e hσ (hcard.trans coreArithmeticDef_2204) h_mem_hyp_918
      hno F wittSubspaceDef_942 hD' T₀
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero h_coeff_ne_hyp)
    have h_log_height_hyp_24 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, WittSubspaceNs620.polynomial_rings_eq_of_mvpoly_poly_lem_662 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero h_coeff_ne_hyp))
    have h_step_hyp_29728 : ω.IsPrimeSpectrumIdealNormIdealExistsPred14 x = ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := by
      rw [hxs]
      exact WittSubspaceNs620.artin_galois_eq_lem_3098 ω z (inv_ne_zero h_coeff_ne_hyp)
    have h_cont_hyp_52 : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := by
      have h := PolynomialRingsNs1850.fin_place_ideal_norm_le_of_sum_lem ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      rw [← h_step_hyp_29728]
      exact e1.symm.le.trans (by convert h)
    simp only [IsFinrankSumExistsPred, PolynomialRingsNs1216.mvpolyPolyDef_786, h_step_hyp_2670, h_step_hyp_37382, h_step_hyp_13444, matrix_linear_eq_lem_662, Fintype.sum_unique] at h_eventually_hyp_130
    rw [hhx, h_step_hyp_29728] at h_eventually_hyp_130
    rw [hhx, h_log_height_hyp_24] at hsplit
    set ComplexAnalyticNs18 : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ x b ≠ 0 with hBs
    have h_eq_hyp_5226 : ∀ w ∈ S, mvpolyPolyDef_574 w ∈ ComplexAnalyticNs18 := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    set IsConvexMeasureIffPred6 : ℝ := ω.mvpolyPolyDef_786 G (G^[3] g) (fun _ : Unit => wittSubspaceDef_942.val (algebraMap k K θ)) fun l => wittSubspaceDef_942.val (ξ l) with h_le_hyp_7238
    have hint : ∀ b ∈ ComplexAnalyticNs18, ∑ w ∈ S.filter (fun w => mvpolyPolyDef_574 w = b),
        -Real.log (⨆ i, w (aeval (fun l => x l / x (mvpolyPolyDef_574 w)) (σ i))) ≤ IsConvexMeasureIffPred6 := by
      intro b hb
      obtain ⟨hΛ, hxb⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨h_mem_hyp_2296, hc⟩ := h_step_hyp_260 b hxb
      have hI := h_step_hyp_41416 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ b hΛ h_mem_hyp_2296 ι' σ (hcard.trans coreArithmeticDef_2204)
        (fun i => hsize b h_mem_hyp_2296 _ (artin_galois_eq_of_mvpoly_poly_lem_236 ⟨σ' i, h_step_hyp_28720 i, hσ' i⟩))
        (WittSubspaceNs620.artin_galois_prop_of_mvpoly_poly_lem_34 ω hρ hg.1 Φ h_step_hyp_55714 hΛ h_mem_hyp_2296) F wittSubspaceDef_942 hD' (S.filter fun w => mvpolyPolyDef_574 w = b)
        (fun w hw l => by
          obtain ⟨h_step_hyp_60128, h_step_hyp_22396⟩ := Finset.mem_filter.1 hw
          rw [(hc l).2, ← h_step_hyp_22396]
          exact (hS w h_step_hyp_60128).2.2.1 l)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw => ?_) hI
      rw [(Finset.mem_filter.1 hw).2]
      simp only [h_ne_zero_hyp_68 b hxb]
    have h_log_sum_mem_hyp_26 : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (mvpolyPolyDef_574 w)) (σ i))) ≤ (r + 1) * IsConvexMeasureIffPred6 := by
      rw [← Finset.sum_fiberwise_of_maps_to h_eq_hyp_5226]
      refine (Finset.sum_le_sum hint).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h_ne_zero_hyp_1754 : 0 ≤ IsConvexMeasureIffPred6 := by
        have a1 := logHeight_nonneg (fun l => wittSubspaceDef_942.val (ξ l))
        have a2 := ω.abelian_heights_le_of_mvpoly_poly_lem_22 (fun l => wittSubspaceDef_942.val (ξ l))
        have a3 : 0 ≤ ∑ _j : Unit, logHeight₁ (wittSubspaceDef_942.val (algebraMap k K θ)) :=
          Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
        have hL' := PolynomialRingsNs1216.discr_log_abs_le_lem_26 F
        simp only [h_le_hyp_7238, PolynomialRingsNs1216.mvpolyPolyDef_786]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) a1) (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg a2 a3))) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have h_step_hyp_24332 : (ComplexAnalyticNs18.card : ℝ) ≤ r + 1 := by
        have : ComplexAnalyticNs18.card ≤ r + 1 := (Finset.card_le_univ ComplexAnalyticNs18).trans (by simp)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right h_step_hyp_24332 h_ne_zero_hyp_1754
    have h_step_hyp_16676 : IsConvexMeasureIffPred6 = 1 / ((G^[3] g : ℕ) + 1 : ℝ) * logHeight z +
        (G^[4] g : ℕ) * (ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + logHeight₁ (algebraMap k F θ)) +
        (G (G^[3] g + finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
      simp only [h_le_hyp_7238, PolynomialRingsNs1216.mvpolyPolyDef_786, h_step_hyp_2670, h_step_hyp_13444, matrix_linear_eq_lem_662, Fintype.sum_unique]
      rw [hhx, h_step_hyp_29728]
    rw [h_step_hyp_16676] at h_log_sum_mem_hyp_26
    exact schemes_curves_prop_lem_8 (n := G^[4] g) (g₂ := G^[3] g) (Gg := G g) (ArtinGaloisNs636 := G (G^[3] g + finrank ℚ F)) (A := G' g)
      (B := wittSubspaceDef_390 G' g (finrank ℚ F)) (d := finrank ℚ F) h_step_hyp_53530 h_step_hyp_34224 h_step_hyp_34044 (by unfold wittSubspaceDef_390; exact h_step_hyp_1774) h_step_hyp_52662 hbc hL
      (log_height_finrank_le_lem_36 hT h_step_hyp_17138.2.1 F) (zero_le_logHeight₁ _) h_cont_hyp_52 h_eventually_hyp_130 h_log_sum_mem_hyp_26 hsplit

end Corollaries.LogCotangent.WittSubspaceNs1112
