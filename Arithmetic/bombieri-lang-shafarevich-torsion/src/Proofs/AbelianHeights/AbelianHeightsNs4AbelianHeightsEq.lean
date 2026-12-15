import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs500CoreArithmeticMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs500WittSubspaceEq
import Proofs.ArtinGalois.CoreArithmeticNs2522DiscrLogLe

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 Finset

namespace CoreArithmeticNs500

theorem abelian_heights_eq_lem_1868 {ι : Type} {σ : RingAut ℂ} {v w : ι → ℂ} {c : ℂ} (c₀ : c ≠ 0) (core_arithmetic_eq_lem_15176 : v = c • w)
    (hw : ∀ b, σ (w b) = w b) : ∃ κ : ℂ, σ ∘ v = κ • v :=
  ⟨σ c / c, funext fun b => by
    simp only [core_arithmetic_eq_lem_15176, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hw]
    field_simp⟩

theorem log_sum_le_lem_124 (S T : Finset ℕ) :
    ∑ p ∈ S ∪ T, Real.log p ≤ ∑ p ∈ S, Real.log p + ∑ p ∈ T, Real.log p := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)

theorem abelian_heights_le_lem_420 {e C : ℕ → ℕ → ℕ} {d t g k : ℕ} (hg : g ≤ t) (hk : k ≤ t) :
    (coreArithmeticDef_1352 (abelianHeightsDef_752 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * coreArithmeticDef_1530 g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * abelianHeightsDef_752 g k d + 2) * coreArithmeticDef_522 e C g (2 * coreArithmeticDef_1530 g) (abelianHeightsDef_752 g k d)) *
        (abelianHeightsDef_752 g k d * (2 * coreArithmeticDef_1530 g) ^ 2) + abelianHeightsDef_752 g k d ≤ sumDef_154 e C d t := by
  let f : ℕ → ℕ → ℕ := fun g k =>
    (coreArithmeticDef_1352 (abelianHeightsDef_752 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * coreArithmeticDef_1530 g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * abelianHeightsDef_752 g k d + 2) * coreArithmeticDef_522 e C g (2 * coreArithmeticDef_1530 g) (abelianHeightsDef_752 g k d)) *
        (abelianHeightsDef_752 g k d * (2 * coreArithmeticDef_1530 g) ^ 2) + abelianHeightsDef_752 g k d
  have e : sumDef_154 e C d t = ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k := rfl
  rw [e]
  exact (Finset.single_le_sum (f := fun k => f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega)))

theorem polynomial_rings_prop_of_finrank_lem {η fL N2 M2 sc MatrixLinearNs1284 D h_mem_hyp_4340 slope h0 hn T lb : ℝ} (h_eq_hyp_66 : 0 ≤ η) (h_le_hyp_9240 : 0 ≤ fL) (mvpolyPolyDerivDef_68 : fL ≤ D)
    (h_le_hyp_8684 : 0 ≤ N2) (h_le_hyp_6658 : 0 ≤ M2) (prop_fld_1632 : 0 ≤ sc) (h_le_hyp_13312 : 0 ≤ slope) (h_le_hyp_10980 : 0 ≤ h_mem_hyp_4340) (h_le_hyp_14800 : 0 ≤ MatrixLinearNs1284)
    (h_le_hyp_9616 : 0 ≤ h0) (D₀ : 0 ≤ D) (low : 1 + h0 ≤ sc * (fL * (N2 * η))) (hn₀ : hn ≤ h0)
    (hT : T = (slope + 2 * h_mem_hyp_4340 + 2) * (M2 + (MatrixLinearNs1284 * D + 2) * sc) * (D * N2) + D) (polynomial_rings_le_lem_1844 : T ≤ lb) :
    hn ≤ lb * η ∧ ∀ sqrtNormIntegralDef s1 s2 : ℝ, sqrtNormIntegralDef ≤ 1 → s1 ≤ 2 * h_mem_hyp_4340 * hn →
      s2 ≤ slope * (fL * (N2 * η) * M2 + h0 + MatrixLinearNs1284 * D + 1) → 1 + (sqrtNormIntegralDef + s1 + s2) ≤ lb * η := by
  set η' := fL * (N2 * η) with val_fld_128
  have h_le_hyp_6940 : 0 ≤ η' := by positivity
  set Q := (M2 + (MatrixLinearNs1284 * D + 2) * sc) * η' with hQ
  have one : 1 ≤ sc * η' := by linarith
  have h_le_hyp_2814 : 0 ≤ sc * η' := by positivity
  have h_le_hyp_5832 : sc * η' ≤ Q := by
    rw [hQ]
    nlinarith [mul_nonneg h_le_hyp_6658 h_le_hyp_6940, mul_nonneg (by positivity : (0 : ℝ) ≤ MatrixLinearNs1284 * D + 1) h_le_hyp_2814]
  have h_le_hyp_12900 : η' * M2 + h0 + MatrixLinearNs1284 * D + 1 ≤ Q := by
    rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left one (by positivity : (0 : ℝ) ≤ MatrixLinearNs1284 * D)]
  set A := slope + 2 * h_mem_hyp_4340 + 2 with hA
  have A₁ : 1 ≤ A := by rw [hA]; linarith
  have Q₀ : 0 ≤ Q := le_trans (le_trans zero_le_one one) h_le_hyp_5832
  have IsCoreArithmeticIffPred24 : A * Q ≤ lb * η := by
    have P₀ : 0 ≤ A * (M2 + (MatrixLinearNs1284 * D + 2) * sc) := by positivity
    have h1 : η' ≤ D * N2 * η := by
      rw [val_fld_128, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mvpolyPolyDerivDef_68 h_le_hyp_8684) h_eq_hyp_66
    have step : A * Q ≤ A * (M2 + (MatrixLinearNs1284 * D + 2) * sc) * (D * N2 * η) := by
      rw [hQ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 P₀
    have h2 : T * η ≤ lb * η := mul_le_mul_of_nonneg_right polynomial_rings_le_lem_1844 h_eq_hyp_66
    rw [hT] at h2
    nlinarith [mul_nonneg D₀ h_eq_hyp_66]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right A₁ Q₀], fun sqrtNormIntegralDef s1 s2 hl hs1 det_eq_lem_132 => ?_⟩
  have d1 : s2 ≤ slope * Q := det_eq_lem_132.trans (mul_le_mul_of_nonneg_left h_le_hyp_12900 h_le_hyp_13312)
  have d2 : s1 ≤ 2 * h_mem_hyp_4340 * Q := hs1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have : A * Q = slope * Q + 2 * h_mem_hyp_4340 * Q + 2 * Q := by rw [hA]; ring
  linarith

end CoreArithmeticNs500

open CoreArithmeticNs500

theorem abelian_heights_prop_lem_502 : MatrixLinearNs1326 → CoreArithmeticNs3852 → AbelianHeightsNs248 → AbelianHeightsNs54 → PolynomialRingsNs516 → ArtinGaloisReductionNs →
    AbelianHeightsNs556 → CoreArithmeticNs500 := by
  intro unique field rules bound polynomial_rings_prop_lem_2038 red abs_sum_le_of_matrix_det_lem e C core_arithmetic_eq_lem_20108 g k Γ X d t a η g₀ hgt i₀ hd fixed height h_step_hyp_4276
  have h_eq_hyp_66 : 0 ≤ η := height.1
  set N := 2 * coreArithmeticDef_1530 g with hN
  have four : 4 ∣ N := ⟨2 ^ (g + 3) * (g + 2).factorial, by simp only [hN, coreArithmeticDef_1530]; ring⟩
  obtain ⟨h_computable_hyp_50, h_step_hyp_28990⟩ : ∃ c, c * 8 = N := ⟨2 ^ (g + 2) * (g + 2).factorial, by simp only [hN, coreArithmeticDef_1530]; ring⟩
  have N₀ : N ≠ 0 := by simp only [hN, coreArithmeticDef_1530]; positivity
  have h_lt_hyp_1892 : 0 < h_computable_hyp_50 := Nat.pos_of_ne_zero fun h => N₀ (by rw [← h_step_hyp_28990, h, zero_mul])
  have even : Even N := even_two_mul _
  set D := abelianHeightsDef_752 g k d with hD
  obtain ⟨rat, -, h_step_hyp_13958⟩ := field g k Γ X N N₀ even
  obtain ⟨L, _, _, i, hL, rep⟩ := h_step_hyp_13958 d i₀ hd
  have hL' : finrank ℚ L ≤ D := hL
  have fix (j : ℕ) : X.ConvexMeasureFixedNs (j • a) := by
    rcases Nat.eq_zero_or_pos j with rfl | j₀
    · intro σ
      simpa [matrix_linear_eq_zero_lem_852] using (unique g k Γ X σ).2.1 0 0 (by rw [QuotientAddGroup.mk_zero, map_zero])
    · exact ((rules g k Γ X a η fixed).2 j _ j₀.ne' (by rw [sub_self]; exact zero_mem _)).1
  choose y hy using fun j : ℕ => rep _ (fix j)
  set a₀ : V (Fin g) := (N : ℝ) • a
  have repr (j : ℕ) : PolynomialRingsRepresentsNs i (y j) (core_arithmetic_nonempty_lem N X.Ω (j • a₀)) := by
    have e : core_arithmetic_nonempty_lem N X.Ω (j • a₀) = (matrixDef_834 N X.Ω · (j • a)) := funext fun b => by
      simp only [matrixDef_834, a₀, smul_comm j (N : ℝ) a]
    rw [e]
    exact hy j
  have fL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set η' : ℝ := finrank ℚ L * (N ^ 2 * η) with val_fld_128
  have h_le_hyp_6940 : 0 ≤ η' := by positivity
  have abelian_heights_le_lem_190 : IsLogHeightEventuallyPred y η' := by
    intro ε ε₀
    filter_upwards [(height.2 N (MatrixLinearNs1568 (Fin g) N) (matrixDef_834 N X.Ω) rat) (ε / finrank ℚ L) (by positivity)]
      with j hj
    refine (hj L i (y j) (hy j)).trans (le_of_eq ?_)
    rw [val_fld_128]
    field_simp
  have h_ne_zero_hyp_1998 : sumDef_592 e C d t ≠ 0 := by unfold sumDef_592; positivity
  have dvd : ((abelianHeightsDef_560 e C g N D + 2) * N ^ 2).factorial ∣ sumDef_592 e C d t := by
    unfold sumDef_592
    refine Dvd.dvd.mul_left (Nat.factorial_dvd_factorial ?_) 2
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show g < t + 1 by omega)))
    exact Finset.single_le_sum (f := fun k' => (abelianHeightsDef_560 e C g (2 * coreArithmeticDef_1530 g) (abelianHeightsDef_752 g k' d) + 2) *
      (2 * coreArithmeticDef_1530 g) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show k < t + 1 by omega))
  obtain ⟨polynomial_rings_eq_lem_3136, keep⟩ := polynomial_rings_prop_lem_2038 g k Γ X (sumDef_592 e C d t) N (abelianHeightsDef_560 e C g N D) a N₀ even h_ne_zero_hyp_1998 dvd h_step_hyp_4276
  obtain ⟨h_step_hyp_14378, h_step_hyp_6354⟩ := bound e C g N D X.Ω a₀ L i y η' core_arithmetic_eq_lem_20108 g₀ le_rfl four X.absDef_314 hL' repr abelian_heights_le_lem_190 polynomial_rings_eq_lem_3136
  set matrix_linear_eq_lem_762 : MatrixLinearNs1568 (Fin g) 8 → L := y 0 ∘ IsCoreArithmeticLtPred70 h_lt_hyp_1892 h_step_hyp_28990
  have combinatoricsGraphDef_88 : PolynomialRingsRepresentsNs i matrix_linear_eq_lem_762 (matrixMatrixDef_44 8 X.Ω) := by
    obtain ⟨κ, inf_place_fld_8, hκ⟩ := repr 0
    rw [zero_smul] at hκ
    refine ⟨κ, inf_place_fld_8, funext fun b => ?_⟩
    rw [core_arithmetic_eq_of_matrix_lem_122 h_lt_hyp_1892 h_step_hyp_28990 X.absDef_314.1, hκ]
    rfl
  have h_step_hyp_18182 : logHeight matrix_linear_eq_lem_762 ≤ logHeight (y 0) := logHeight_comp_le _ _
  set M := (16 * (N * k) ^ 2) ^ g
  set μ : ℝ := η' * (M : ℝ) ^ 2 + logHeight (y 0) + 4 ^ g * D with hμ
  have h_log_height_le_hyp_6 (j : Fin M) : logHeight (y j) ≤ μ := by
    have hj : ((j : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr; exact_mod_cast j.2.le
    refine (h_step_hyp_6354 j).trans ?_
    rw [hμ]
    gcongr
  have M₀ : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero N₀ X.ne_zero))))
  have μ₀ : 0 ≤ μ := (logHeight_nonneg _).trans (h_log_height_le_hyp_6 ⟨0, M₀⟩)
  obtain ⟨F, _, _, f, x, -, matrix_linear_eq_lem_10600, hx⟩ := LogHeightDiscrFinrankStruct18 (α := Fin M) (y := fun j => y j) hL' μ₀ h_log_height_le_hyp_6
  obtain ⟨S₁, s₁, h_step_hyp_24968⟩ := (abs_sum_le_of_matrix_det_lem L).1 (MatrixLinearNs1568 (Fin g) 8) matrix_linear_eq_lem_762
  obtain ⟨S₂, s₂, h_step_hyp_42250⟩ := (abs_sum_le_of_matrix_det_lem F).2.1
  have arith := polynomial_rings_prop_of_finrank_lem (η := η) (fL := finrank ℚ L) (N2 := (N : ℝ) ^ 2) (M2 := (M : ℝ) ^ 2)
    (sc := ((coreArithmeticDef_522 e C g N D : ℕ) : ℝ)) (MatrixLinearNs1284 := 4 ^ g) (D := D) (h_mem_hyp_4340 := 64 ^ g)
    (slope := coreArithmeticDef_1352 D) (h0 := logHeight (y 0)) (hn := logHeight matrix_linear_eq_lem_762)
    (T := (((coreArithmeticDef_1352 D + 2 * 64 ^ g + 2) * (M ^ 2 + (4 ^ g * D + 2) * coreArithmeticDef_522 e C g N D) *
      (D * N ^ 2) + D : ℕ) : ℝ))
    (lb := sumDef_154 e C d t) h_eq_hyp_66 fL.le (by exact_mod_cast hL') (by positivity) (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) (by positivity) (logHeight_nonneg _) (by positivity) h_step_hyp_14378 h_step_hyp_18182
    (by push_cast; ring) (by exact_mod_cast abelian_heights_le_lem_420 (by omega) (by omega))
  have matrixDef_584 : logHeight matrix_linear_eq_lem_762 ≤ sumDef_154 e C d t * η := arith.1
  refine ⟨⟨L, inferInstance, inferInstance, i, matrix_linear_eq_lem_762, combinatoricsGraphDef_88, ?_, matrixDef_584⟩, {2} ∪ S₁ ∪ S₂, ?_, ?_⟩
  · exact hL'.trans (le_trans (Nat.le_add_left _ _) (abelian_heights_le_lem_420 (e := e) (C := C) (by omega) (by omega)))
  · intro e' p _ ι σ γ hp hσ hγ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hp
    obtain ⟨⟨p₂, p₁⟩, p₂'⟩ := hp
    obtain ⟨h_step_hyp_54546, h_mvpoly_poly_hyp_50⟩ := CoreArithmeticNs500.witt_subspace_eq_of_galois_lem i e'
    obtain ⟨h_step_hyp_42084, h_step_hyp_12420⟩ := CoreArithmeticNs500.witt_subspace_eq_of_galois_lem (i.comp f) e'
    have abs_ne_zero_lem_140 : X.WittSubspacePointsNs4 σ (matrixDef_834 N X.Ω) := keep σ fixed fun j hj => by
      obtain ⟨κ₁, h_step_hyp_11664, h₁⟩ := hy j
      obtain ⟨κ₂, h_step_hyp_60376, h₂⟩ := (hx ⟨j, hj⟩).1
      refine abelian_heights_eq_lem_1868 (w := i ∘ f ∘ x ⟨j, hj⟩) (mul_ne_zero h_step_hyp_11664 ((map_ne_zero i).2 h_step_hyp_60376)) ?_ fun b => ?_
      · rw [h₁]
        funext b
        have := congrFun h₂ b
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
        rw [this, map_mul]
        ring
      · have e₁ := RingHom.congr_fun h_step_hyp_12420 (x ⟨j, hj⟩ b)
        simp only [RingHom.comp_apply, Function.comp_apply] at e₁ ⊢
        rw [← e₁, hσ, h_step_hyp_42250 p h_step_hyp_42084 ι γ p₂' hγ]
    refine core_arithmetic_prop_of_prime_lem_88 red N₀ four rat.form p₂ hσ hγ (y := h_step_hyp_54546 ∘ matrix_linear_eq_lem_762) ?_ ?_ abs_ne_zero_lem_140
    · obtain ⟨κ, inf_place_fld_8, hκ⟩ := combinatoricsGraphDef_88
      refine ⟨κ, inf_place_fld_8, hκ.trans (funext fun b => ?_)⟩
      simp only [Pi.smul_apply, Function.comp_apply, ← h_mvpoly_poly_hyp_50, RingHom.comp_apply]
    · intro b b' hb hb'
      exact h_step_hyp_24968 p (ι.comp h_step_hyp_54546) p₁ b b' (fun h => hb (by simp [h])) (fun h => hb' (by simp [h]))
  · have s : ∑ p ∈ {2} ∪ S₁ ∪ S₂, Real.log p ≤ Real.log 2 + ∑ p ∈ S₁, Real.log p + ∑ p ∈ S₂, Real.log p := by
      refine (log_sum_le_lem_124 _ _).trans (add_le_add ((log_sum_le_lem_124 _ _).trans (le_of_eq ?_)) le_rfl)
      rw [Finset.sum_singleton, Nat.cast_ofNat]
    have card : (Fintype.card (MatrixLinearNs1568 (Fin g) 8) : ℝ) = 64 ^ g := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow]
      norm_num
    rw [card] at s₁
    have artin_galois_exists_of_prod_lem_2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := arith.2 (Real.log 2) (∑ p ∈ S₁, Real.log p) (∑ p ∈ S₂, Real.log p) artin_galois_exists_of_prod_lem_2 s₁
      (s₂.trans (by rw [hμ, val_fld_128] at matrix_linear_eq_lem_10600; exact matrix_linear_eq_lem_10600))
    linarith

end CoreArithmeticNs2522.AbelianHeightsNs4
