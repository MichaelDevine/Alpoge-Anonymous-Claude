import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisMem

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField
open Arithmetic2.WittSubspaceNs904.WittSubspaceNs894 Arithmetic2.WittSubspaceNs904.AbelianHeightsNs186

namespace Arithmetic2.ArtinGaloisNs2112

theorem artin_galois_eq_lem_10066 : WittSubspaceNs820 := by
  classical
  intro L K _ _ _ X Δ F N _ _ _ _ s π y T w hc hC hπ h_step_hyp_50860 hT
  obtain ⟨matrix_linear_exists_lem_288, a, ha, h_step_hyp_33608⟩ := hC
  intro j b l hl hx hr he hlt
  dsimp only [PolynomialRingsNs1372.IsCoreArithmeticIffPred6] at hl hr he hlt ⊢
  obtain ⟨O, hO⟩ := WittSubspaceNs904.ArtinGaloisNs2454 F N π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => witt_subspace_mem_of_val_lem hπ w.1 O hO ha
  have h_step_hyp_55358 : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have h_ideal_mem_hyp_32 : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have h_lt_hyp_516 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hyb : y b ≠ 0 := hc.matrix_linear_ne_zero_lem_18 matrix_linear_exists_lem_288.1 b fun i => (polynomial_rings_iff_lem_332.1 (hx i).1).1
  have h_eq_hyp_4880 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, h_val_hyp_170⟩ := hx i
    rw [← (hc.artin_galois_mem_lem_1264 i b hyb).2]
    exact h_step_hyp_55358 _ (polynomial_rings_iff_lem_332.1 hm).2 (by rwa [polynomial_rings_mem_lem_616] at h_val_hyp_170)
  have hE : ∀ l', aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j ∈ s.A ∧
      s.val (aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j) = a j l' / y b ^ Δ.deg j := fun l' =>
    hc.polynomial_rings_eq_zero_of_mvpoly_poly_lem_106 (Δ.homogeneous j l') b hyb (h_step_hyp_50860 j l') (ha j l')
  obtain ⟨core_arithmetic_eq_lem_4516, h_step_hyp_43840⟩ := polynomial_rings_iff_lem_332.1 he
  rw [polynomial_rings_mem_lem_616] at hlt ⊢
  have hvu : O.valuation (s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j)) < 1 := (hO _ h_step_hyp_43840).2.2 hlt
  have h_step_hyp_47216 : ∀ l', O.valuation (a j l' / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, norm_le_lem_480⟩ := polynomial_rings_iff_lem_332.1 hrm
    have h_mem_hyp_3644 := h_step_hyp_55358 _ norm_le_lem_480 (by rwa [polynomial_rings_mem_lem_616] at hrw)
    have heq : aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j =
        aeval X.x (Δ.eqn j l') / aeval X.x (Δ.eqn j l) * (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [← (hE l').2, heq, artin_galois_mem_lem_24 s hr1 core_arithmetic_eq_lem_4516, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_mem_hyp_3644)).trans_lt hvu
  rcases h_step_hyp_33608 O (fun c h_card_hyp_30 => h_step_hyp_55358 c (hT c h_card_hyp_30).1 (hT c h_card_hyp_30).2) j b hyb h_eq_hyp_4880 with
    ⟨l', hl'⟩ | ⟨x', h_step_hyp_49042, h_step_hyp_13078⟩
  · exact absurd hl' (not_le.2 (h_step_hyp_47216 l'))
  have h_step_hyp_4898 := h_step_hyp_13078 l
  rw [← (hE l).2] at h_step_hyp_4898
  set u := s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) with h_step_hyp_42056
  have h_step_hyp_24042 := Δ.witt_subspace_le_lem_176
  have h_val_lt_hyp_34 : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le h_step_hyp_49042 h_step_hyp_24042.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | h_lt_hyp_888
  · rw [hw0, pow_zero] at h_step_hyp_4898
    exact absurd h_step_hyp_4898 (not_le.2 h_val_lt_hyp_34)
  have h_mem_hyp_2454 : x' ∈ O := (O.valuation_le_one_iff x').1 h_step_hyp_49042.le
  have h_eq_hyp_6312 := hsub x' h_mem_hyp_2454
  have hwx' := ideal_norm_ideal_le_of_fin_place_lem_18 w (h_lt_hyp_516 x' h_step_hyp_49042)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have abs_sum_le_lem_246 : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow h_step_hyp_24042.ne'] at h_step_hyp_4898
        exact (pow_eq_zero_iff h_lt_hyp_888.ne').1 (le_antisymm h_step_hyp_4898 zero_le)
      rw [(Valuation.zero_iff _).1 abs_sum_le_lem_246, matrix_linear_eq_zero_lem_688, map_zero, zero_pow h_lt_hyp_888.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have h_coeff_eq_hyp_44 : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have h_poly_hyp_98 : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ h_step_hyp_4898 zero_le
    have hq := hsub _ h_poly_hyp_98
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [artin_galois_eq_zero_lem_8 π h_step_hyp_43840, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) h_coeff_eq_hyp_44]
          rw [artin_galois_mem_lem_24 π hq (pow_mem h_eq_hyp_6312 _), artin_galois_eq_zero_lem_8 π h_eq_hyp_6312, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (h_ideal_mem_hyp_32 _ h_poly_hyp_98) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (ideal_norm_ideal_ne_of_fin_place_lem w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end Arithmetic2.ArtinGaloisNs2112
