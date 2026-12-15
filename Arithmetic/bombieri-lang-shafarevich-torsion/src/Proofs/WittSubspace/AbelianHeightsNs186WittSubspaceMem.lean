import Proofs.PolynomialRings.AbelianHeightsNs186MatrixLinearEq
import Proofs.WittSubspace.WittSubspaceNs894IdealNormIdeal

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height

namespace Arithmetic2.WittSubspaceNs904.AbelianHeightsNs186

open Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

section ArtinGaloisNs2112

variable {k K F E : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F] [Field E]

theorem witt_subspace_mem_of_mvpoly_poly_lem_104 {M : ℕ} (s : CoreArithmeticNs62 K F) (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) (hy0 : y 0 ≠ 0)
    {b : Fin (M + 1)} (hb : (x b)⁻¹ ∈ s.A) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    aeval x Q / x b ^ n ∈ s.A ∧ aeval y Q / y b ^ n = s.val (aeval x Q / x b ^ n) := by
  obtain ⟨hm, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_146 s hk x y hx hQ
  have hinv : (x b ^ n)⁻¹ ∈ s.A := by
    rw [← inv_pow]
    exact pow_mem hb n
  refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hm hinv, ?_⟩
  have hyb : y b ^ n = y 0 ^ n * s.val (x b) ^ n := by rw [(hx b).2, mul_pow]
  rw [polynomial_rings_mem_lem_6 s hm (pow_mem (hx b).1 n) hinv, artin_galois_eq_zero_lem_8 s (hx b).1, core_arithmetic_eq_lem_15176, hyb, mul_div_mul_left _ _ (pow_ne_zero n hy0)]

theorem witt_subspace_mem_of_val_lem {π : CoreArithmeticNs62 F E} (hπ : CoreArithmeticNs1794 π) (w : AbsoluteValue E ℝ) (O : ValuationSubring F)
    (hO : ∀ a ∈ π.A, (a ∈ O ↔ w (π.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (π.val a) < 1)) {a : F} (ha : a ∈ O) :
    a ∈ π.A := by
  by_contra hna
  rcases hπ a with h | ⟨h1, h2⟩
  · exact hna h
  have ha0 : a ≠ 0 := fun h0 => hna (h0 ▸ zero_mem _)
  have hlt : O.valuation a⁻¹ < 1 := (hO a⁻¹ h1).2.2 (by rw [h2, map_zero]; exact zero_lt_one)
  have hle : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have matrix_linear_le_lem_796 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have mvpoly_poly_tot_deg_le_lem_206 : O.valuation a * O.valuation a⁻¹ < 1 := (mul_le_of_le_one_left' hle).trans_lt hlt
  rw [matrix_linear_le_lem_796] at mvpoly_poly_tot_deg_le_lem_206
  exact lt_irrefl _ mvpoly_poly_tot_deg_le_lem_206

variable [NumberField E]

theorem witt_subspace_prop_of_fin_place_lem_16 (norm_lt_of_prime_lem : ValStruct30) {Y : ArtinGaloisNs80 k K} (Δ : PolynomialRingsNs1372 Y) (s : CoreArithmeticNs62 K F) {π : CoreArithmeticNs62 F E}
    (hπ : CoreArithmeticNs1794 π) (y : Fin (Y.M + 1) → F) (T : Finset F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (hy : ∀ i, Y.x i ∈ s.A ∧ y i = y 0 * s.val (Y.x i)) (hy0 : y 0 ≠ 0) (h_step_hyp_54252 : ∀ i, (Y.x i)⁻¹ ∈ s.A)
    (hT : ∀ c ∈ T, c ∈ π.A) (hc : Δ.IsPolynomialRingsPropPred14 T y)
    (w : FinitePlace E) (hw : ∀ c ∈ T, w (π.val c) ≤ 1) : Δ.ArtinGaloisNs20 (comp π s) w := by
  intro j b l hl hx hr he hlt
  obtain ⟨O, hO⟩ := norm_lt_of_prime_lem F E π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => witt_subspace_mem_of_val_lem hπ w.1 O hO ha
  have h_step_hyp_55358 : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have h_ideal_mem_hyp_32 : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have h_lt_hyp_516 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hxb := hy b
  have h_step_hyp_56080 : s.val (Y.x b) ≠ 0 := polynomial_rings_ne_zero_lem_4 s hxb.1 (h_step_hyp_54252 b) (Y.x_ne b)
  have hyb : y b ≠ 0 := by
    rw [hxb.2]
    exact mul_ne_zero hy0 h_step_hyp_56080
  have h_eq_hyp_4880 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, h_val_hyp_170⟩ := hx i
    have zmodDef_48 : y i / y b = s.val (Y.x i / Y.x b) := by
      rw [polynomial_rings_mem_lem_6 s (hy i).1 hxb.1 (h_step_hyp_54252 b), (hy i).2, hxb.2, mul_div_mul_left _ _ hy0]
    rw [zmodDef_48]
    exact h_step_hyp_55358 _ (polynomial_rings_iff_lem_332.1 hm).2 (by rwa [polynomial_rings_mem_lem_616] at h_val_hyp_170)
  have hE : ∀ l', aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j ∈ s.A ∧
      aeval y (Δ.eqn j l') / y b ^ Δ.deg j = s.val (aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j) := fun l' =>
    witt_subspace_mem_of_mvpoly_poly_lem_104 s hk Y.x y hy hy0 (h_step_hyp_54252 b) (Δ.homogeneous j l')
  obtain ⟨core_arithmetic_eq_lem_4516, h_step_hyp_43840⟩ := polynomial_rings_iff_lem_332.1 he
  rw [polynomial_rings_mem_lem_616] at hlt ⊢
  have hvu : O.valuation (s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 := (hO _ h_step_hyp_43840).2.2 hlt
  have h_step_hyp_47216 : ∀ l', O.valuation (aeval y (Δ.eqn j l') / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, norm_le_lem_480⟩ := polynomial_rings_iff_lem_332.1 hrm
    have h_mem_hyp_3644 := h_step_hyp_55358 _ norm_le_lem_480 (by rwa [polynomial_rings_mem_lem_616] at hrw)
    have heq : aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j =
        aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) * (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [(hE l').2, heq, artin_galois_mem_lem_24 s hr1 core_arithmetic_eq_lem_4516, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_mem_hyp_3644)).trans_lt hvu
  rcases hc O (fun c h_card_hyp_30 => h_step_hyp_55358 c (hT c h_card_hyp_30) (hw c h_card_hyp_30)) j b hyb h_eq_hyp_4880 with ⟨l', hl'⟩ | ⟨x', h_step_hyp_49042, h_step_hyp_13078⟩
  · exact absurd hl' (not_le.2 (h_step_hyp_47216 l'))
  have h_step_hyp_4898 := h_step_hyp_13078 l
  rw [(hE l).2] at h_step_hyp_4898
  set u := s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) with h_step_hyp_42056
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

end ArtinGaloisNs2112

end Arithmetic2.WittSubspaceNs904.AbelianHeightsNs186
