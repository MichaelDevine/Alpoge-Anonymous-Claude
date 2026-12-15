module

public import Proofs.AbelianHeights.AbelianHeightsTransportNTransportLePrimeSpectrum

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical
open Corollaries.AbelianHeightsTransportNs


section Main

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma val_eq_of_prime_spectrum_ideal_lem_24 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z = 1) :
    w.valuation L (algebraMap F L z) = 1 := by
  have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (val_le_of_prime_spectrum_ideal_lem_6 hvw hz.le).1
  have h2 := (val_le_of_prime_spectrum_ideal_lem_6 hvw (z := z⁻¹) (by rw [map_inv₀, hz, inv_one])).1
  rw [map_inv₀, map_inv₀] at h2
  have coeff_ne_zero_of_val_lem : w.valuation L (algebraMap F L z) ≠ 0 := by simpa using h_step_hyp_21172
  exact abelian_heights_eq_lem_776 h1 h2 (mul_inv_cancel₀ coeff_ne_zero_of_val_lem)

private lemma val_le_of_prime_spectrum_lem_14 {v : HeightOneSpectrum (𝓞 F)} {z : F} (hz : 0 ≤ valPrimeSpectrumDef_6 v z) :
    v.valuation F z ≤ 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have coeff_ne_zero_of_val_lem : v.valuation F z ≠ 0 := by simpa using h0
  have hz' : valPrimeSpectrumDef_6 v z = -WithZero.log (v.valuation F z) := rfl
  rw [← WithZero.exp_log coeff_ne_zero_of_val_lem, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private lemma abelian_heights_dvd_of_prime_spectrum_val_lem {v : HeightOneSpectrum (𝓞 F)} {a b : F} {n : ℕ}
    (h : v.valuation F (a ^ n) = v.valuation F b) : (n : ℤ) ∣ valPrimeSpectrumDef_6 v b := by
  refine ⟨-WithZero.log (v.valuation F a), ?_⟩
  show -WithZero.log (v.valuation F b) = _
  rw [← h, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma abelian_heights_dvd_lem_64 (q : ℕ) (hq : 2 ≤ q) {n : ℤ} (hn : n ≠ 0) :
    ∃ a : ℕ, (q : ℤ) ^ a ∣ n ∧ ¬ (q : ℤ) ^ (a + 1) ∣ n := by
  induction hm : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    by_cases matrix_linear_lt_lem_254 : (q : ℤ) ∣ n
    · obtain ⟨n', rfl⟩ := matrix_linear_lt_lem_254
      have hn' : n' ≠ 0 := by rintro rfl; simp at hn
      have hlt : n'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'
        have : (q : ℤ).natAbs = q := Int.natAbs_natCast q
        nlinarith
      obtain ⟨a, ha, polynomial_rings_lt_lem_106⟩ := ih _ hlt hn' rfl
      refine ⟨a + 1, ?_, ?_⟩
      · rw [pow_succ, mul_comm]; exact mul_dvd_mul_left _ ha
      · rw [pow_succ, mul_comm (_ ^ _) (q : ℤ)]
        intro hd
        exact polynomial_rings_lt_lem_106 ((mul_dvd_mul_iff_left (by exact_mod_cast (show q ≠ 0 by omega))).mp hd)
    · exact ⟨0, by simp, by simpa using matrix_linear_lt_lem_254⟩

end Main

theorem abelian_heights_eq_lem_3102 : IsAbelianHeightsEqPred176 := by
  intro hInt hInj h_step_hyp_36928 F L _ _ _ _ _ _ W p e S v w hΔ hp prop_fld_1748 he hS hvw h_val_hyp_164 hj log_height_le_lem_26
  have h_witt_ne_zero_hyp : (W.baseChange L).Δ = algebraMap F L W.Δ := map_Δ W (algebraMap F L)
  have h_mem_hyp_3170 : (W.baseChange L).c₄ = algebraMap F L W.c₄ := map_c₄ W (algebraMap F L)
  have h_mem_hyp_2824 : (W.baseChange L).c₆ = algebraMap F L W.c₆ := map_c₆ W (algebraMap F L)
  have h_eq_hyp_1176 : (W.baseChange L).b₂ = algebraMap F L W.b₂ := map_b₂ W (algebraMap F L)
  have h_eq_hyp_3198 : (W.baseChange L).a₁ = algebraMap F L W.a₁ := rfl
  have h_eq_hyp_2638 : (W.baseChange L).a₃ = algebraMap F L W.a₃ := rfl
  have h_ne_zero_hyp_862 : (W.baseChange L).Δ ≠ 0 := by rw [h_witt_ne_zero_hyp]; exact (map_ne_zero _).mpr hΔ
  have h_step_hyp_16442 : w.valuation L (6 * p : L) = 1 := by
    have := val_eq_of_prime_spectrum_ideal_lem_24 hvw h_val_hyp_164
    simpa [map_ofNat] using this
  have hD0 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using h_ne_zero_hyp_862
  have h_ne_hyp_74 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≤ 1 := val_le_of_prime_spectrum_lem_14 hj
  have h1728 : w.valuation L (1728 : L) = 1 := by
    obtain ⟨h2, h3⟩ := val_eq_lem_180 w h_step_hyp_16442
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hrel := c_relation (W.baseChange L)
  have hcases : (w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₄ ^ 3) = w.valuation L (W.baseChange L).Δ) ∨
      (w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₆ ^ 2) = w.valuation L (W.baseChange L).Δ) := by
    have hstrict : ∀ z : F, v.valuation F z ≤ 1 → v.valuation F z ≠ 1 → ∀ a : F,
        a = z * W.Δ → w.valuation L (algebraMap F L a) < w.valuation L (W.baseChange L).Δ := by
      intro z matrix_linear_eq_lem_13028 h_step_hyp_16570 a ha
      have hlt := (val_le_of_prime_spectrum_ideal_lem_6 hvw matrix_linear_eq_lem_13028).2 (lt_of_le_of_ne matrix_linear_eq_lem_13028 h_step_hyp_16570)
      rw [ha, map_mul, map_mul, ← h_witt_ne_zero_hyp, mul_comm]
      simpa using matrix_linear_lt_lem_282 hD0 hlt
    rcases he with rfl | rfl
    · left
      have matrix_linear_eq_lem_13028 : v.valuation F (W.c₆ ^ 2 / W.Δ) ≤ 1 := by
        have e1 : W.c₆ ^ 2 / W.Δ = W.c₄ ^ 3 / W.Δ - 1728 := by
          have := c_relation W
          field_simp
          linear_combination this
        rw [e1]
        refine Valuation.map_sub_le _ h_ne_hyp_74 ?_
        have := abs_le_lem_2038 v 1728
        exact_mod_cast this
      have h_step_hyp_16570 : v.valuation F (W.c₆ ^ 2 / W.Δ) ≠ 1 := by
        intro h1
        apply log_height_le_lem_26
        have : v.valuation F (W.c₆ ^ 2) = v.valuation F W.Δ := by
          have h_step_hyp_44362 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq h_step_hyp_44362] at h1
          exact h1
        exact_mod_cast abelian_heights_dvd_of_prime_spectrum_val_lem this
      have core_arithmetic_eq_lem_23628 := hstrict _ matrix_linear_eq_lem_13028 h_step_hyp_16570 (W.c₆ ^ 2) (by field_simp)
      have h_ne_zero_hyp_922 : w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ := by
        rw [h_mem_hyp_2824, ← map_pow]; exact core_arithmetic_eq_lem_23628
      refine ⟨h_ne_zero_hyp_922, ?_⟩
      have e2 : (W.baseChange L).c₄ ^ 3 = 1728 * (W.baseChange L).Δ + (W.baseChange L).c₆ ^ 2 := by
        linear_combination -hrel
      rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact h_ne_zero_hyp_922),
        map_mul, h1728,
        one_mul]
    · right
      have h_step_hyp_16570 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≠ 1 := by
        intro h1
        apply log_height_le_lem_26
        have : v.valuation F (W.c₄ ^ 3) = v.valuation F W.Δ := by
          have h_step_hyp_44362 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq h_step_hyp_44362] at h1
          exact h1
        exact_mod_cast abelian_heights_dvd_of_prime_spectrum_val_lem this
      have h4 := hstrict _ h_ne_hyp_74 h_step_hyp_16570 (W.c₄ ^ 3) (by field_simp)
      have h_eq_hyp_1048 : w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ := by
        rw [h_mem_hyp_3170, ← map_pow]; exact h4
      refine ⟨h_eq_hyp_1048, ?_⟩
      have e2 : (W.baseChange L).c₆ ^ 2 =
          -(1728 * (W.baseChange L).Δ - (W.baseChange L).c₄ ^ 3) := by
        linear_combination hrel
      rw [e2, Valuation.map_neg,
        Valuation.map_sub_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact h_eq_hyp_1048),
        map_mul, h1728, one_mul]
  have h_val_hyp_178 : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.le
    · exact h.le

  have h_step_hyp_30152 : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      w.valuation L ((12 * x + (W.baseChange L).b₂) ^ 6) = w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) ^ 4) =
          w.valuation L (W.baseChange L).Δ :=
    fun x y h hR => ⟨abelian_heights_prop_of_prime_val_lem w hInt hInj _ h_ne_zero_hyp_862 hp prop_fld_1748 h_step_hyp_16442 hcases h hR,
      val_eq_of_prime_lem_46 w hInt hInj _ h_ne_zero_hyp_862 hp prop_fld_1748 h_step_hyp_16442 h_val_hyp_178 h hR⟩
  have hpS : p • S = 0 := by rw [← hS]; exact addOrderOf_nsmul_eq_zero S
  obtain ⟨IsCoreArithmeticLtPred36, polynomial_rings_eq_lem_4506, h_step_hyp_49814, rfl⟩ : ∃ x y h, S = Affine.Point.some x y h := by
    cases S with
    | zero => rw [← Affine.Point.zero_def, addOrderOf_zero] at hS; omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  set D := w.valuation L (W.baseChange L).Δ with h_step_hyp_8568
  have h_step_hyp_35662 : ∀ (t : L) (n : ℕ), n ≠ 0 → w.valuation L (t ^ n) = D → t ≠ 0 ∧
      (n : ℤ) * WithZero.log (w.valuation L t) = WithZero.log D := by
    intro t n hn ht
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, zero_pow hn, map_zero] at ht
      exact hD0 ht.symm
    · rw [← ht, map_pow, WithZero.log_pow, nsmul_eq_mul]
  obtain ⟨h_step_hyp_45552, h_val_hyp_214⟩ := h_step_hyp_30152 IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 h_step_hyp_49814 hpS
  obtain ⟨-, h_diff_on_diff_hyp_36⟩ := h_step_hyp_35662 _ 6 (by norm_num) h_step_hyp_45552
  obtain ⟨-, h_eq_hyp_1020⟩ := h_step_hyp_35662 _ 4 (by norm_num) h_val_hyp_214
  push_cast at h_diff_on_diff_hyp_36 h_eq_hyp_1020
  set c : ℤ := -(WithZero.log (w.valuation L (12 * IsCoreArithmeticLtPred36 + (W.baseChange L).b₂)) / 2) with h_step_hyp_53444
  have hk : WithZero.log D = -12 * c := by omega
  have hD1 : D ≠ 1 := by
    intro hD1
    have hδ : valPrimeSpectrumDef_6 v W.Δ ≠ 0 := fun h0 => log_height_le_lem_26 (h0 ▸ dvd_zero _)
    have hv1 : v.valuation F W.Δ ≠ 1 := fun h1 => hδ (by
      show -WithZero.log (v.valuation F W.Δ) = 0
      rw [h1]; rfl)
    rcases lt_or_gt_of_ne hv1 with hlt | hgt
    · have := (val_le_of_prime_spectrum_ideal_lem_6 hvw hlt.le).2 hlt
      rw [← h_witt_ne_zero_hyp] at this
      exact lt_irrefl _ (hD1 ▸ this)
    · have hinv : v.valuation F W.Δ⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have := (val_le_of_prime_spectrum_ideal_lem_6 hvw hinv.le).2 hinv
      rw [map_inv₀, map_inv₀, ← h_witt_ne_zero_hyp] at this
      rw [← h_step_hyp_8568, hD1, inv_one] at this
      exact lt_irrefl _ this
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD1
    rw [← WithZero.exp_log hD0, hk, h0]
    rfl
  obtain ⟨ϖ, hϖ⟩ := w.valuation_exists_uniformizer (K := L)
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact WithZero.zero_ne_coe hϖ
  have h_step_hyp_29480 : valPrimeSpectrumDef_6 w ϖ = 1 := by
    show -WithZero.log (w.valuation L ϖ) = 1
    rw [hϖ, WithZero.log_exp]
    rfl
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (t : L) (m : ℤ), t ≠ 0 → WithZero.log (w.valuation L t) = -m →
      w.valuation L t = w.valuation L ϖ ^ m := by
    intro t m ht hm
    rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_log (show w.valuation L t ≠ 0 by simpa using ht),
      hm]
    congr 1
    simp
  have hXY : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      12 * x + (W.baseChange L).b₂ ≠ 0 ∧
        w.valuation L (12 * x + (W.baseChange L).b₂) = w.valuation L ϖ ^ (2 * c) ∧
        2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃ ≠ 0 ∧
        w.valuation L (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          w.valuation L ϖ ^ (3 * c) := by
    intro x y h hR
    obtain ⟨hX, hY⟩ := h_step_hyp_30152 x y h hR
    obtain ⟨h_step_hyp_61424, h_le_hyp_14744⟩ := h_step_hyp_35662 _ 6 (by norm_num) hX
    obtain ⟨h_mem_hyp_2608, h_log_lt_hyp_54⟩ := h_step_hyp_35662 _ 4 (by norm_num) hY
    push_cast at h_le_hyp_14744 h_log_lt_hyp_54
    exact ⟨h_step_hyp_61424, deriv_coeff_nat_deg_le_lem_6 _ _ h_step_hyp_61424 (by omega), h_mem_hyp_2608, deriv_coeff_nat_deg_le_lem_6 _ _ h_mem_hyp_2608 (by omega)⟩
  have matrix_linear_eq_lem_6442 : 2 ≤ e := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨a, hda, h_step_hyp_6896⟩ := abelian_heights_dvd_lem_64 e matrix_linear_eq_lem_6442 (show (12 * c : ℤ) ≠ 0 by omega)
  have core_arithmetic_exists_lem_828 : 0 < e ^ a := pow_pos (by omega) a
  have h_step_hyp_42908 : w.valuation L ((e ^ a : ℕ) : L) = 1 := by
    obtain ⟨h2, h3⟩ := val_eq_lem_180 w h_step_hyp_16442
    push_cast
    rw [map_pow]
    rcases he with rfl | rfl
    · simp [h2]
    · simp [h3]
  have hdk : ((e ^ a : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 w (algebraMap F L W.Δ) := by
    rw [← h_witt_ne_zero_hyp]
    show ((e ^ a : ℕ) : ℤ) ∣ -WithZero.log D
    rw [hk]
    push_cast
    simpa using hda
  have hcop : IsCoprime ((e ^ a : ℕ) : ℤ) (valPrimeSpectrumDef_6 v W.Δ) := by
    push_cast
    apply IsCoprime.pow_left
    rcases he with rfl | rfl
    · exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr (by exact_mod_cast log_height_le_lem_26)
    · exact (Prime.coprime_iff_not_dvd Int.prime_three).mpr (by exact_mod_cast log_height_le_lem_26)
  obtain ⟨σ, ζ, hσ, h_diff_hyp_8, hprim, h_ne_zero_hyp_814⟩ :=
    h_step_hyp_36928 F L v w (e ^ a) W.Δ ϖ hvw core_arithmetic_exists_lem_828 h_step_hyp_42908 hΔ hdk hcop h_step_hyp_29480
  have hζ := (val_lt_lem_26 w core_arithmetic_exists_lem_828 h_diff_hyp_8 hprim 0).1
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := val_lt_lem_26 w core_arithmetic_exists_lem_828 h_diff_hyp_8 hprim

  have h_step_hyp_33460 : ((e ^ a : ℕ) : ℤ) = (e : ℤ) ^ a := by push_cast; rfl
  refine ⟨σ, hσ, ?_, ?_⟩
  · obtain ⟨h_step_hyp_61424, h_step_hyp_14060, -, -⟩ := hXY IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 h_step_hyp_49814 hpS
    have key := val_lt_lem_34 w hσ h_ne_zero_hyp_1776 hζ h_ne_zero_hyp_814 1 (2 * c) _ h_step_hyp_61424 h_step_hyp_14060
    have hnd : ¬ ((e ^ a : ℕ) : ℤ) ∣ 2 * c := by
      rw [h_step_hyp_33460]
      intro h_step_hyp_60864
      apply h_step_hyp_6896
      rcases he with rfl | rfl
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul h_step_hyp_60864 (dvd_refl _)) ⟨3, by push_cast; ring⟩
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul h_step_hyp_60864 (dvd_refl _)) ⟨2, by push_cast; ring⟩
    have hu := (witt_subspace_prop_of_mvpoly_poly_lem_138 (2 * c)).2.2 hnd
    obtain ⟨h_le_hyp_13498, mvpoly_poly_coeff_eq_lem_106⟩ : ∃ h_le_hyp_13498 : (W.baseChange L).toAffine.Nonsingular (σ IsCoreArithmeticLtPred36) (σ polynomial_rings_eq_lem_4506),
        Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (Affine.Point.some IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 h_step_hyp_49814) =
          Affine.Point.some (σ IsCoreArithmeticLtPred36) (σ polynomial_rings_eq_lem_4506) h_le_hyp_13498 := ⟨_, Affine.Point.map_some _ h_step_hyp_49814⟩
    rw [mvpoly_poly_coeff_eq_lem_106, Affine.Point.xRep_some, Affine.Point.xRep_some]
    intro heq
    have hx : σ IsCoreArithmeticLtPred36 = IsCoreArithmeticLtPred36 := by simpa using congrFun heq 0
    have h_step_hyp_59742 : (σ ^ 1) (12 * IsCoreArithmeticLtPred36 + (W.baseChange L).b₂) = 12 * IsCoreArithmeticLtPred36 + (W.baseChange L).b₂ := by
      rw [pow_one, map_add, map_mul, hx, h_eq_hyp_1176, AlgEquiv.commutes, map_ofNat]
    rw [h_step_hyp_59742, Nat.cast_one, one_mul] at key
    have e1 : 12 * IsCoreArithmeticLtPred36 + (W.baseChange L).b₂ - ζ ^ (2 * c) * (12 * IsCoreArithmeticLtPred36 + (W.baseChange L).b₂) =
        -(ζ ^ (2 * c) - 1) * (12 * IsCoreArithmeticLtPred36 + (W.baseChange L).b₂) := by ring
    rw [e1, map_mul, Valuation.map_neg, hu, one_mul] at key
    exact lt_irrefl _ key
  · intro R hR
    cases R with
    | zero => rfl
    | some x y h =>
      obtain ⟨h_step_hyp_61424, h_step_hyp_14060, h_mem_hyp_2608, h_step_hyp_5208⟩ := hXY x y h hR
      have kX := val_lt_lem_34 w hσ h_ne_zero_hyp_1776 hζ h_ne_zero_hyp_814 e (2 * c) _ h_step_hyp_61424 h_step_hyp_14060
      have kY := val_lt_lem_34 w hσ h_ne_zero_hyp_1776 hζ h_ne_zero_hyp_814 e (3 * c) _ h_mem_hyp_2608 h_step_hyp_5208
      obtain ⟨h_le_hyp_13498, mvpoly_poly_coeff_eq_lem_106⟩ : ∃ h_le_hyp_13498 : (W.baseChange L).toAffine.Nonsingular ((σ ^ e) x) ((σ ^ e) y),
          Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) (Affine.Point.some x y h) =
            Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) h_le_hyp_13498 := ⟨_, Affine.Point.map_some _ h⟩
      have h_step_hyp_3116 : p • (Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) h_le_hyp_13498 :
          (W.baseChange L).toAffine.Point) = 0 := by
        rw [← mvpoly_poly_coeff_eq_lem_106, ← map_nsmul, hR, map_zero]
      rw [mvpoly_poly_coeff_eq_lem_106, Affine.Point.xRep_some, Affine.Point.xRep_some]
      suffices h_step_hyp_2630 : (σ ^ e) x = x by rw [h_step_hyp_2630]
      have h_step_hyp_56442 : (σ ^ e) (12 * x + (W.baseChange L).b₂) = 12 * (σ ^ e) x + (W.baseChange L).b₂ := by
        rw [map_add, map_mul, h_eq_hyp_1176, AlgEquiv.commutes, map_ofNat]
      have h_step_hyp_7322 : (σ ^ e) (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          2 * (σ ^ e) y + (W.baseChange L).a₁ * (σ ^ e) x + (W.baseChange L).a₃ := by
        rw [map_add, map_add, map_mul, map_mul, h_eq_hyp_3198, h_eq_hyp_2638, AlgEquiv.commutes, AlgEquiv.commutes,
          map_ofNat]
      rw [h_step_hyp_56442] at kX
      rw [h_step_hyp_7322] at kY
      have h_eq_hyp_7942 := (h_step_hyp_30152 x y h hR).1
      have h_eq_hyp_6466 := (h_step_hyp_30152 x y h hR).2
      have h_val_hyp_326 : w.valuation L (12 * x + (W.baseChange L).b₂) ≠ 0 := by simpa using h_step_hyp_61424
      rcases he with rfl | rfl
      ·
        have h_coprime_hyp_28 : IsCoprime ((2 : ℤ) ^ a) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have h_dvd_hyp_18 : (2 : ℤ) ^ a ∣ 4 * c * 3 := by
          have : (4 * c * 3 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have h_eq_hyp_7690 : (2 : ℤ) ^ a ∣ 4 * c := h_coprime_hyp_28.dvd_of_dvd_mul_right h_dvd_hyp_18
        have h_not_hyp_68 : ¬ (2 : ℤ) ^ a ∣ 6 * c := fun core_arithmetic_eq_lem_23628 => h_step_hyp_6896 (by
          rw [pow_succ]
          exact dvd_trans (mul_dvd_mul core_arithmetic_eq_lem_23628 (dvd_refl _)) ⟨1, by push_cast; ring⟩)
        have hX1 : w.valuation L (ζ ^ ((2 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (witt_subspace_prop_of_mvpoly_poly_lem_138 _).2.1 (by rw [h_step_hyp_33460]; push_cast; convert h_eq_hyp_7690 using 1; ring)
        have h12 : w.valuation L (ζ ^ (12 * c) - 1) < 1 :=
          (witt_subspace_prop_of_mvpoly_poly_lem_138 _).2.1 (by rw [h_step_hyp_33460]; exact_mod_cast hda)
        have core_arithmetic_eq_lem_23628 : w.valuation L (ζ ^ (6 * c) - 1) = 1 :=
          (witt_subspace_prop_of_mvpoly_poly_lem_138 _).2.2 (by rw [h_step_hyp_33460]; exact_mod_cast h_not_hyp_68)
        have h_le_hyp_11368 : w.valuation L (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) < 1 := by
          have e2 : ζ ^ (12 * c) - 1 =
              (ζ ^ (6 * c) - 1) * (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) := by
            have : ζ ^ (12 * c) = ζ ^ (6 * c) * ζ ^ (6 * c) := by
              rw [← zpow_add₀ (by rintro rfl; simp at hζ)]; ring_nf
            rw [this]; push_cast; ring_nf
          rw [e2, map_mul, core_arithmetic_eq_lem_23628, one_mul] at h12
          exact h12
        have mvpoly_poly_coeff_le_lem_128 := val_lt_lem_158 w h_step_hyp_61424 kX hX1
        have abelianHeightsDef_244 := val_lt_lem_158 w h_mem_hyp_2608 kY h_le_hyp_11368
        have h' : (W.baseChange L).toAffine.Nonsingular x ((W.baseChange L).toAffine.negY x y) :=
          (Affine.nonsingular_neg x y).mpr h
        have hR' : p • (Affine.Point.some x ((W.baseChange L).toAffine.negY x y) h' :
            (W.baseChange L).toAffine.Point) = 0 := by
          rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
        refine (hInj L (W.baseChange L) w p _ _ _ _ h_le_hyp_13498 h' h_ne_zero_hyp_862 hp h_step_hyp_16442 h_val_hyp_178 h_step_hyp_3116 hR' ?_ ?_).1
        · have matrix_linear_eq_lem_9940 : 12 * ((σ ^ 2) x - x) = 12 * (σ ^ 2) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := abelian_heights_lt_lem_108 mvpoly_poly_coeff_le_lem_128 6 (by norm_num)
          rw [← map_pow, ← map_pow, h_eq_hyp_7942] at hlt
          rw [matrix_linear_eq_lem_9940]
          exact hlt
        · have matrix_linear_eq_lem_9940 : 2 * ((σ ^ 2) y - (W.baseChange L).toAffine.negY x y) +
              (W.baseChange L).a₁ * ((σ ^ 2) x - x) =
              2 * (σ ^ 2) y + (W.baseChange L).a₁ * (σ ^ 2) x + (W.baseChange L).a₃ -
                (-1) * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by
            simp only [Affine.negY]; ring
          have hlt := abelian_heights_lt_lem_108 abelianHeightsDef_244 4 (by norm_num)
          rw [← map_pow, ← map_pow, h_eq_hyp_6466] at hlt
          rw [matrix_linear_eq_lem_9940]
          exact hlt
      ·
        have h_coprime_hyp_32 : IsCoprime ((3 : ℤ) ^ a) 4 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have h_dvd_hyp_18 : (3 : ℤ) ^ a ∣ 3 * c * 4 := by
          have : (3 * c * 4 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have h_poly_hyp_102 : (3 : ℤ) ^ a ∣ 3 * c := h_coprime_hyp_32.dvd_of_dvd_mul_right h_dvd_hyp_18
        have hX1 : w.valuation L (ζ ^ ((3 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (witt_subspace_prop_of_mvpoly_poly_lem_138 _).2.1 (by rw [h_step_hyp_33460]; push_cast; exact dvd_trans h_poly_hyp_102 ⟨2, by ring⟩)
        have h_le_hyp_11368 : w.valuation L (ζ ^ ((3 : ℕ) * (3 * c) : ℤ) - 1) < 1 :=
          (witt_subspace_prop_of_mvpoly_poly_lem_138 _).2.1 (by rw [h_step_hyp_33460]; push_cast; exact dvd_trans h_poly_hyp_102 ⟨3, by ring⟩)
        have mvpoly_poly_coeff_le_lem_128 := val_lt_lem_158 w h_step_hyp_61424 kX hX1
        have abelianHeightsDef_244 := val_lt_lem_158 w h_mem_hyp_2608 kY h_le_hyp_11368
        refine (hInj L (W.baseChange L) w p _ _ _ _ h_le_hyp_13498 h h_ne_zero_hyp_862 hp h_step_hyp_16442 h_val_hyp_178 h_step_hyp_3116 hR ?_ ?_).1
        · have matrix_linear_eq_lem_9940 : 12 * ((σ ^ 3) x - x) = 12 * (σ ^ 3) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := abelian_heights_lt_lem_108 mvpoly_poly_coeff_le_lem_128 6 (by norm_num)
          rw [← map_pow, ← map_pow, h_eq_hyp_7942] at hlt
          rw [matrix_linear_eq_lem_9940]
          exact hlt
        · have matrix_linear_eq_lem_9940 : 2 * ((σ ^ 3) y - y) + (W.baseChange L).a₁ * ((σ ^ 3) x - x) =
              2 * (σ ^ 3) y + (W.baseChange L).a₁ * (σ ^ 3) x + (W.baseChange L).a₃ -
                1 * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by ring
          have hlt := abelian_heights_lt_lem_108 abelianHeightsDef_244 4 (by norm_num)
          rw [← map_pow, ← map_pow, h_eq_hyp_6466] at hlt
          rw [matrix_linear_eq_lem_9940]
          exact hlt

end Corollaries
