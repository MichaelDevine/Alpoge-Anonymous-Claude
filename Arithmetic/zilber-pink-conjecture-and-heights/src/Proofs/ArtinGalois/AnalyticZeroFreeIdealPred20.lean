module

public import Proofs.ArtinGalois.AnalyticZeroFreeTendstoLogEq
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Combinatorics.Pigeonhole
public import Proofs.CoreArithmetic.CoreArithmeticNs198CoreArithmeticMem
public import Proofs.CoreArithmetic.CoreArithmeticNs198CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs198LogLe378

@[expose] public section

namespace AnalyticZeroFree

open Filter NumberField CoreArithmeticNs198


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

def IsIdealPropPred20 (m₀ : ℕ) (C ζ : ℝ) (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
    (𝔓 : ℕ → Ideal (𝓞 L)) : Prop :=
  𝔞.IsPrime ∧ Ideal.absNorm 𝔞 = Y ∧ Y ∈ primeAbsDef_8 L ∧
    (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ C * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ C * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
    ∀ P ∈ S, P ∈ primeAbsDef_8 L ∧ Y < P ∧ (P : ℝ) ≤ Y * (1 + ζ) ∧
      𝔓 P ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ H ∉ 𝔓 P ∧
      ∃ w : 𝓞 L, house (w : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ∧
        H + (m₀ : 𝓞 L) * w ∈ 𝔓 P ∧ H + (m₀ : 𝓞 L) * w ∉ 𝔓 P ^ 2

theorem ideal_finrank_log_exists_lem {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          IsIdealPropPred20 L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  classical
  set d := Module.finrank ℚ L with h_abs_hyp_130
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨cg, MatrixLinearNs774, hcg, h_mem_hyp_1704, hgen⟩ := artin_galois_prop_of_galois_ideal_norm_lem L
  set m₀ : ℕ := Nat.factorial ⌈MatrixLinearNs774⌉₊ with hm₀
  have hm : 0 < m₀ := Nat.factorial_pos _
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  choose! h_step_hyp_9778 h_step_hyp_23384 h_step_hyp_20498 h_step_hyp_46490 using hgen
  have coeff_ne_zero_of_val_lem : Ideal.span {(m₀ : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm.ne'
  haveI : Finite (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Ideal.finiteQuotientOfFreeOfNeBot _ coeff_ne_zero_of_val_lem
  letI : Fintype (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Fintype.ofFinite _
  set q : ℕ := Fintype.card (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) with hq
  have polynomial_rings_eq_lem_1442 : 0 < q := Fintype.card_pos
  set K : ℝ := q * (3 * (8 * MatrixLinearNs774 / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, h_le_hyp_860⟩ := log_sum_le_lem_46 L hA
  set C : ℝ := max (max (4 * K / c) (1 / cg)) MatrixLinearNs774 with hC
  have val_fld_4990 : 4 * K / c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h_le_hyp_1260 : 1 / cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h_step_hyp_31332 : MatrixLinearNs774 ≤ C := le_max_right _ _
  have val_fld_5594 : 0 < C := lt_of_lt_of_le h_mem_hyp_1704 h_step_hyp_31332
  refine ⟨B + 1, C, m₀, val_fld_5594, hm, ?_⟩
  filter_upwards [h_le_hyp_860, log_le_lem_378 hA (by positivity : (0 : ℝ) < c / (2 * K)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x hx diff_on_diff_exists_lem_8 hx2 hxm
  intro ζ hζ hζ1
  obtain ⟨Y₀, h_step_hyp_46144, h_step_hyp_1406, hsum⟩ := hx
  have hx0 : 0 < x := by linarith
  have prop_fld_972 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ
  have h_le_hyp_3710 : 0 < Y₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_step_hyp_46144
  set s : ℝ := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2 with hs
  have hs0 : 0 < s := by positivity
  set N : ℕ := ⌈MatrixLinearNs774 * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊ with hN
  set T : Finset ℕ := (Finset.Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ primeAbsDef_8 L) with hT
  have hTm : ∀ P ∈ T, P ∈ primeAbsDef_8 L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key : ℕ → (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) × (InfinitePlace L → ℤ × ℤ) × ℕ := fun P =>
    (Ideal.Quotient.mk _ (h_step_hyp_20498 P), infPlaceDef_32 s ((h_step_hyp_20498 P : 𝓞 L) : L), ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with h_eq_hyp_322
  set keys := (Finset.univ : Finset (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)})) ×ˢ
    (IsConvexMeasureIffPred2 (K := L) N ×ˢ Finset.range (⌊2 / ζ⌋₊ + 1)) with h_step_hyp_53128
  have hmaps : ∀ P ∈ T, key P ∈ keys := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    have h_step_hyp_13988 := h_step_hyp_46490 P hPs
    have hh : house ((h_step_hyp_20498 P : 𝓞 L) : L) ≤ MatrixLinearNs774 * (2 * Y₀) ^ ((1 : ℝ) / d) := by
      rw [AnalyticZeroFree.norm_le_lem_936 (by positivity)]
      intro σ
      refine (h_step_hyp_13988.2.2.2.2.2 σ).2.trans ?_
      gcongr
    have prod_prop_lem := witt_subspace_mem_lem_624 (R := MatrixLinearNs774 * (2 * Y₀) ^ ((1 : ℝ) / d)) hs0 hh
    rw [h_step_hyp_53128, h_eq_hyp_322]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨prod_prop_lem, ?_⟩
    rw [Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ (by positivity) prop_fld_972]
    nlinarith
  have hcard : (keys.card : ℝ) ≤ K / ζ ^ (d + 1) := by
    have h1 : keys.card = q * ((2 * N + 1) ^ d * (⌊2 / ζ⌋₊ + 1)) := by
      rw [h_step_hyp_53128, Finset.card_product, Finset.card_product, Finset.card_univ, finrank_card_eq_lem_34,
        Finset.card_range]
    rw [h1, Nat.cast_mul, hK, mul_div_assoc]
    gcongr
    exact core_arithmetic_le_lem_2544 hd hm h_mem_hyp_1704.le prop_fld_972 hζ1 h_le_hyp_3710
  set b : ℝ := c * Y₀ * ζ ^ (d + 1) / K with hb
  have polynomial_rings_eq_lem_496 : 0 < b := by rw [hb]; positivity
  have h_ne_zero_hyp_318 : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith [mul_pos hc h_le_hyp_3710]
  have h_step_hyp_29824 : keys.card • b ≤ ∑ P ∈ T, Real.log P := by
    rw [nsmul_eq_mul]
    calc (keys.card : ℝ) * b ≤ K / ζ ^ (d + 1) * b := by gcongr
      _ = c * Y₀ := by
        rw [hb]
        field_simp
      _ ≤ _ := hsum
  obtain ⟨y, -, hy⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ h_ne_zero_hyp_318.choose_spec⟩ h_step_hyp_29824
  set F := T.filter (fun P => key P = y) with hF
  have h_mem_hyp_4092 : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hy
    linarith
  set Y := F.min' h_mem_hyp_4092 with h_step_hyp_54166
  have h_step_hyp_59144 : Y ∈ F := F.min'_mem h_mem_hyp_4092
  have h_eq_hyp_4784 : Y ∈ T := (Finset.mem_filter.mp h_step_hyp_59144).1
  have h_step_hyp_58398 : key Y = y := (Finset.mem_filter.mp h_step_hyp_59144).2
  obtain ⟨h_step_hyp_32108, h_le_hyp_5164, h_mem_hyp_2592⟩ := hTm Y h_eq_hyp_4784
  obtain ⟨h_step_hyp_13272, h_le_hyp_15186, h_step_hyp_54560, -, h_step_hyp_23176, h_step_hyp_60038⟩ := h_step_hyp_46490 Y h_step_hyp_32108
  have prop_fld_1074 : Y.Prime := h_step_hyp_32108.1
  have h_le_hyp_11396 : x ^ A ≤ Y := h_step_hyp_46144.trans h_le_hyp_5164
  have h_witt_hyp_30 : m₀ < Y := by exact_mod_cast hxm.trans_le h_le_hyp_11396
  refine ⟨Y, F.erase Y, h_step_hyp_9778 Y, h_step_hyp_20498 Y, h_step_hyp_9778, h_le_hyp_11396, ?_, h_witt_hyp_30,
    ⟨h_step_hyp_13272.1, h_le_hyp_15186, h_step_hyp_32108, core_arithmetic_mem_of_ideal_lem_10 h_step_hyp_54560 h_step_hyp_23176, ?_, ?_⟩, ?_⟩
  · have hxB := Real.rpow_nonneg hx0.le B
    calc (Y : ℝ) ≤ 2 * Y₀ := h_mem_hyp_2592
      _ ≤ x * x ^ B := by nlinarith
      _ = x ^ (B + 1) := by rw [Real.rpow_add_one hx0.ne', mul_comm]
  · intro φ
    obtain ⟨h1, h2⟩ := h_step_hyp_60038 φ
    constructor
    · calc (Y : ℝ) ^ ((1 : ℝ) / d) = 1 / cg * (cg * (Y : ℝ) ^ ((1 : ℝ) / d)) := by
            rw [← mul_assoc, one_div_mul_cancel hcg.ne', one_mul]
        _ ≤ C * ‖φ (h_step_hyp_20498 Y : L)‖ := mul_le_mul h_le_hyp_1260 h1 (by positivity) val_fld_5594.le
    · exact h2.trans (mul_le_mul_of_nonneg_right h_step_hyp_31332 (by positivity))
  · intro P hP
    rw [Finset.mem_erase] at hP
    obtain ⟨h_step_hyp_49020, h_step_hyp_56518⟩ := hP
    have h_step_hyp_50318 : P ∈ T := (Finset.mem_filter.mp h_step_hyp_56518).1
    have primeZmodDef_58 : key P = y := (Finset.mem_filter.mp h_step_hyp_56518).2
    obtain ⟨hPs, h_lt_hyp_1850, hP2⟩ := hTm P h_step_hyp_50318
    obtain ⟨h_step_hyp_26598, h_le_hyp_10786, h_step_hyp_37432, -, h_step_hyp_37476, -⟩ := h_step_hyp_46490 P hPs
    have hPp : P.Prime := hPs.1
    have h_step_hyp_31808 : Y < P := lt_of_le_of_ne (F.min'_le P h_step_hyp_56518) (Ne.symm h_step_hyp_49020)
    have h_eq_hyp_7688 : m₀ < P := h_witt_hyp_30.trans h_step_hyp_31808
    have h_le_hyp_916 := primeZmodDef_58.trans h_step_hyp_58398.symm
    simp only [h_eq_hyp_322, Prod.mk.injEq] at h_le_hyp_916
    obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540, hq3⟩ := h_le_hyp_916
    refine ⟨hPs, h_step_hyp_31808, ?_, h_step_hyp_26598,
      core_arithmetic_prop_of_ideal_norm_ideal_lem hPp prop_fld_1074 hm h_eq_hyp_7688 h_step_hyp_49020 h_step_hyp_26598 h_le_hyp_10786 h_step_hyp_13272.1 h_le_hyp_15186 h_step_hyp_54560 h_step_hyp_23176, ?_⟩
    · have h_lt_hyp_1380 : 0 < ζ * Y₀ := by positivity
      have e1 : (P : ℝ) / (ζ * Y₀)     < ⌊(P : ℝ) / (ζ * Y₀)⌋₊ + 1 := Nat.lt_floor_add_one _
      have e2 : (⌊(Y : ℝ) / (ζ * Y₀)⌋₊ : ℝ) ≤ (Y : ℝ) / (ζ * Y₀) := Nat.floor_le (by positivity)
      rw [hq3] at e1
      have matrix_linear_eq_lem_9940 : (P : ℝ) / (ζ * Y₀) < (Y : ℝ) / (ζ * Y₀) + 1 := by linarith
      rw [div_lt_iff₀ h_lt_hyp_1380, add_mul, div_mul_cancel₀ _ h_lt_hyp_1380.ne', one_mul] at matrix_linear_eq_lem_9940
      nlinarith
    · have hh : house (((h_step_hyp_20498 P - h_step_hyp_20498 Y : 𝓞 L)) : L) ≤ m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d)) := by
        have h3 := witt_subspace_le_lem_338 hs0 norm_le_lem_540
        push_cast
        calc _ ≤ 2 * s := h3
          _ = _ := by rw [hs]; ring
      obtain ⟨w, hw, h_step_hyp_18508⟩ := core_arithmetic_le_of_ideal_lem_6 hm polynomial_rings_eq_lem_774 hh
      refine ⟨w, h_step_hyp_18508.trans ?_, ?_, ?_⟩
      · gcongr
      · rw [← hw]
        exact core_arithmetic_mem_of_ideal_lem_6 h_step_hyp_37432
      · rw [← hw]
        exact core_arithmetic_prop_of_ideal_prime_lem_10 hPp hm h_eq_hyp_7688 h_step_hyp_26598 h_step_hyp_37432 h_step_hyp_37476
  · have hsplit : ∑ P ∈ F.erase Y, Real.log P + Real.log Y = ∑ P ∈ F, Real.log P :=
      Finset.sum_erase_add _ _ h_step_hyp_59144
    have h_eq_hyp_1020 : Real.log Y ≤ Real.log (2 * Y₀) :=
      Real.log_le_log (by exact_mod_cast prop_fld_1074.pos) h_mem_hyp_2592
    have hl := diff_on_diff_exists_lem_8 Y₀ ζ h_step_hyp_46144 hζ
    have hmid : c / (2 * K) * Y₀ * ζ ^ (d + 1) = b / 2 := by
      rw [hb]
      field_simp
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 := by
      rw [div_le_iff₀ val_fld_5594]
      calc ζ ^ (d + 1) * Y ≤ ζ ^ (d + 1) * (2 * Y₀) := by gcongr
        _ = b / 2 * (4 * K / c) := by
          rw [hb]
          field_simp
          ring
        _ ≤ b / 2 * C := mul_le_mul_of_nonneg_left val_fld_4990 (by linarith)
    linarith

end AnalyticZeroFree
