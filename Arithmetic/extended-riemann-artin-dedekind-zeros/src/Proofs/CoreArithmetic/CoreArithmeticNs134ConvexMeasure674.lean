module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleHelpersConvexMeasureLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMovePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs134CoreArithmeticEqPart5
public import Proofs.CoreArithmetic.CoreArithmeticNs134ConvexMeasureLePart3

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem convex_measure_prop_lem_674 {y : A.M.F} {R N : ℕ} (hN : 0 < N) (h : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : ConvexMeasureNs1194 y (N : ℝ)⁻¹ R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a => ?_, h2, fun a ha => ?_⟩
  · have e : a / (N : ℝ)⁻¹ = a * N := by rw [div_inv_eq_mul]
    rw [e]
    have c1 : a * N ≤ (⌈a * N⌉ : ℝ) := Int.le_ceil _
    have c2 : ⌈a * (N : ℝ)⌉ ≤ ⌈a⌉ * (N : ℤ) := Int.ceil_le.mpr (by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hN'.le)
    have h_le_hyp_13938 : (⌈a * (N : ℝ)⌉ : ℝ) ≤ (⌈a⌉ : ℝ) * N := by exact_mod_cast c2
    have hab : a ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := by
      calc a = (N : ℝ)⁻¹ * (a * N) := by field_simp
        _ ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := mul_le_mul_of_nonneg_left c1 (inv_nonneg.mpr hN'.le)
    have hb : (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (⌈a⌉ : ℝ) := by
      calc (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (N : ℝ)⁻¹ * ((⌈a⌉ : ℝ) * N) :=
            mul_le_mul_of_nonneg_left h_le_hyp_13938 (inv_nonneg.mpr hN'.le)
        _ = ⌈a⌉ := by field_simp
    have hc : ⌈(N : ℝ)⁻¹ * ⌈a * N⌉⌉ = ⌈a⌉ :=
      le_antisymm (Int.ceil_le.mpr hb) (Int.ceil_mono hab)
    rw [h1 a, h1 ((N : ℝ)⁻¹ * ⌈a * N⌉), hc]
  · rw [h1 a]
    have hlt : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.mpr (by exact_mod_cast ha)
    have hle : ((R : ℝ) + 1) ≤ (⌈a⌉ : ℝ) := by
      have : (R : ℤ) + 1 ≤ ⌈a⌉ := hlt
      exact_mod_cast this
    apply le_antisymm _ bot_le
    calc y.step (⌈a⌉ : ℝ) ≤ y.step ((R : ℝ) + 1) := y.anti hle
      _ = ⊥ := h3

theorem core_arithmetic_le_of_prime_disjoint_lem {B : ℕ} [NeZero B] {I : Fin B → Finset CombinatoricsGraphNs16}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) (ν : ConvexMeasureNs A) (c : Nat.Primes → Fin B) {a : ℝ}
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, ConvexMeasureNs118.size ν c i ≤ a) {C : ℝ} (hC : 18 * 96 + 33 ≤ C)
    {y : A.M.F} {R : ℕ} (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (h_log_eq_hyp_4 : ∀ N : ℕ, 0 < N → ConvexMeasureNs1194 y (N : ℝ)⁻¹ R)
    (h_mem_hyp_3636 : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ R) :
    -d.logSumDef_14 ν y ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 +
      C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  obtain ⟨h_le_hyp_1730, h_step_hyp_54072, h_le_hyp_2972, h_le_hyp_13302, h_le_hyp_1734⟩ := core_arithmetic_le_lem_5334 hB1
  have ha0 : 0 ≤ a := le_trans (ConvexMeasureNs118.convex_measure_le_lem_356 ν c ⟨0, NeZero.pos B⟩) (size_le _)
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := dist_nonneg
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log (2 + R * B * a) :=
    Real.log_le_log (by norm_num) (by have h0 : 0 ≤ (R : ℝ) * B * a := (by positivity); linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hℓ : (1 / 2 : ℝ) ≤ Real.log (2 + R * B * a) := le_trans polynomial_rings_mem_of_mvpoly_poly_lem_170 h_log_eq_hyp_6
  have h_step_hyp_47216 : -d.logSumDef_14 ν y ≤ B * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    have := ConvexMeasureNs118.convex_measure_le_lem_2126 d ν c size_le Finset.univ polynomial_rings_eq_lem_7266
    rwa [ConvexMeasureNs118.matrix_lt_lem_66] at this
  have val_fld_5822 : 0 ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by positivity
  have val_fld_5594 : (0 : ℝ) ≤ C := by linarith
  by_cases h_mem_hyp_3830 : a ≤ 1 ∨ R = 0
  · have h1 : (B : ℝ) * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ B * R := by
      rcases h_mem_hyp_3830 with h | h
      · have : a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ 1 * R := mul_le_mul h h_mem_hyp_3636 core_arithmetic_le_lem_1142 (by norm_num)
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
        linarith
      · have : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ 0 := by rw [h] at h_mem_hyp_3636; simpa using h_mem_hyp_3636
        have : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 = 0 := le_antisymm this core_arithmetic_le_lem_1142
        rw [this, h]; simp
    have h2 : (B : ℝ) * R ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right h_le_hyp_1734 h_step_hyp_14068
    have h3 : (B : ℝ) ^ (3 / 2 : ℝ) * R ≤ C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := by positivity
      have : (1 : ℝ) ≤ C * Real.log (2 + R * B * a) := by
        have := mul_le_mul (show (1761 : ℝ) ≤ C by linarith) hℓ (by norm_num) val_fld_5594
        linarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    linarith
  · push_neg at h_mem_hyp_3830
    obtain ⟨polynomial_rings_lt_lem_106, h_ne_zero_hyp_1972⟩ := h_mem_hyp_3830
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_ne_zero_hyp_1972
    have ha : 0 < a := by linarith
    set β := (B : ℝ) ^ (3 / 4 : ℝ) with h_step_hyp_31898
    set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊ with h_step_hyp_57466
    have h_exp_le_hyp_112 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
    have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (N : ℝ)⁻¹ with h_step_hyp_59250
    have hδ : 0 < δ := inv_pos.mpr hN'
    have h_eq_hyp_1956 : ((R * N : ℕ) : ℝ) * δ = R := by rw [h_step_hyp_59250]; push_cast; field_simp
    have hr1 : (1 : ℝ) ≤ ((R * N : ℕ) : ℝ) := by
      have : 1 ≤ R * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h_ne_zero_hyp_1972 hN.ne')
      exact_mod_cast this
    have hr : δ ≤ ((R * N : ℕ) : ℝ) * δ := le_mul_of_one_le_left hδ.le hr1
    set ϱ := norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + 1 / a with h_step_hyp_26114
    have h_lt_hyp_82 : 0 < ϱ := by positivity
    have h_step_hyp_56770 : 1 ≤ a * ϱ := by
      rw [h_step_hyp_26114, mul_add, mul_one_div_cancel ha.ne']
      have := mul_nonneg ha.le core_arithmetic_le_lem_1142
      linarith
    set Λ := 2 * β * a / ϱ with h_step_hyp_40176
    have hΛ : 0 < Λ := by positivity
    set ε := 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 +
      3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ with h_step_hyp_16728
    have h_log_hyp_230 : 0 ≤ Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ]; linarith
    have hε : 0 < ε := by
      have : 0 < 3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ := by positivity
      have : 0 ≤ 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 := by
        positivity
      linarith
    have hz : y ∈ ConvexMeasureNs118.CoreArithmeticNs2422 A δ (((R * N : ℕ) : ℝ) * δ) := ⟨polynomial_rings_eq_lem_7266, by rw [h_eq_hyp_1956]; exact h_log_eq_hyp_4 N hN⟩
    obtain ⟨t, ht, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := ConvexMeasureNs118.witt_subspace_exists_lem_6 d ν c hI fixed size_le (core_arithmetic_eq_lem_21612 d le_rfl) hδ hΛ hε hr
      le_rfl hz
    have h_step_hyp_32482 : β ^ 2 = (B : ℝ) * √(B : ℝ) := by rw [h_le_hyp_1730, h_step_hyp_54072]
    have hch := convex_measure_le_lem_3554 h_le_hyp_2972 h_step_hyp_32482 (Nat.cast_nonneg B) ha h_lt_hyp_82 hε.le rfl ht
    have h_le_hyp_14324 : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 ≤ ϱ ^ 2 := by
      have : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ ϱ := by
        have h0 : 0 < 1 / a := (by positivity)
        rw [h_step_hyp_26114]; linarith
      exact pow_le_pow_left₀ core_arithmetic_le_lem_1142 this 2
    have h_le_hyp_7854 : Λ / 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 ≤ Λ / 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_left h_le_hyp_14324 (by positivity)
    have prop_fld_734 : ε ≤ 192 * R * Real.log (2 + R * B * a) + 3 / 2 * R := by
      have e1 : 2 * (R : ℝ) / δ = 2 * R * N := by
        rw [h_step_hyp_59250, div_inv_eq_mul]
      have hm := log_le_lem_1152 hR1 hB1 polynomial_rings_lt_lem_106.le
      have h_le_hyp_152 : Λ * δ ≤ 1 := by
        rw [h_step_hyp_40176, h_step_hyp_59250, div_mul_eq_mul_div, div_le_one (by positivity)]
        have h1 : 2 * β * a ≤ 2 * B * a := by
          have := mul_le_mul_of_nonneg_right h_le_hyp_13302 ha.le
          linarith
        have h2 : 2 * (B : ℝ) * a ≤ 2 * B * a ^ 2 * ϱ := by
          have : 2 * (B : ℝ) * a * 1 ≤ 2 * B * a * (a * ϱ) := mul_le_mul_of_nonneg_left h_step_hyp_56770 (by positivity)
          linarith
        have h3 : 2 * (B : ℝ) * a ^ 2 * ϱ ≤ N * ϱ := mul_le_mul_of_nonneg_right h_exp_le_hyp_112 h_lt_hyp_82.le
        calc 2 * β * a * (N : ℝ)⁻¹ ≤ (N * ϱ) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN'.le)
          _ = ϱ := by field_simp
      rw [h_step_hyp_16728, h_eq_hyp_1956, e1]
      have : 3 / 2 * Λ * R * δ ≤ 3 / 2 * R := by
        have := mul_le_mul_of_nonneg_left h_le_hyp_152 (by positivity : (0 : ℝ) ≤ 3 / 2 * R)
        linarith
      have : 96 * (R : ℝ) * Real.log (2 * R * N) / 2 ≤ 192 * R * Real.log (2 + R * B * a) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 48 * R)
        linarith
      linarith
    have hsum : -d.logSumDef_14 ν y ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by linarith
    have h_le_hyp_3258 : 3 * β * a * ϱ = 3 * β * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + 3 * β := by
      rw [h_step_hyp_26114]; field_simp
    have h_prod_mem_hyp_30 : 3 * β ≤ 3 * β ^ 2 * R := by
      have e1 : β * 1 ≤ β * β := mul_le_mul_of_nonneg_left h_le_hyp_2972 (by linarith)
      have e2 : β ^ 2 * 1 ≤ β ^ 2 * R := mul_le_mul_of_nonneg_left hR1 (sq_nonneg _)
      have matrix_linear_eq_lem_9940 : β ^ 2 = β * β := sq β
      linarith [e1, e2, matrix_linear_eq_lem_9940]
    have h_ne_zero_hyp_1696 : 0 ≤ β ^ 2 := sq_nonneg β
    have h_eq_hyp_32 : 9 * β ^ 2 * ε ≤ 9 * β ^ 2 * (192 * R * Real.log (2 + R * B * a) + 3 / 2 * R) :=
      mul_le_mul_of_nonneg_left prop_fld_734 (by positivity)
    have hfin : -d.logSumDef_14 ν y ≤ 3 * β * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + 1761 * β ^ 2 * R * Real.log (2 + R * B * a) := by
      have : 33 / 2 * β ^ 2 * R ≤ 33 * β ^ 2 * R * Real.log (2 + R * B * a) := by
        have hp : 0 ≤ β ^ 2 * R := by positivity
        have := mul_le_mul_of_nonneg_left hℓ hp
        linarith
      linarith
    rw [h_le_hyp_1730] at hfin
    have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have : 0 ≤ Real.log (2 + R * B * a) := by linarith
      positivity
    have h5 : 3 * β * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ 5 * β * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
      have : 0 ≤ β * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by positivity
      linarith
    have core_arithmetic_eq_lem_23628 : 1761 * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) ≤
        C * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) := mul_le_mul_of_nonneg_right (by linarith) hp
    linarith

theorem convex_measure_eq_lem_1618 {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.IsLogPrimeDisjointLePred C := by
  intro B I g ν c a hI hfix hsize y R polynomial_rings_eq_lem_7266 hy
  haveI : NeZero B := ⟨by rintro rfl; exact (c ⟨2, Nat.prime_two⟩).elim0⟩
  have h_val_hyp_268 : ∀ ℓ ∈ (ConvexMeasureNs118.move ν g⁻¹).supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))),
      h • (ConvexMeasureNs118.move ν g⁻¹).n ℓ = (ConvexMeasureNs118.move ν g⁻¹).n ℓ := by
    intro ℓ hℓ h hh
    show h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ν.n ℓ
    have := hfix ℓ hℓ h hh
    calc h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ((g * h * g⁻¹) • ν.n ℓ) := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g⁻¹ • ν.n ℓ := by rw [this]
  have hsize' : ∀ i, ConvexMeasureNs118.size (ConvexMeasureNs118.move ν g⁻¹) c i ≤ a := fun i => by
    rw [ConvexMeasureNs118.convex_measure_eq_lem_2826]; exact hsize i
  have key := core_arithmetic_le_of_prime_disjoint_lem d hI (ConvexMeasureNs118.move ν g⁻¹) c h_val_hyp_268 hsize' hC
    (y := A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g⁻¹ y) (polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g⁻¹)
    (fun N hN => ConvexMeasureNs118.convex_measure_eq_lem_1128 g⁻¹ (convex_measure_prop_lem_674 hN hy))
    (by rw [ConvexMeasureNs118.combinatorics_graph_eq_lem_1390]; exact WittSubspaceNs838.matrix_linear_le_lem_668 hy)
  rw [ConvexMeasureNs118.convex_measure_mem_lem_360 d ν g⁻¹ polynomial_rings_eq_lem_7266, ConvexMeasureNs118.combinatorics_graph_eq_lem_1390] at key
  exact key

end AnalyticZeroFree.CoreArithmeticNs134
