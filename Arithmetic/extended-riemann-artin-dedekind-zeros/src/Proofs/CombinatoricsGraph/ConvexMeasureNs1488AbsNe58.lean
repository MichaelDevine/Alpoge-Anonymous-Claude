module
public import Proofs.ConvexMeasure.MatrixLinearNs370RealTendstoZmodEventuallyPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs570CoreArithmeticEqPart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570 Polynomial

theorem abs_ne_lem_58 (a b : ℤ) : min a (2 * b - a) = b - |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]; ring

theorem abs_le_lem_276 (a : ℤ) {q : ℤ} (hq : 0 ≤ q) {m n : ℕ} (h : m ≠ n) :
    q ≤ |a - q * m| + |a - q * n| := by
  have h1 := le_abs_self (a - q * m)
  have h2 := neg_le_abs (a - q * m)
  have h3 := le_abs_self (a - q * n)
  have h4 := neg_le_abs (a - q * n)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have hmn : (m : ℤ) + 1 ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith
  · have hmn : (n : ℤ) + 1 ≤ m := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith

theorem abs_le_lem_1474 {x : ℝ} (hx : 0 ≤ x) {o : ℕ} (ho : Odd o) :
    |x - ((2 * ⌊x / 2⌋₊ + 1 : ℕ) : ℝ)| ≤ |x - o| := by
  obtain ⟨m, rfl⟩ := ho
  have h1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have h2 : x / 2 < ⌊x / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊x / 2⌋₊ = k at h1 h2 ⊢
  have he : |x - ((2 * k + 1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  rcases lt_trichotomy m k with h | rfl | h
  · have artin_galois_eq_lem_782 : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ x - ((2 * m + 1 : ℕ) : ℝ) :=    by push_cast; linarith
      _ ≤ _ := le_abs_self _
  · exact le_refl _
  · have artin_galois_eq_lem_782 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ -(x - ((2 * m + 1 : ℕ) : ℝ))    := by push_cast; linarith
      _ ≤ _ := neg_le_abs _

variable {p : ℕ} [Fact p.Prime]

theorem abs_exists_of_coprime_card_lem (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) :
    ∃ i : ℕ, convexMeasureDef_200 (fun _ => a) N f g ≤ (p : ℤ) ^ i ∧
      (convexMeasureDef_200 (fun _ => a) N f g ≤ 0 ∨ ∃ o : ℕ, Odd o ∧
        convexMeasureDef_200 (fun _ => a) N f g ≤ (p : ℤ) ^ i - 3 * |(a : ℤ) - (p : ℤ) ^ i * o|) := by
  classical
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := poly_eq_zero_of_mvpoly_lem_4 h hD
  have h_eq_hyp_3386 : natDegDef_16 f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [coprime_nat_deg_eq_zero_lem, h0, mul_zero]
  refine ⟨i, ?_⟩
  rw [sum_mem_of_coprime_lem a N h hD]
  simp_rw [combinatorics_graph_eq_of_coprime_zmod_lem hc h_eq_hyp_3386 i, coprime_nat_deg_eq_zero_lem]
  have h_step_hyp_3308 := card_sum_le_lem_130 hW N
  rw [h3] at h_step_hyp_3308
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton] at h_step_hyp_3308 ⊢
  push_cast
  simp only [abs_ne_lem_58]
  have polynomial_rings_eq_lem_1442 : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize valPrimeSpectrumDef_6 x (natDegDef_16 f₀ g₀) (convexMeasureDef_430 x f₀ g₀) = o₁ at h_step_hyp_3308 ⊢
  generalize valPrimeSpectrumDef_6 y (natDegDef_16 f₀ g₀) (convexMeasureDef_430 y f₀ g₀) = o₂ at h_step_hyp_3308 ⊢
  generalize valPrimeSpectrumDef_6 z (natDegDef_16 f₀ g₀) (convexMeasureDef_430 z f₀ g₀) = artinGaloisDef_346 at h_step_hyp_3308 ⊢
  generalize natDegDef_16 f₀ g₀ = D at h_step_hyp_3308 ⊢
  generalize (p : ℤ) ^ i = q at polynomial_rings_eq_lem_1442 ⊢
  have hsN : o₁ + o₂ + artinGaloisDef_346 ≤ 2 * D + 1 := by omega
  have hs : (o₁ : ℤ) + o₂ + artinGaloisDef_346 ≤ 2 * D + 1 := by exact_mod_cast hsN
  have hA₁ := abs_nonneg ((a : ℤ) - q * o₁)
  have hA₂ := abs_nonneg ((a : ℤ) - q * o₂)
  have h_exists_hyp_70 := abs_nonneg ((a : ℤ) - q * artinGaloisDef_346)
  have hqs := mul_le_mul_of_nonneg_left hs polynomial_rings_eq_lem_1442
  refine ⟨by nlinarith, ?_⟩
  by_cases hle : o₁ + o₂ + artinGaloisDef_346 ≤ 2 * D
  · left
    have hs' : (o₁ : ℤ) + o₂ + artinGaloisDef_346 ≤ 2 * D := by exact_mod_cast hle
    have := mul_le_mul_of_nonneg_left hs' polynomial_rings_eq_lem_1442
    nlinarith
  · have h_ne_zero_hyp_1822 : (o₁ : ℤ) + o₂ + artinGaloisDef_346 = 2 * D + 1 := by
      exact_mod_cast (by omega : o₁ + o₂ + artinGaloisDef_346 = 2 * D + 1)
    have h_step_hyp_14030 : q * ((o₁ : ℤ) + o₂ + artinGaloisDef_346) = q * (2 * D + 1) := by rw [h_ne_zero_hyp_1822]
    by_cases heq : o₁ = o₂ ∧ o₂ = artinGaloisDef_346
    · obtain ⟨h12, h23⟩ := heq
      right
      refine ⟨o₁, Nat.odd_iff.mpr (by omega), ?_⟩
      rw [← h23, ← h12] at h_step_hyp_14030 ⊢
      nlinarith
    · left
      rcases not_and_or.mp heq with coeff_ne_zero_of_val_lem | coeff_ne_zero_of_val_lem
      · have := abs_le_lem_276 (a : ℤ) polynomial_rings_eq_lem_1442 coeff_ne_zero_of_val_lem
        nlinarith
      · have := abs_le_lem_276 (a : ℤ) polynomial_rings_eq_lem_1442 coeff_ne_zero_of_val_lem
        nlinarith

theorem abs_le_of_card_zmod_lem (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : ℝ≥0}
    (hω : 3 * (ω : ℝ) ≤ 2 * p) :
    ∃ e : ℕ, Odd e ∧ (zmodZmodDef_264 N ω : ℝ) ≤ max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) := by
  refine ⟨2 * ⌊(ω : ℝ) / 2⌋₊ + 1, ⟨_, rfl⟩, ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  set e : ℕ := 2 * ⌊(ω : ℝ) / 2⌋₊ + 1 with he
  set b : ℝ := max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) with hb
  have hb1 : 1 / (p : ℝ) ≤ b := le_max_left _ _
  have hb2 : 1 - 3 * |(ω : ℝ) - e| ≤ b := le_max_right _ _
  have h_lt_hyp_1746 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  refine core_arithmetic_le_of_coprime_zmod_lem N ω (c := 6) ?_
  intro E f g hfg
  have h_step_hyp_49208 : (0 : ℝ) < (p : ℝ) ^ E := by positivity
  have h_eq_hyp_6258 : 0 ≤ b * (p : ℝ) ^ E := mul_nonneg h_lt_hyp_1746.le h_step_hyp_49208.le
  have polynomial_rings_lt_lem_106 : (core_arithmetic_eq_of_matrix_lem_476 p ω E : ℝ) ≤ (p : ℝ) ^ E * ω := core_arithmetic_le_lem_6248 p ω E
  have matrix_linear_eq_lem_2406 : (p : ℝ) ^ E * ω < core_arithmetic_eq_of_matrix_lem_476 p ω E + 2 := core_arithmetic_lt_lem_662 p ω E
  generalize core_arithmetic_eq_of_matrix_lem_476 p ω E = a at polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 ⊢
  by_cases hD : natDegDef_16 f g = 0
  · have h0 := card_le_of_coprime_lem_10 a N hfg hD
    rw [hN] at h0
    push_cast at h0
    have h_deriv_hyp_28 : convexMeasureDef_200 (fun _ => a) N f g ≤ 0 := by
      have : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      linarith
    have : (convexMeasureDef_200 (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h_deriv_hyp_28
    linarith
  obtain ⟨i, val_fld_2938, val_fld_4718⟩ := abs_exists_of_coprime_card_lem a hN hfg hD
  have hR1 : (convexMeasureDef_200 (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast val_fld_2938
  rcases val_fld_4718 with h0 | ⟨o, ho, hlt⟩
  · have : (convexMeasureDef_200 (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h0
    linarith
  have hR : (convexMeasureDef_200 (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i - 3 * |(a : ℝ) - (p : ℝ) ^ i * o| := by
    exact_mod_cast hlt
  rcases lt_trichotomy i E with hi | hi | hi
  · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ E := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h1 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ E := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
    have := mul_le_mul_of_nonneg_right hb1 h_step_hyp_49208.le
    linarith
  · rw [hi] at hR
    have h_step_hyp_47996 := abs_le_lem_1474 ω.coe_nonneg ho
    have h1 : (p : ℝ) ^ E * |(ω : ℝ) - o| = |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| := by
      rw [← mul_sub, abs_mul, abs_of_pos h_step_hyp_49208]
    have h2 : |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| ≤
        |(p : ℝ) ^ E * ω - a| + |(a : ℝ) - (p : ℝ) ^ E * o| := abs_sub_le _ _ _
    have h3 : |(p : ℝ) ^ E * ω - a| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h4 := mul_le_mul_of_nonneg_left h_step_hyp_47996 h_step_hyp_49208.le
    have h5 := mul_le_mul_of_nonneg_right hb2 h_step_hyp_49208.le
    nlinarith
  · have h_le_hyp_1830 : (1 : ℝ) ≤ o := Nat.one_le_cast.mpr ho.pos
    have hpi : (p : ℝ) ^ E * p ≤ (p : ℝ) ^ i := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h3 := mul_le_mul_of_nonneg_left hω h_step_hyp_49208.le
    have habs : (p : ℝ) ^ i * o - a ≤ |(a : ℝ) - (p : ℝ) ^ i * o| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hpo : (p : ℝ) ^ i ≤ (p : ℝ) ^ i * o := le_mul_of_one_le_right (by positivity) h_le_hyp_1830
    nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs1488
