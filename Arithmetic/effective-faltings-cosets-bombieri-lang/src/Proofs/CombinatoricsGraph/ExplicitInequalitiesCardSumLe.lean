module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceNs52

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

private lemma card_sum_le_lem_32 {s : Finset ℕ} {Z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hs : s.card ≤ Z)
    (h_ne_zero_hyp_1822 : ∀ d ∈ s, d ≤ Z) : ∑ d ∈ s, (d : ℝ) ^ ε ≤ (Z : ℝ) ^ (1 + ε) := by
  calc ∑ d ∈ s, (d : ℝ) ^ ε ≤ s.card • (Z : ℝ) ^ ε :=
        Finset.sum_le_card_nsmul _ _ _ fun d hd =>
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h_ne_zero_hyp_1822 d hd) hε
    _ ≤ (Z : ℝ) * (Z : ℝ) ^ ε := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = (Z : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add' (Nat.cast_nonneg _) (by linarith), Real.rpow_one]

private lemma linear_recurrence_le_lem_78 {X : ℝ} (hX : 1 ≤ X) {z : ℝ} (hz : z ≤ 0) :
    (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ 2 ^ (-z) * X ^ (z / 4) := by
  have val_fld_5822 : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have h_le_hyp_11368 : (1 : ℝ) ≤ ⌊X ^ (1 / 4 : ℝ)⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using val_fld_5822)
  have hlt := Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ))
  calc (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ (X ^ (1 / 4 : ℝ) / 2) ^ z :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hz
    _ = 2 ^ (-z) * X ^ (z / 4) := by
        rw [Real.div_rpow (by linarith) (by norm_num), ← Real.rpow_mul (by linarith),
          Real.rpow_neg (by norm_num), show 1 / 4 * z = z / 4 by ring, div_eq_mul_inv, mul_comm]

private lemma convex_measure_le_lem_2600 {X a b : ℝ} (hX : 1 ≤ X) (h : 1 + a ≤ b) : X * X ^ a ≤ X ^ b := by
  calc X * X ^ a = X ^ (1 + a) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX h

theorem combinatorics_graph_prop_lem_1060 : ∀ (hT : CombinatoricsGraphNs204) (hL : CombinatoricsGraphNs790) (hS : CoreArithmeticNs3324)
    (hP : IsAbsLePred88) (hK : IsSeparableCoeffNatDegLePred12) (hV : CombinatoricsGraphNs970) (hD : IsAbsSumLePred30)
    (hW : IsSumLePred74), IsLinearRecurrenceEqPred138 := by
  intro hT hL hS hP hR hV hD hW f H k N Cb hf hr hH hk hN h_step_hyp_23802 X
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (N : ℝ) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 100 := ⟨_, rfl⟩
  have h_le_hyp_6158 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have h_lt_hyp_1032 : 0 < η := by rw [hη]; positivity
  have h_le_hyp_6070 : η ≤ 1 / 8 := by rw [hη]; exact one_div_le_one_div_of_le (by norm_num) h_le_hyp_6158
  have hε0 : 0 < ε := by rw [hε]; norm_num
  have h_step_hyp_3714 : 1 / ((100 : ℕ) : ℝ) = ε := by rw [hε]; norm_num
  obtain ⟨K, h_step_hyp_26958⟩ : ∃ K : ℝ, K = ((coreArithmeticDef_1260 f.natDegree H k * coreArithmeticDef_2496 f.natDegree 100 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨K₂, h_step_hyp_32302⟩ : ∃ K₂ : ℝ, K₂ = ((coreArithmeticDef_1260 f.natDegree H 2 * coreArithmeticDef_2496 f.natDegree 100 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : ℝ, A = (coreArithmeticDef_128 f.natDegree H N : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := h_step_hyp_26958 ▸ Nat.cast_nonneg _
  have h_le_hyp_9976 : 0 ≤ K₂ := h_step_hyp_32302 ▸ Nat.cast_nonneg _
  have h_ne_zero_hyp_1368 : 0 ≤ A := h_step_hyp_60346 ▸ Nat.cast_nonneg _
  have hK : ∀ d : ℕ, Squarefree d → (abelianHeightsDef_528 f (d ^ k) : ℝ) ≤ K * (d : ℝ) ^ ε := by
    rw [h_step_hyp_26958, hε]
    exact hR f H k hf hr hH (by omega)
  have hK₂ : ∀ d : ℕ, Squarefree d → (abelianHeightsDef_528 f (d ^ 2) : ℝ) ≤ K₂ * (d : ℝ) ^ ε := by
    rw [h_step_hyp_32302, hε]
    exact hR f H 2 hf hr hH (by norm_num)
  have hC' : ∀ Y : ℕ, 1 ≤ Y → |sumDef_456 f k - ∑ d ∈ Finset.Icc 1 Y,
      (ArithmeticFunction.moebius d : ℝ) * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k| ≤ 2 * K * (Y : ℝ) ^ (1 + ε - k) := by
    rw [h_step_hyp_26958, ← h_step_hyp_3714]
    exact hD f k _ 100 hk (by norm_num) fun d hd => by rw [h_step_hyp_3714, ← h_step_hyp_26958]; exact hK d hd
  have h_le_hyp_8244 : ∀ Y Z : ℕ, 1 ≤ Y →
      ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-(2 - ε)) ≤ 2 * (Y : ℝ) ^ (1 - (2 - ε)) := by
    simpa only [Nat.cast_ofNat] using hW 2 (2 - ε) (by norm_num) (by rw [hε]; norm_num)
  have hA : ∀ m : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤ A * (X : ℝ) ^ (η / 4) := by
    intro m hm h_eq_hyp_2828 h0
    rw [h_step_hyp_60346, show η / 4 = 1 / (4 * (N : ℝ)) by rw [hη]; ring]
    exact hV f H N hr (by omega) hH m X hm h_eq_hyp_2828 h0
  have hCB : ∀ X : ℕ, (primeSpectrumIdealNormIdealDef_4 f X : ℝ) ≤ Cb * (X : ℝ) ^ (1 - η) := by
    rw [hη]
    exact h_step_hyp_23802
  have matrix_linear_eq_lem_5150 : (1 : ℝ) - 1 / ((2 * N : ℕ) : ℝ) = 1 - η / 2 := by
    rw [hη]
    push_cast
    ring
  rw [matrix_linear_eq_lem_5150]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ (-(ε - 1)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have norm_le_lem_26 : c ≤ 2 := by
    rw [hc]
    calc (2 : ℝ) ^ (-(ε - 1)) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hε]; norm_num)
      _ = 2 := Real.rpow_one 2
  obtain ⟨artinGaloisDef_1328, prop_fld_2202⟩ : ∃ artinGaloisDef_1328 : ℝ, artinGaloisDef_1328 = (Cb : ℝ) + K₂ * 2 * c + K₂ := ⟨_, rfl⟩
  have h_le_hyp_7034 : (f.natDegree : ℝ) + A * artinGaloisDef_1328 + K + 2 * K * c ≤ (coreArithmeticDef_2482 f.natDegree H k N Cb : ℝ) := by
    have e : (coreArithmeticDef_2482 f.natDegree H k N Cb : ℝ) = f.natDegree + A * (Cb + 5 * K₂) + 5 * K := by
      rw [h_step_hyp_60346, h_step_hyp_26958, h_step_hyp_32302]
      unfold coreArithmeticDef_2482
      push_cast
      ring
    have h1 : A * artinGaloisDef_1328 ≤ A * (Cb + 5 * K₂) := mul_le_mul_of_nonneg_left (by rw [prop_fld_2202]; nlinarith) h_ne_zero_hyp_1368
    rw [e]
    nlinarith
  clear h_step_hyp_26958 h_step_hyp_32302 h_step_hyp_60346 hR hV hD hW h_step_hyp_23802
  have hXe : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h_le_hyp_7034 hXe)
  clear h_le_hyp_7034
  rcases Nat.eq_zero_or_pos X with rfl | hX1
  · have h0 : (0 : ℝ) ^ (1 - η / 2) = 0 := Real.zero_rpow (by linarith)
    simp [cardAbsDef_2, h0]
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at hr
  have core_arithmetic_eq_lem_1694 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hx0 : (0 : ℝ) < X := by linarith
  have mvpoly_poly_ideal_exists_lem_42 : ∀ a b : ℝ, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  set Y : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have h_step_hyp_6890 : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have h_le_hyp_11368 : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have h_le_hyp_1716 : (1 : ℝ) ≤ Y := by exact_mod_cast h_le_hyp_11368
  have h_le_hyp_4524 : (Y : ℝ) ^ (ε - 1) ≤ c * (X : ℝ) ^ ((ε - 1) / 4) := by
    rw [hc]
    exact linear_recurrence_le_lem_78 hx1 (by linarith)
  have h_lt_hyp_2004 : (Y : ℝ) ^ (1 + ε) ≤ (X : ℝ) ^ (1 / 4 * (1 + ε)) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (by positivity) h_step_hyp_6890 (by linarith)
  set S₁ := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * cardAbsDef_4 f (d ^ k) X
  set P := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k
  have hsplit : |(cardAbsDef_2 f k X : ℝ) - sumDef_456 f k * X| ≤
      |(cardAbsDef_2 f k X : ℝ) - S₁| + |S₁ - X * P| + X * |sumDef_456 f k - P| := by
    have e : (cardAbsDef_2 f k X : ℝ) - sumDef_456 f k * X =
        ((cardAbsDef_2 f k X : ℝ) - S₁) + (S₁ - X * P) + (X : ℝ) * (P - sumDef_456 f k) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X), abs_sub_comm P]
  have h1 := hT f k Y X (by omega) core_arithmetic_eq_zero_lem_46
  have h2 := hS f k Y X (by omega)
  have h3 := hC' Y h_le_hyp_11368
  have h4 := hL f k Y X hk h_le_hyp_11368
  have witt_subspace_eq_zero_lem_174 : (Y : ℝ) * f.natDegree ≤ f.natDegree * (X : ℝ) ^ (1 - η / 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h_step_hyp_6890.trans (mvpoly_poly_ideal_exists_lem_42 _ _ (by linarith))) (Nat.cast_nonneg _)
  have h_eq_hyp_310 : ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (abelianHeightsDef_528 f (d ^ k) : ℝ) ≤ K * (X : ℝ) ^ (1 - η / 2) := by
    calc ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (abelianHeightsDef_528 f (d ^ k) : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 Y with Squarefree d, K * (d : ℝ) ^ ε :=
          Finset.sum_le_sum fun d hd => hK d (Finset.mem_filter.mp hd).2
      _ = K * ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (d : ℝ) ^ ε := by rw [Finset.mul_sum]
      _ ≤ K * (Y : ℝ) ^ (1 + ε) := by
          refine mul_le_mul_of_nonneg_left (card_sum_le_lem_32 hε0.le ?_ fun d hd => ?_) hK0
          · exact (Finset.card_filter_le _ _).trans (by simp)
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      _ ≤ K * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (h_lt_hyp_2004.trans (mvpoly_poly_ideal_exists_lem_42 _ _ (by linarith))) hK0
  have htail : (X : ℝ) * |sumDef_456 f k - P| ≤ 2 * K * c * (X : ℝ) ^ (1 - η / 2) := by
    have h_step_hyp_15586 : (Y : ℝ) ^ (1 + ε - k) ≤ (Y : ℝ) ^ (ε - 1) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_1716 (by linarith)
    calc (X : ℝ) * |sumDef_456 f k - P| ≤ X * (2 * K * (c * (X : ℝ) ^ ((ε - 1) / 4))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hx0.le
          exact mul_le_mul_of_nonneg_left (h_step_hyp_15586.trans h_le_hyp_4524) (by positivity)
      _ = 2 * K * c * (X * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ 2 * K * c * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (convex_measure_le_lem_2600 hx1 (by linarith)) (by positivity)
  have log_height_le_lem_26 : ∀ e ∈ {e ∈ Finset.Ioc Y (Y * Nat.sqrt X) | Squarefree e},
      (cardAbsDef_4 f (e ^ 2) X : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) + K₂ * (e : ℝ) ^ ε := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_Ioc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have hρ := hK₂ e he.2
    have hpc := (abs_le.mp (hP f (e ^ 2) X (Nat.one_le_pow _ _ (by omega)))).2
    have hq : (X : ℝ) * abelianHeightsDef_528 f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
      calc (X : ℝ) * abelianHeightsDef_528 f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * (K₂ * (e : ℝ) ^ ε) / ((e ^ 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = X * K₂ * ((e : ℝ) ^ ε / (e : ℝ) ^ 2) := by push_cast; ring
        _ = X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
            rw [show -(2 - ε) = ε - 2 by ring, Real.rpow_sub he0, Real.rpow_two]
    linarith
  have h_step_hyp_59316 : ((Y * Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hs : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_eq_rpow _).le
    calc ((Y * Nat.sqrt X : ℕ) : ℝ) = Y * (Nat.sqrt X : ℝ) := by push_cast; ring
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul h_step_hyp_6890 hs (by positivity) (by positivity)
      _ = (X : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have val_fld_1424 : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      2 * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
    calc _ ≤ ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), (e : ℝ) ^ (-(2 - ε)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 2 * (Y : ℝ) ^ (1 - (2 - ε)) := h_le_hyp_8244 Y _ h_le_hyp_11368
      _ ≤ 2 * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
          rw [show 1 - (2 - ε) = ε - 1 by ring]
          exact mul_le_mul_of_nonneg_left h_le_hyp_4524 (by norm_num)
  have val_fld_2760 : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      (X : ℝ) ^ (3 / 4 * (1 + ε)) := by
    refine (card_sum_le_lem_32 (Z := Y * Nat.sqrt X) hε0.le ?_ fun e he => ?_).trans ?_
    · exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2
    · rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow (by positivity) h_step_hyp_59316 (by linarith)
  have artin_galois_eq_lem_3870 := Finset.sum_le_sum log_height_le_lem_26
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at artin_galois_eq_lem_3870
  have hb : (primeSpectrumIdealNormIdealDef_4 f X : ℝ) ≤ Cb * (X : ℝ) ^ (1 - 3 * η / 4) :=
    (hCB X).trans (mul_le_mul_of_nonneg_left (mvpoly_poly_ideal_exists_lem_42 _ _ (by linarith)) (Nat.cast_nonneg _))
  have hA1 : (X : ℝ) * K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) := by
    calc _ ≤ (X : ℝ) * K₂ * (2 * (c * (X : ℝ) ^ ((ε - 1) / 4))) :=
          mul_le_mul_of_nonneg_left val_fld_1424 (by positivity)
      _ = K₂ * 2 * c * ((X : ℝ) * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) :=
          mul_le_mul_of_nonneg_left (convex_measure_le_lem_2600 hx1 (by linarith)) (by positivity)
  have hA2 : K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      K₂ * (X : ℝ) ^ (1 - 3 * η / 4) :=
    mul_le_mul_of_nonneg_left (val_fld_2760.trans (mvpoly_poly_ideal_exists_lem_42 _ _ (by linarith))) h_le_hyp_9976
  open scoped Classical in
  set s := {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
    ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} with hs
  have h_eq_hyp_1048 := (Nat.cast_le (α := ℝ)).mpr h4
  push_cast at h_eq_hyp_1048
  have hcard : (s.card : ℝ) ≤ artinGaloisDef_1328 * (X : ℝ) ^ (1 - 3 * η / 4) := by
    have e : artinGaloisDef_1328 * (X : ℝ) ^ (1 - 3 * η / 4) = Cb * (X : ℝ) ^ (1 - 3 * η / 4) +
        K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) + K₂ * (X : ℝ) ^ (1 - 3 * η / 4) := by rw [prop_fld_2202]; ring
    linarith
  have h_eq_hyp_1042 : ∑ m ∈ s, (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
      A * artinGaloisDef_1328 * (X : ℝ) ^ (1 - η / 2) := by
    calc _ ≤ s.card • (A * (X : ℝ) ^ (η / 4)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
          rw [hs, Finset.mem_filter, Finset.mem_Icc] at hm
          exact hA m hm.1.1 hm.1.2 hm.2.1
      _ = s.card * (A * (X : ℝ) ^ (η / 4)) := nsmul_eq_mul _ _
      _ ≤ artinGaloisDef_1328 * (X : ℝ) ^ (1 - 3 * η / 4) * (A * (X : ℝ) ^ (η / 4)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A * artinGaloisDef_1328 * (X : ℝ) ^ (1 - η / 2) := by
          rw [show (1 : ℝ) - η / 2 = (1 - 3 * η / 4) + η / 4 by ring, Real.rpow_add hx0]
          ring
  have e : ((f.natDegree : ℝ) + A * artinGaloisDef_1328 + K + 2 * K * c) * (X : ℝ) ^ (1 - η / 2) =
      f.natDegree * (X : ℝ) ^ (1 - η / 2) + A * artinGaloisDef_1328 * (X : ℝ) ^ (1 - η / 2) + K * (X : ℝ) ^ (1 - η / 2) +
        2 * K * c * (X : ℝ) ^ (1 - η / 2) := by ring
  linarith

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
