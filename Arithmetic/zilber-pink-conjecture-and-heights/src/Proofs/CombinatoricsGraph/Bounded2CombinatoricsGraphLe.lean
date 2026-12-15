import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

private theorem combinatorics_graph_le_lem_964 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have h_step_hyp_9322 : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have h_le_hyp_11280 : 0 < Q ^ 100 := by positivity
  have h_le_hyp_4984 : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ h_le_hyp_11280
  have h_le_hyp_8790 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have h_le_hyp_14782 : Q ≤ Q ^ 100 := le_self_pow h_step_hyp_9322 (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right h_step_hyp_9322 (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have h_step_hyp_18696 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem combinatorics_graph_le_lem_1370 {J u v x z : ℝ} (hu : 0 < u) (core_arithmetic_eq_lem_15176 : v ≤ u ^ 4) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have h_lt_hyp_562 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ h_lt_hyp_562).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ h_lt_hyp_562, mul_comm J]
    exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 matrix_eq_zero_lem_168
  exact ⟨hx, by linarith, h1⟩

private theorem combinatorics_graph_le_lem_2660 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (h_le_hyp_6780 : 8 * x * u ^ 4 ≤ z) (h_le_hyp_14420 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have h_step_hyp_21172 : 0 ≤ z := le_trans (by positivity) h_le_hyp_6780
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg h_step_hyp_21172 h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem combinatorics_graph_eq_lem_2612 : IsCoreArithmeticEqPred1376 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, h_le_hyp_4534, hV, hUt⟩ := hP.prop_fld_278
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨matrix_eq_zero_lem_168, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, h_le_hyp_1918, h_poly_hyp_18⟩ := combinatorics_graph_le_lem_964 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, h_step_hyp_19148⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have h_le_hyp_6386 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_le_hyp_2052 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_eq_hyp_2426 : (n : ℝ) ≤ U := by exact_mod_cast h_le_hyp_4534.trans h_le_hyp_1918
  have h_le_hyp_10134 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_poly_hyp_18
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have val_fld_5822 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ core_arithmetic_eq_lem_1284
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := h_le_hyp_6386.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530 := by
    unfold E.CoreArithmeticNs3914.coreArithmeticDef_50
    omega
  have val_fld_6672 : t ^ 4 ≤ J := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hK).trans hKW
  have h_step_hyp_4640 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have h_ne_hyp_304 : t ≤ t ^ 2 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have val_fld_6232 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (h_step_hyp_4640.trans h_ne_hyp_304) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := val_fld_6672
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (by positivity) val_fld_6232
  have h_mem_hyp_1362 : J ≤ V * J := le_mul_of_one_le_left h_lt_hyp_1466 (by linarith)
  have h_le_hyp_1154 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_le_hyp_3800 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_le_hyp_11682 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [coreArithmeticDef_1568, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact combinatorics_graph_le_lem_1370 hu0 hV4 h_lt_hyp_1466 le_rfl (by linarith)
    · exact combinatorics_graph_le_lem_1370 hu0 hV4 h_lt_hyp_1466 (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ val_fld_5822 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_2660 (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact combinatorics_graph_le_lem_1370 hu0 hV4 h_lt_hyp_1466 h1 h2
  · have hcard : (coreArithmeticDef_1568 p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold coreArithmeticDef_1568
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ val_fld_5822 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul h_poly_hyp_18 hp₂
      omega
    have h_card_le_hyp_198 : ((coreArithmeticDef_1568 p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have mvpoly_poly_tot_deg_le_lem_206 : 100 * (n : ℝ) * (coreArithmeticDef_1568 p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) h_card_le_hyp_198 (Nat.cast_nonneg _) (by positivity)
    have core_arithmetic_eq_lem_23628 : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have h_le_hyp_4054 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have polynomial_rings_le_lem_24 : t ≤ t ^ 3 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
