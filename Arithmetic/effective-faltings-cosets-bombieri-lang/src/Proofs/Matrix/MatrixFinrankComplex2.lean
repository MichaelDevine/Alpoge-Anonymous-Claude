import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly56
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq9

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315 Height Module

theorem aux_lem_23860 {g N : ℕ} (hN : 2 * aux_sym_5756 g ≤ N) (h₄ : 4 ∣ N) :
    numberFieldMatrixFinrankDef_13 g N (aux_sym_1997 g N) := by
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hN).ne'
  obtain ⟨S, _, X, r, t, hA, hr, decay, aux_sym_9646, s, n, hX⟩ :=
    complex_option_lt_lem hN (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro L _ _ i Ω a y x w h ⟨α, -, hy⟩ ⟨β, -, hx⟩ ⟨γ, -, hw⟩
  obtain ⟨χ, hχ, ne⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 hM h₄ h
  obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX (Ω, matrixComplexDef_131 Ω a) h
  obtain ⟨d, -, d₁, d₂⟩ := complex_norm_le_of_matrix_lem_4 (N := N) h a
  obtain ⟨K, _, _, f, j, η, hf, hη, aux_sym_6589⟩ :=
    number_field_ring_hom_eq_lem_5 i (n := 2 * N ^ 2) (by positivity) (aux_eq_lem_14490 (g := g) (M := N))
  have card : Fintype.card (auxDef_246 (Fin g) 2) + 7 * 4 ^ g = 8 * 4 ^ g := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have k := X.aux_lem_1237 hA (decay χ hχ) aux_sym_9646 (by
    exact_mod_cast hr) card K j (fun b => η b * f (y b)) (fun b => η b * f (x b))
    ((fun I => (∏ o, η (I o)) * f (w I)) ^ 4) s ξ hξ α (d * β) (n * (d ^ (g + 1) * γ) ^ 4)
    (e₁.trans (funext fun b => by
      have e : matrixComplexDef_110 Ω (auxDef_9866 b) = α * i (y b) := congrFun hy b
      simp only [aux_eq_lem_6215 h.1, e, Pi.smul_apply, Function.comp_apply, map_mul,
        hη, hf,
        smul_eq_mul]
      ring))
    (e₂.trans (funext fun b => by
      simp only [d₁, hx, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf, smul_eq_mul]
      ring))
    (e₃.trans (funext fun I => by
      simp only [d₂, hw, Pi.smul_apply, Pi.pow_apply, Function.comp_apply, map_pow, map_mul,
        map_prod, hη, hf,
        smul_eq_mul]
      ring))
    fun o => by
      rw [e₁, aux_eq_lem_6215 h.1]
      exact mul_ne_zero (ne_zero_of_complex_lem_14 _) (ne o)
  rw [logHeight_pow, finrank_eq_of_number_field_ring_hom_lem_2 f aux_sym_6589, finrank_eq_of_number_field_ring_hom_lem_2 f aux_sym_6589,
    finrank_eq_of_number_field_ring_hom_lem_2 f fun v I => by rw [map_prod, Finset.prod_eq_one fun o _ => aux_sym_6589 v _]] at k
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  unfold aux_sym_1997
  generalize auxDef_629 (auxDef_6241 (aux_decl_772 g N) 8 (4 * (g + 1)) (4 ^ g)) = c at *
  have h4 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h5 : 0 ≤ logHeight y / finrank ℚ L := div_nonneg (logHeight_nonneg y) h1.le
  have aux_sym_10106 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [← div_le_div_iff_of_pos_right h1, add_div, add_div, mul_div_cancel_right₀ _ h1.ne',
    mul_div_assoc]
  push_cast at k
  generalize logHeight y / finrank ℚ L = Y at *
  generalize logHeight x / finrank ℚ L = Z at *
  generalize logHeight w / finrank ℚ L = W at *
  generalize (4 : ℝ) ^ g = E at *
  have h7 : 7 * E * Y + 4 * (g + 1) * E * Z ≤ 4 * E * W + c :=
    le_of_mul_le_mul_right (by linarith) h2
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * E by linarith)
  nlinarith [mul_nonneg h5 (zero_le_one.trans h4), mul_le_mul_of_nonneg_right h4 aux_sym_10106]

end AuxNs4304
