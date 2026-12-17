module
public import Proofs.Matrix.MatrixDetRingHom24

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

private theorem exp_lt_lem_10 : Real.exp (2 * π) < 600 := by
  have h1 : 2 * π < 6 + 0.3 := by linarith [Real.pi_lt_d2]
  have h2 : Real.exp 0.3 < 1 / (1 - 0.3) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have h3 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 1 ^ 6 < 2.7182818286 ^ 6 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  calc Real.exp (2 * π) < Real.exp (6 + 0.3) := Real.exp_lt_exp.2 h1
    _ = Real.exp 6 * Real.exp 0.3 := Real.exp_add _ _
    _ < 2.7182818286 ^ 6 * (1 / (1 - 0.3)) := by
      rw [h3]; exact mul_lt_mul'' h4 h2 (by positivity) (by positivity)
    _ < 600 := by norm_num

private theorem zmod_eq_lem_158 (a d : ℕ) (b : ZMod p) :
    (!![(a : ℤ), (b.val : ℤ); 0, (d : ℤ)]).map ((↑) : ℤ → ZMod p) = zmodDef_243 (a : ℤ) b (d : ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zmodDef_243]

private theorem finset_eq_zero_of_det_zmod_lem (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t) {a d : ℕ}
    {b : ZMod p} (h : AuxNs1222 ψ !![(a : ℤ), (b.val : ℤ); 0, (d : ℤ)]) :
    a ∈ Finset.Icc 1 m₀ ∧ d ∈ Finset.Icc 1 m₀ ∧ ¬(a = d ∧ p ∣ a ∧ b = 0) ∧
      N₀ / 50000 ≤ (24 * auxDef_3239 c ψ a b d).toNat := by
  obtain ⟨-, hm₀, aux_sym_3246⟩ := H
  obtain ⟨-, -, -, -, -, -, hw, -⟩ := aux_sym_3246 ψ hψ
  obtain ⟨aux_sym_8036, aux_sym_6395, h_step_49023⟩ := h
  rw [zmod_eq_lem_158] at aux_sym_8036 h_step_49023
  rw [Matrix.det_fin_two_of] at aux_sym_6395 h_step_49023
  simp only [mul_zero, sub_zero] at aux_sym_6395 h_step_49023
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  have hdet' : 0 < a * d := by exact_mod_cast aux_sym_6395
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hdet')
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; simp at hdet')
  have hsq : (a * d) ^ 2 ≤ p ^ 3 := by
    rcases h_step_49023 with ⟨-, h⟩ | ⟨-, h⟩
    · have h' : (a * d) ^ 2 ≤ p := by exact_mod_cast h
      exact h'.trans (Nat.le_self_pow (by norm_num) p)
    · exact_mod_cast h
  have hle : a * d ≤ p ^ 2 := by
    refine not_lt.1 fun hlt => ?_
    have h1 : (p ^ 2) ^ 2 < (a * d) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
    have h2 : p ^ 3 ≤ (p ^ 2) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hpos (by norm_num)
    omega
  have hm : a * d ≤ m₀ := hle.trans hm₀
  refine ⟨Finset.mem_Icc.2 ⟨ha, (Nat.le_mul_of_pos_right a hd).trans hm⟩,
    Finset.mem_Icc.2 ⟨hd, (Nat.le_mul_of_pos_left d ha).trans hm⟩, ?_, ?_⟩
  · rintro ⟨rfl, hpa, rfl⟩
    apply aux_sym_8036
    have h0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).2 hpa
    ext i j; fin_cases i <;> fin_cases j <;> simp [zmodDef_243, h0]
  have h_step_37353 : ((a * d : ℕ) : ZMod p) = (zmodDef_243 (a : ℤ) b (d : ℤ)).det := by
    simp [zmodDef_243, Matrix.det_fin_two_of]
  have hw' := (hw (a * d) (zmodDef_243 (a : ℤ) b (d : ℤ)) hdet' hm h_step_37353).1
  have hp : (0 : ℝ) < p := by exact_mod_cast hpos
  have aux_sym_2720 : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp
  have hm0 : (0 : ℝ) ≤ ((a * d : ℕ) : ℝ) := Nat.cast_nonneg _
  have aux_sym_8976 : Real.exp (-(2 * π)) ≤ matrixZmodExpDef ψ (zmodDef_243 (a : ℤ) b (d : ℤ)) (a * d) := by
    simp only [matrixZmodExpDef]
    rcases h_step_49023 with ⟨aux_sym_6778, h⟩ | ⟨hk, h⟩
    · have hmp : ((a * d : ℕ) : ℝ) ^ 2 ≤ p := by exact_mod_cast h
      have hms : ((a * d : ℕ) : ℝ) ≤ √p := (Real.le_sqrt hm0 hp.le).2 hmp
      have hx : -(2 * π) ≤ -2 * π * ((a * d : ℕ) : ℝ) / √p := by
        rw [le_div_iff₀ aux_sym_2720]; nlinarith [Real.pi_pos]
      simp only [show matrixTraceZmodDef_2 (zmodDef_243 (a : ℤ) b (d : ℤ)) ψ = 0 from aux_sym_6778, ↓reduceIte]
      have h2 : (0 : ℝ) ≤ (if ∃ k : ZMod p, zmodDef_243 (a : ℤ) b (d : ℤ) = k • ψ then
          Real.exp (-2 * π * ((a * d : ℕ) : ℝ) / (p * √p)) else 0) := by
        split_ifs <;> positivity
      linarith [Real.exp_le_exp.2 hx]
    · have hmp : ((a * d : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by exact_mod_cast h
      have hq : (p * √(p : ℝ)) ^ 2 = (p : ℝ) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt hp.le]; ring
      have aux_sym_2439 : 0 < (p : ℝ) * √p := mul_pos hp aux_sym_2720
      have hms : ((a * d : ℕ) : ℝ) ≤ p * √p := by nlinarith
      have hx : -(2 * π) ≤ -2 * π * ((a * d : ℕ) : ℝ) / (p * √p) := by
        rw [le_div_iff₀ aux_sym_2439]; nlinarith [Real.pi_pos]
      simp only [hk, ↓reduceIte]
      have h2 : (0 : ℝ) ≤ (if matrixTraceZmodDef_2 (zmodDef_243 (a : ℤ) b (d : ℤ)) ψ = 0 then
          Real.exp (-2 * π * ((a * d : ℕ) : ℝ) / √p) else 0) := by
        split_ifs <;> positivity
      linarith [Real.exp_le_exp.2 hx]
  have he : 1 / 600 ≤ Real.exp (-(2 * π)) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) exp_lt_lem_10.le
  have hL : auxDef_3239 c ψ a b d = c ψ (-((a * d : ℕ) : ℤ)) (zmodDef_243 (a : ℤ) b (d : ℤ)) := by
    simp [auxDef_3239]
  have hN : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left aux_sym_8976 hN
  have h2 := mul_le_mul_of_nonneg_left he hN
  have key : ((N₀ / 50000 : ℕ) : ℝ) ≤ ((24 * auxDef_3239 c ψ a b d : ℤ) : ℝ) := by
    calc ((N₀ / 50000 : ℕ) : ℝ) ≤ (N₀ : ℝ) / 50000 := Nat.cast_div_le
      _ ≤ ((24 * auxDef_3239 c ψ a b d : ℤ) : ℝ) := by
        rw [hL]; push_cast at hw' ⊢; linarith
  have aux_sym_4918 : ((N₀ / 50000 : ℕ) : ℤ) ≤ 24 * auxDef_3239 c ψ a b d := by
    rw [← Int.cast_natCast] at key
    exact Int.cast_le.mp key
  omega

theorem AuxNs5506.prod_eq_of_det_zmod_lem (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t)
    (s : Finset (ℕ × ZMod p × ℕ))
    (hs : ∀ z ∈ s, AuxNs1222 ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) :
    ∃ G : MvPowerSeries (Fin 2) (aux_sym_540 p), zmodFinsetProdDef_2 c ψ m₀ = G * ∏ z ∈ s,
      (MvPowerSeries.X 1 ^ z.2.2 -
        MvPowerSeries.C (subringZmodPrimeDef p ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ (N₀ / 50000) := by
  let g : ℕ × ZMod p × ℕ → MvPowerSeries (Fin 2) (aux_sym_540 p) := fun z =>
    if z.1 = z.2.2 ∧ p ∣ z.1 ∧ z.2.1 = 0 then 1 else
      (MvPowerSeries.X 1 ^ z.2.2 -
          MvPowerSeries.C (subringZmodPrimeDef p ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^
        (24 * auxDef_3239 c ψ z.1 z.2.1 z.2.2).toNat
  have hT : zmodFinsetProdDef_2 c ψ m₀ = ∏ z ∈ Finset.Icc 1 m₀ ×ˢ (Finset.univ ×ˢ Finset.Icc 1 m₀), g z := by
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Finset.prod_product, Finset.prod_comm]
  have hdvd : (∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (subringZmodPrimeDef p ^ z.2.1.val) *
      MvPowerSeries.X 0 ^ z.1) ^ (N₀ / 50000)) ∣ zmodFinsetProdDef_2 c ψ m₀ := by
    rw [hT]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun z hz => ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ fun z hz => ?_)
    · obtain ⟨-, -, hnd, aux_sym_4200⟩ := finset_eq_zero_of_det_zmod_lem H hψ (hs z hz)
      simp only [g, hnd, ↓reduceIte]
      exact pow_dvd_pow _ aux_sym_4200
    · obtain ⟨ha, hd, -, -⟩ := finset_eq_zero_of_det_zmod_lem H hψ (hs z hz)
      exact Finset.mem_product.2 ⟨ha, Finset.mem_product.2 ⟨Finset.mem_univ _, hd⟩⟩
  obtain ⟨G, hG⟩ := hdvd
  exact ⟨G, by rw [hG, mul_comm]⟩

end AuxNs3019
