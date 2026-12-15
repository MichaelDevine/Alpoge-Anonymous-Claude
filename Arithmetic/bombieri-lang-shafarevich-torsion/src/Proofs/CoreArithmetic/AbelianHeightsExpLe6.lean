import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart13

noncomputable section

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs3868

private lemma exp_le_lem_6 {b : ℝ} (hb : 0 ≤ b) (n : ℤ) :
    Real.exp (-(b * (n : ℝ) ^ 2)) ≤ Real.exp (-b) ^ n.natAbs := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2 := (Int.cast_le (R := ℝ)).mpr (Int.natAbs_le_self_sq n)
    simpa using h2
  nlinarith [mul_le_mul_of_nonneg_left h hb]

private lemma has_sum_eq_lem_28 {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℤ => x ^ n.natAbs) ((1 + x) / (1 - x)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have hg' : HasSum (fun n : ℕ => x ^ (n + 1)) (x * (1 - x)⁻¹) := by
    simpa [pow_succ'] using hg.mul_left x
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => x ^ n.natAbs)
    (by simpa using hg) (by convert hg' using 2 with n; congr 1)
  convert h using 1
  have : 1 - x ≠ 0 := by linarith
  field_simp

private lemma has_sum_exp_exists_lem {b : ℝ} (hb : 0 < b) :
    ∃ S, HasSum (fun n : ℤ => Real.exp (-(b * (n : ℝ) ^ 2))) S ∧ S ≤ 1 + 2 / b := by
  set x := Real.exp (-b) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := by
    rw [hx, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h_eq_hyp_9550 := has_sum_eq_lem_28 hx0 hx1
  have hle : ∀ n : ℤ, Real.exp (-(b * (n : ℝ) ^ 2)) ≤ x ^ n.natAbs :=
    exp_le_lem_6 hb.le
  have hsum : Summable fun n : ℤ => Real.exp (-(b * (n : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hle h_eq_hyp_9550.summable
  refine ⟨_, hsum.hasSum, (hasSum_le hle hsum.hasSum h_eq_hyp_9550).trans ?_⟩
  have hxb : x * (1 + b) ≤ 1 := by
    calc x * (1 + b) ≤ x * Real.exp b := by
          gcongr
          linarith [Real.add_one_le_exp b]
      _ = 1 := by rw [hx, ← Real.exp_add]; simp
  rw [div_le_iff₀ (by linarith)]
  have coreArithmeticDef_2274 : (1 + 2 / b) * (1 - x) - (1 + x) = 2 / b * (1 - x * (1 + b)) := by
    field_simp
    ring
  have h_eq_hyp_322 : 0 ≤ 2 / b * (1 - x * (1 + b)) := mul_nonneg (by positivity) (by linarith)
  linarith

private lemma norm_prod_eq_of_has_sum_lem {f : ℤ → ℝ} (core_arithmetic_eq_zero_lem_46 : ∀ n, 0 ≤ f n) {s : ℝ} (hf : HasSum f s) (g : ℕ) :
    HasSum (fun m : Fin g → ℤ => ∏ i, f (m i)) (s ^ g) := by
  induction g with
  | zero =>
      rw [pow_zero]
      convert hasSum_single (f := fun m : Fin 0 → ℤ => ∏ i, f (m i)) (Fin.elim0 : Fin 0 → ℤ)
        (fun b' h => absurd (funext fun i => i.elim0) h) using 1
      simp
  | succ n ih =>
      have hg0 : (0 : (Fin n → ℤ) → ℝ) ≤ fun m => ∏ i, f (m i) := fun m =>
        Finset.prod_nonneg fun i _ => core_arithmetic_eq_zero_lem_46 (m i)
      have mvpoly_poly_tot_deg_le_lem_206 : HasSum (fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ i, f (p.2 i)) (s * s ^ n) :=
        HasSum.mul (g := fun m : Fin n → ℤ => ∏ i, f (m i)) hf ih
          (Summable.mul_of_nonneg (g := fun m : Fin n → ℤ => ∏ i, f (m i)) hf.summable
            ih.summable (Pi.le_def.mpr core_arithmetic_eq_zero_lem_46) hg0)
      rw [pow_succ', ← (Fin.consEquiv fun _ => ℤ).hasSum_iff]
      convert mvpoly_poly_tot_deg_le_lem_206 using 1
      ext p
      simp [Fin.prod_univ_succ, Fin.consEquiv]

private lemma exp_sum_prod_eq_lem {g : ℕ} (b : ℝ) (m : Fin g → ℤ) :
    Real.exp (-(b * ∑ i, (m i : ℝ) ^ 2)) = ∏ i, Real.exp (-(b * (m i : ℝ) ^ 2)) := by
  rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

private lemma exp_le_lem_458 {b t : ℝ} (hb : 0 < b) :
    t * Real.exp (-(2 * b * t)) ≤ b⁻¹ * Real.exp (-(b * t)) := by
  have h1 : b * t ≤ Real.exp (b * t) := by linarith [Real.add_one_le_exp (b * t)]
  have h2 : Real.exp (-(2 * b * t)) = Real.exp (-(b * t)) * Real.exp (-(b * t)) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (b * t) * Real.exp (-(b * t)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc t * Real.exp (-(2 * b * t))
        = b⁻¹ * (b * t) * (Real.exp (-(b * t)) * Real.exp (-(b * t))) := by
          rw [h2, ← mul_assoc b⁻¹ b t, inv_mul_cancel₀ hb.ne', one_mul]
    _ ≤ b⁻¹ * Real.exp (b * t) * (Real.exp (-(b * t)) * Real.exp (-(b * t))) := by gcongr
    _ = b⁻¹ * (Real.exp (b * t) * Real.exp (-(b * t))) * Real.exp (-(b * t)) := by ring
    _ = b⁻¹ * Real.exp (-(b * t)) := by rw [h3, mul_one]

theorem abs_eq_lem_1362 : IsCoreArithmeticLePred452 := by
  intro g c hc norm_le_lem_26
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [expSumDef_6]
  set b : ℝ := Real.pi * c ^ 2 / 4 with h_step_hyp_47810
  have hb : 0 < b := by positivity
  obtain ⟨S, hS, h_le_hyp_13786⟩ := has_sum_exp_exists_lem hb
  have mvpoly_poly_tot_deg_le_lem_206 := norm_prod_eq_of_has_sum_lem (fun n => (Real.exp_pos _).le) hS g
  have hab : Real.pi * c ^ 2 / 2 = 2 * b := by rw [h_step_hyp_47810]; ring
  have h_abs_hyp_36 : ∀ m : Fin g → ℤ,
      (∑ i, (m i : ℝ) ^ 2) * Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2)) ≤
        b⁻¹ * ∏ i, Real.exp (-(b * (m i : ℝ) ^ 2)) := by
    intro m
    rw [hab, ← exp_sum_prod_eq_lem]
    exact exp_le_lem_458 hb
  have sum_le_lem_332 : ∀ m : Fin g → ℤ,
      0 ≤ (∑ i, (m i : ℝ) ^ 2) * Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2)) :=
    fun m => mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Real.exp_pos _).le
  have hsum := Summable.of_nonneg_of_le sum_le_lem_332 h_abs_hyp_36 (mvpoly_poly_tot_deg_le_lem_206.summable.mul_left b⁻¹)
  have h1 : expSumDef_6 g c ≤ b⁻¹ * S ^ g :=
    hasSum_le h_abs_hyp_36 hsum.hasSum (mvpoly_poly_tot_deg_le_lem_206.mul_left b⁻¹)
  have hS0 : 0 ≤ S := hS.nonneg fun n => (Real.exp_pos _).le
  have h_lt_hyp_1946 : 0 < c ^ 2 := by positivity
  have hpi := mul_pos (sub_pos.mpr Real.pi_gt_three) h_lt_hyp_1946
  have h_le_hyp_10718 : c ^ 2 ≤ 1 / 4 := by nlinarith
  have h_step_hyp_53056 : c ^ 6 ≤ c ^ 2 / 16 := by
    have : c ^ 6 = c ^ 2 * (c ^ 2) ^ 2 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_lt_hyp_1946.le h_le_hyp_10718 2) h_lt_hyp_1946.le]
  have h_le_hyp_3952 : S ≤ 1 + 4 / c ^ 2 := by
    refine h_le_hyp_13786.trans ?_
    have : 2 / b ≤ 4 / c ^ 2 := by
      rw [h_step_hyp_47810, div_le_div_iff₀ (by positivity) h_lt_hyp_1946]
      nlinarith
    linarith
  have h_le_hyp_12640 : b⁻¹ ≤ g * (16 / c ^ 6) := by
    have h_norm_lt_hyp_22 : b⁻¹ ≤ 16 / c ^ 6 := by
      rw [h_step_hyp_47810, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 16) (pow_pos hc 6).le]
  calc expSumDef_6 g c ≤ b⁻¹ * S ^ g := h1
    _ ≤ g * (16 / c ^ 6) * (1 + 4 / c ^ 2) ^ g := by gcongr

end Arithmetic2.AbelianHeights

