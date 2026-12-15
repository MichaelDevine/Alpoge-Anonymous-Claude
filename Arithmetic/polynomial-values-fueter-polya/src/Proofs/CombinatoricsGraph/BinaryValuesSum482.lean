module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues

namespace CoreArithmeticNs3232

def sumDef_482 (x y : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)

theorem abs_le_lem_1420 (x y : ℝ) (n : ℕ) : x ^ n - y ^ n = (x - y) * sumDef_482 x y n := by
  rw [sumDef_482, mul_comm, geom_sum₂_mul]

theorem abs_le_lem_326 {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (n : ℕ) :
    M * |sumDef_482 x y n| ≤ n * M ^ n := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  cases n with
  | zero => simp [sumDef_482]
  | succ k =>
    have hsum : |sumDef_482 x y (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * M ^ k := by
      rw [sumDef_482]
      calc |∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k + 1 - 1 - i)|
          ≤ ∑ i ∈ Finset.range (k + 1), |x ^ i * y ^ (k + 1 - 1 - i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (k + 1), M ^ k := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [abs_mul, abs_pow, abs_pow]
            calc |x| ^ i * |y| ^ (k + 1 - 1 - i) ≤ M ^ i * M ^ (k + 1 - 1 - i) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx i)
                    (pow_le_pow_left₀ (abs_nonneg y) hy _) (by positivity) (pow_nonneg hM i)
              _ = M ^ k := by rw [← pow_add]; congr 1; omega
        _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc M * |sumDef_482 x y (k + 1)| ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k) :=
          mul_le_mul_of_nonneg_left hsum hM
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) := by ring

theorem abs_sum_le_lem_214 {ι : Type*} (S : Finset ι) (c : ι → ℝ) (d : ι → ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ i ∈ S, c i ≠ 0) (hd : Set.InjOn d S) :
    ∃ K T : ℝ, ∀ Y t₀ t₁ : ℝ, T ≤ Y → |t₀| ≤ Y → |t₁| ≤ Y → ρ * Y ≤ |t₁| →
      Y * |∑ i ∈ S, c i * sumDef_482 t₀ t₁ (d i)| ≤ K * |∑ i ∈ S, c i * t₁ ^ d i| := by
  classical
  rcases S.eq_empty_or_nonempty with hS | coeff_ne_zero_of_val_lem
  · exact ⟨0, 0, fun Y t₀ t₁ _ _ _ _ => by simp [hS]⟩
  obtain ⟨i₀, hi₀, hD⟩ := Finset.exists_mem_eq_sup S coeff_ne_zero_of_val_lem d
  have hlt : ∀ i ∈ S.erase i₀, d i + 1 ≤ d i₀ := by
    intro i hi
    obtain ⟨hne', hiS⟩ := Finset.mem_erase.mp hi
    have hle : d i ≤ d i₀ := (Finset.le_sup hiS).trans hD.le
    have h_eventually_hyp_50 : d i ≠ d i₀ := fun h =>
      hne' (hd (Finset.mem_coe.mpr hiS) (Finset.mem_coe.mpr hi₀) h)
    omega
  have h_le_hyp_5588 : ∀ i ∈ S, d i ≤ d i₀ := fun i hi => (Finset.le_sup hi).trans hD.le
  have ha : 0 < |c i₀| := abs_pos.mpr (hc i₀ hi₀)
  have h_step_hyp_48476 : 0 < ρ ^ d i₀ := pow_pos hρ _
  have h_le_hyp_7756 : 0 ≤ ∑ i ∈ S, |c i| * (d i : ℝ) := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨2 * (∑ i ∈ S, |c i| * (d i : ℝ)) / (|c i₀| * ρ ^ d i₀),
    max 1 (max 1 (2 * (∑ i ∈ S.erase i₀, |c i|) / |c i₀|) / ρ), ?_⟩
  intro Y t₀ t₁ hT h₀ h₁ h_le_hyp_9756
  have h_le_hyp_11368 : 1 ≤ Y := (le_max_left _ _).trans hT
  have h_step_hyp_18404 : max 1 (2 * (∑ i ∈ S.erase i₀, |c i|) / |c i₀|) ≤ ρ * Y := by
    have h := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hρ] at h
    linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ |t₁| := (le_max_left _ _).trans (h_step_hyp_18404.trans h_le_hyp_9756)
  have polynomial_rings_eq_lem_2624 : 2 * (∑ i ∈ S.erase i₀, |c i|) / |c i₀| ≤ |t₁| :=
    (le_max_right _ _).trans (h_step_hyp_18404.trans h_le_hyp_9756)
  have mvpoly_poly_ideal_exists_lem_42 : Y * |∑ i ∈ S, c i * sumDef_482 t₀ t₁ (d i)|
      ≤ (∑ i ∈ S, |c i| * (d i : ℝ)) * Y ^ d i₀ := by
    calc Y * |∑ i ∈ S, c i * sumDef_482 t₀ t₁ (d i)|
        ≤ Y * ∑ i ∈ S, |c i * sumDef_482 t₀ t₁ (d i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ = ∑ i ∈ S, |c i| * (Y * |sumDef_482 t₀ t₁ (d i)|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul]
          ring
      _ ≤ ∑ i ∈ S, |c i| * (d i : ℝ) * Y ^ d i₀ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 := abs_le_lem_326 h₀ h₁ (d i)
          have h2 : Y ^ d i ≤ Y ^ d i₀ := pow_le_pow_right₀ h_le_hyp_11368 (h_le_hyp_5588 i hi)
          have h3 : (d i : ℝ) * Y ^ d i ≤ (d i : ℝ) * Y ^ d i₀ :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          calc |c i| * (Y * |sumDef_482 t₀ t₁ (d i)|) ≤ |c i| * ((d i : ℝ) * Y ^ d i) :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ ≤ |c i| * ((d i : ℝ) * Y ^ d i₀) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
            _ = |c i| * (d i : ℝ) * Y ^ d i₀ := by ring
      _ = (∑ i ∈ S, |c i| * (d i : ℝ)) * Y ^ d i₀ := by rw [Finset.sum_mul]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : |c i₀| * (ρ * Y) ^ d i₀ / 2 ≤ |∑ i ∈ S, c i * t₁ ^ d i| := by
    have hsplit : c i₀ * t₁ ^ d i₀ + ∑ i ∈ S.erase i₀, c i * t₁ ^ d i
        = ∑ i ∈ S, c i * t₁ ^ d i := Finset.add_sum_erase S (fun i => c i * t₁ ^ d i) hi₀
    have hRb : |t₁| * |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
        ≤ (∑ i ∈ S.erase i₀, |c i|) * |t₁| ^ d i₀ := by
      calc |t₁| * |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
          ≤ |t₁| * ∑ i ∈ S.erase i₀, |c i * t₁ ^ d i| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ = ∑ i ∈ S.erase i₀, |c i| * |t₁| ^ (d i + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_pow, pow_succ]
            ring
        _ ≤ ∑ i ∈ S.erase i₀, |c i| * |t₁| ^ d i₀ :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (hlt i hi)) (abs_nonneg _)
        _ = (∑ i ∈ S.erase i₀, |c i|) * |t₁| ^ d i₀ := by rw [Finset.sum_mul]
    have h_step_hyp_2532 : 2 * (∑ i ∈ S.erase i₀, |c i|) ≤ |c i₀| * |t₁| := by
      rw [div_le_iff₀ ha] at polynomial_rings_eq_lem_2624
      linarith
    have hpos : 0 < |t₁| := by linarith
    have h_nat_deg_hyp : 0 ≤ |t₁| ^ d i₀ := by positivity
    have h_eq_hyp_1326 : |c i₀| * |t₁| ^ d i₀ / 2 ≤ |∑ i ∈ S, c i * t₁ ^ d i| := by
      rw [← hsplit]
      have h_eq_hyp_6180 : |c i₀ * t₁ ^ d i₀| - |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
          ≤ |c i₀ * t₁ ^ d i₀ + ∑ i ∈ S.erase i₀, c i * t₁ ^ d i| := by
        have h := abs_sub_abs_le_abs_sub (c i₀ * t₁ ^ d i₀) (-∑ i ∈ S.erase i₀, c i * t₁ ^ d i)
        rwa [abs_neg, sub_neg_eq_add] at h
      have hc0 : |c i₀ * t₁ ^ d i₀| = |c i₀| * |t₁| ^ d i₀ := by rw [abs_mul, abs_pow]
      have h4 : |t₁| * |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
          ≤ |t₁| * (|c i₀| * |t₁| ^ d i₀ / 2) := by
        calc |t₁| * |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
            ≤ (∑ i ∈ S.erase i₀, |c i|) * |t₁| ^ d i₀ := hRb
          _ ≤ (|c i₀| * |t₁| / 2) * |t₁| ^ d i₀ := mul_le_mul_of_nonneg_right (by linarith) h_nat_deg_hyp
          _ = |t₁| * (|c i₀| * |t₁| ^ d i₀ / 2) := by ring
      have h5 := le_of_mul_le_mul_left h4 hpos
      linarith
    have core_arithmetic_eq_lem_23628 : (ρ * Y) ^ d i₀ ≤ |t₁| ^ d i₀ :=
      pow_le_pow_left₀ (mul_pos hρ (by linarith)).le h_le_hyp_9756 _
    have h7 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 ha.le
    linarith
  have h_ideal_norm_ideal_lt_hyp_12 : 0 ≤ 2 * (∑ i ∈ S, |c i| * (d i : ℝ)) / (|c i₀| * ρ ^ d i₀) :=
    div_nonneg (by linarith) (mul_pos ha h_step_hyp_48476).le
  have h_step_hyp_11710 : |c i₀| * ρ ^ d i₀ ≠ 0 := (mul_pos ha h_step_hyp_48476).ne'
  calc Y * |∑ i ∈ S, c i * sumDef_482 t₀ t₁ (d i)|
      ≤ (∑ i ∈ S, |c i| * (d i : ℝ)) * Y ^ d i₀ := mvpoly_poly_ideal_exists_lem_42
    _ = 2 * (∑ i ∈ S, |c i| * (d i : ℝ)) / (|c i₀| * ρ ^ d i₀)
          * (|c i₀| * (ρ * Y) ^ d i₀ / 2) := by
        rw [mul_pow, div_mul_eq_mul_div, eq_div_iff h_step_hyp_11710]
        ring
    _ ≤ 2 * (∑ i ∈ S, |c i| * (d i : ℝ)) / (|c i₀| * ρ ^ d i₀) * |∑ i ∈ S, c i * t₁ ^ d i| :=
        mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 h_ideal_norm_ideal_lt_hyp_12

end CoreArithmeticNs3232

end Arithmetic2.Deduction.BinaryValues
