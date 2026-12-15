module

public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12

@[expose] public section

open scoped BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

theorem log_sum_le_lem_196 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have low : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have high : ρ - 1 ≤ ρ * Real.log ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at this
  induction K with
  | zero => simp
  | succ K ih =>
    have pos : 0 ≤ a * ρ ^ K := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith [ih.1, mul_le_mul_of_nonneg_left low pos]
    · linarith [ih.2, mul_le_mul_of_nonneg_left high pos]

def artin_galois_eq_lem_56 (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def count_2 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / MatrixLinearNs370.absDef_16 η⌋₊
def polynomial_rings_prop_lem_22 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * artin_galois_eq_lem_56 η ^ k / (1 - η / 4)
def core_arithmetic_prop_of_inj_lem_46 (θ η L : ℝ) : Finset ℝ := (Finset.range (count_2 θ η)).image (polynomial_rings_prop_lem_22 θ η L)

variable {θ η L : ℝ}

theorem combinatorics_graph_le_lem_1278 (hη : 0 < η) (val_fld_128 : η < 1 / 4) : 1 < artin_galois_eq_lem_56 η ∧ artin_galois_eq_lem_56 η ≤ 1 + η ∧ η / 2 ≤ MatrixLinearNs370.absDef_16 η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith

theorem combinatorics_graph_eq_lem_5278 (val_fld_128 : η < 1 / 4) (k : ℕ) : MatrixLinearNs370.lo η (polynomial_rings_prop_lem_22 θ η L k) = θ * L * artin_galois_eq_lem_56 η ^ k :=
  div_mul_cancel₀ _ (by linarith)

theorem combinatorics_graph_le_lem_2980 (k : ℕ) : MatrixLinearNs370.polynomial_rings_prop_lem_12 η (polynomial_rings_prop_lem_22 θ η L k) = θ * L * artin_galois_eq_lem_56 η ^ (k + 1) := by
  rw [MatrixLinearNs370.polynomial_rings_prop_lem_12, polynomial_rings_prop_lem_22, pow_succ, ← mul_assoc, artin_galois_eq_lem_56]
  ring

theorem combinatorics_graph_prop_lem_1484 (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (val_fld_128 : η < 1 / 4) (hL : 0 < L) :
    StrictMono (polynomial_rings_prop_lem_22 θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (combinatorics_graph_le_lem_1278 hη val_fld_128).1 h)
    (mul_pos (by linarith) hL)) (by linarith)

theorem combinatorics_graph_le_lem_1266 (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (val_fld_128 : η < 1 / 4) :
    θ * artin_galois_eq_lem_56 η ^ count_2 θ η ≤ 1 ∧ 1 - η ≤ θ * artin_galois_eq_lem_56 η ^ count_2 θ η ∧ (count_2 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, w⟩ := combinatorics_graph_le_lem_1278 hη val_fld_128
  have hθ : 0 < θ := by linarith
  have hw : 0 < MatrixLinearNs370.absDef_16 η := by linarith
  have h_log_le_hyp_368 : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have h_log_hyp_110 : Real.log θ⁻¹ ≤ 1 := by
    have : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below : (count_2 θ η : ℝ) ≤ Real.log θ⁻¹ / MatrixLinearNs370.absDef_16 η := Nat.floor_le (div_nonneg h_log_le_hyp_368 hw.le)
  have above : Real.log θ⁻¹ / MatrixLinearNs370.absDef_16 η < (count_2 θ η + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power : ∀ k : ℕ, Real.log (artin_galois_eq_lem_56 η ^ k) = k * MatrixLinearNs370.absDef_16 η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last : θ * artin_galois_eq_lem_56 η ^ count_2 θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos : 0 < θ * artin_galois_eq_lem_56 η ^ count_2 θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (count_2 θ η))]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (val_fld_128 : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη val_fld_128 hL

theorem combinatorics_graph_le_lem_624 : ∀ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, L / 2 ≤ l ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (combinatorics_graph_le_lem_1278 hη val_fld_128).1.le
  have pos : 0 < θ * L := mul_pos (by linarith) hL
  constructor
  · rw [polynomial_rings_prop_lem_22, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [combinatorics_graph_le_lem_2980]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k + 1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_1266 h0 h1 hη val_fld_128).1 hL.le]

omit h1 in
theorem combinatorics_graph_le_lem_764 : ∀ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, ∀ l' ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, l < l' → MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ MatrixLinearNs370.lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [combinatorics_graph_le_lem_2980, combinatorics_graph_eq_lem_5278 val_fld_128]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (combinatorics_graph_le_lem_1278 hη val_fld_128).1.le
    ((combinatorics_graph_prop_lem_1484 h0 hη val_fld_128 hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le

omit hL in
theorem card_sum_le_lem_120 : ((core_arithmetic_prop_of_inj_lem_46 θ η L).card : ℝ) ≤ 2 / η := by
  refine le_trans ?_ (combinatorics_graph_le_lem_1266 h0 h1 hη val_fld_128).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

omit h1 in
theorem sum_mem_lem_1344 (f : ℝ → ℝ) :
    ∑ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, f (MatrixLinearNs370.lo η l) = ∑ k ∈ Finset.range (count_2 θ η), f (θ * L * artin_galois_eq_lem_56 η ^ k) := by
  rw [core_arithmetic_prop_of_inj_lem_46, Finset.sum_image (combinatorics_graph_prop_lem_1484 h0 hη val_fld_128 hL).injective.injOn]
  simp only [combinatorics_graph_eq_lem_5278 val_fld_128]

theorem abs_sum_le_lem_46 : |∑ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, MatrixLinearNs370.lo η l * MatrixLinearNs370.absDef_16 η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, w⟩ := combinatorics_graph_le_lem_1278 hη val_fld_128
  obtain ⟨c₁, c₂, -⟩ := combinatorics_graph_le_lem_1266 h0 h1 hη val_fld_128
  obtain ⟨s₁, s₂⟩ := log_sum_le_lem_196 (mul_pos (by linarith : 0 < θ) hL).le (one_pos.trans r₁) (count_2 θ η)
  rw [sum_mem_lem_1344 h0 hη val_fld_128 hL (· * MatrixLinearNs370.absDef_16 η)]
  change |∑ k ∈ _, _ * Real.log (artin_galois_eq_lem_56 η) - _| ≤ _
  set S := ∑ k ∈ Finset.range (count_2 θ η), θ * L * artin_galois_eq_lem_56 η ^ k * Real.log (artin_galois_eq_lem_56 η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have h_step_hyp_28846 : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_sum_le_lem_138 :
    |∑ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, MatrixLinearNs370.lo η l ^ 2 * MatrixLinearNs370.absDef_16 η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := combinatorics_graph_le_lem_1278 hη val_fld_128
  obtain ⟨c₁, c₂, -⟩ := combinatorics_graph_le_lem_1266 h0 h1 hη val_fld_128
  obtain ⟨s₁, s₂⟩ := log_sum_le_lem_196 (sq_nonneg (θ * L)) (pow_pos (one_pos.trans r₁) 2) (count_2 θ η)
  rw [sum_mem_lem_1344 h0 hη val_fld_128 hL (· ^ 2 * MatrixLinearNs370.absDef_16 η)]
  set S := ∑ k ∈ Finset.range (count_2 θ η), (θ * L * artin_galois_eq_lem_56 η ^ k) ^ 2 * MatrixLinearNs370.absDef_16 η
  have val_exists_of_sum_lem_8 : ∑ k ∈ Finset.range (count_2 θ η), (θ * L) ^ 2 * (artin_galois_eq_lem_56 η ^ 2) ^ k * Real.log (artin_galois_eq_lem_56 η ^ 2) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2 * (_ * Real.log (artin_galois_eq_lem_56 η))
    push_cast
    ring
  have last : (θ * L) ^ 2 * (artin_galois_eq_lem_56 η ^ 2) ^ count_2 θ η = (θ * artin_galois_eq_lem_56 η ^ count_2 θ η) ^ 2 * L ^ 2 := by
    rw [pow_right_comm]
    ring
  rw [val_exists_of_sum_lem_8, last] at s₁ s₂
  set u := θ * artin_galois_eq_lem_56 η ^ count_2 θ η
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁ : u ^ 2 * L ^ 2 ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂ : (1 - 2 * η) * L ^ 2 ≤ u ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃ : artin_galois_eq_lem_56 η ^ 2 * (2 * S) ≤ (1 + 3 * η) * (2 * S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h_step_hyp_28846 : η * (2 * S) ≤ η * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ * L)]) hη.le
  have h_eq_hyp_7308 : 0 ≤ η * L ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
