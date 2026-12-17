module

public import Proofs.Measure.MeasurableMeasureIntegrable32

@[expose] public section

open scoped BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs5013

theorem log_finset_le_lem_57 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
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

def aux_sym_177 (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def aux_decl_297 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / aux_sym_1256.aux_sym_197 η⌋₊
def aux_decl_415 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * aux_sym_177 η ^ k / (1 - η / 4)
def aux_sym_8493 (θ η L : ℝ) : Finset ℝ := (Finset.range (aux_decl_297 θ η)).image (aux_decl_415 θ η L)

variable {θ η L : ℝ}

theorem aux_le_lem_4454 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) : 1 < aux_sym_177 η ∧ aux_sym_177 η ≤ 1 + η ∧ η / 2 ≤ aux_sym_1256.aux_sym_197 η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith

theorem aux_eq_lem_13878 (aux_sym_600 : η < 1 / 4) (k : ℕ) : aux_sym_1256.lo η (aux_decl_415 θ η L k) = θ * L * aux_sym_177 η ^ k :=
  div_mul_cancel₀ _ (by linarith)

theorem aux_eq_lem_15706 (k : ℕ) : aux_sym_1256.aux_sym_231 η (aux_decl_415 θ η L k) = θ * L * aux_sym_177 η ^ (k + 1) := by
  rw [aux_sym_1256.aux_sym_231, aux_decl_415, pow_succ, ← mul_assoc, aux_sym_177]
  ring

theorem aux_lem_29983 (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) (hL : 0 < L) :
    StrictMono (aux_decl_415 θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (aux_le_lem_4454 hη aux_sym_600).1 h)
    (mul_pos (by linarith) hL)) (by linarith)

theorem aux_le_lem_4407 (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) :
    θ * aux_sym_177 η ^ aux_decl_297 θ η ≤ 1 ∧ 1 - η ≤ θ * aux_sym_177 η ^ aux_decl_297 θ η ∧ (aux_decl_297 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, w⟩ := aux_le_lem_4454 hη aux_sym_600
  have hθ : 0 < θ := by linarith
  have hw : 0 < aux_sym_1256.aux_sym_197 η := by linarith
  have h_step_18423 : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have h_step_11960 : Real.log θ⁻¹ ≤ 1 := by
    have : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below : (aux_decl_297 θ η : ℝ) ≤ Real.log θ⁻¹ / aux_sym_1256.aux_sym_197 η := Nat.floor_le (div_nonneg h_step_18423 hw.le)
  have above : Real.log θ⁻¹ / aux_sym_1256.aux_sym_197 η < (aux_decl_297 θ η + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power : ∀ k : ℕ, Real.log (aux_sym_177 η ^ k) = k * aux_sym_1256.aux_sym_197 η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last : θ * aux_sym_177 η ^ aux_decl_297 θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos : 0 < θ * aux_sym_177 η ^ aux_decl_297 θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (aux_decl_297 θ η))]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη aux_sym_600 hL

theorem aux_le_lem_2175 : ∀ l ∈ aux_sym_8493 θ η L, L / 2 ≤ l ∧ aux_sym_1256.aux_sym_231 η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (aux_le_lem_4454 hη aux_sym_600).1.le
  have pos : 0 < θ * L := mul_pos (by linarith) hL
  constructor
  · rw [aux_decl_415, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [aux_eq_lem_15706]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k + 1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (aux_le_lem_4407 h0 h1 hη aux_sym_600).1 hL.le]

omit h1 in
theorem aux_le_lem_2636 : ∀ l ∈ aux_sym_8493 θ η L, ∀ l' ∈ aux_sym_8493 θ η L, l < l' → aux_sym_1256.aux_sym_231 η l ≤ aux_sym_1256.lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [aux_eq_lem_15706, aux_eq_lem_13878 aux_sym_600]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (aux_le_lem_4454 hη aux_sym_600).1.le
    ((aux_lem_29983 h0 hη aux_sym_600 hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le

omit hL in
theorem card_le_lem_288 : ((aux_sym_8493 θ η L).card : ℝ) ≤ 2 / η := by
  refine le_trans ?_ (aux_le_lem_4407 h0 h1 hη aux_sym_600).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

omit h1 in
theorem finset_sum_eq_lem_109 (f : ℝ → ℝ) :
    ∑ l ∈ aux_sym_8493 θ η L, f (aux_sym_1256.lo η l) = ∑ k ∈ Finset.range (aux_decl_297 θ η), f (θ * L * aux_sym_177 η ^ k) := by
  rw [aux_sym_8493, Finset.sum_image (aux_lem_29983 h0 hη aux_sym_600 hL).injective.injOn]
  simp only [aux_eq_lem_13878 aux_sym_600]

theorem sum_le_lem_95 : |∑ l ∈ aux_sym_8493 θ η L, aux_sym_1256.lo η l * aux_sym_1256.aux_sym_197 η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, w⟩ := aux_le_lem_4454 hη aux_sym_600
  obtain ⟨c₁, c₂, -⟩ := aux_le_lem_4407 h0 h1 hη aux_sym_600
  obtain ⟨s₁, s₂⟩ := log_finset_le_lem_57 (mul_pos (by linarith : 0 < θ) hL).le (one_pos.trans r₁) (aux_decl_297 θ η)
  rw [finset_sum_eq_lem_109 h0 hη aux_sym_600 hL (· * aux_sym_1256.aux_sym_197 η)]
  change |∑ k ∈ _, _ * Real.log (aux_sym_177 η) - _| ≤ _
  set S := ∑ k ∈ Finset.range (aux_decl_297 θ η), θ * L * aux_sym_177 η ^ k * Real.log (aux_sym_177 η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have h_step_25487 : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith

theorem sum_le_lem_276 :
    |∑ l ∈ aux_sym_8493 θ η L, aux_sym_1256.lo η l ^ 2 * aux_sym_1256.aux_sym_197 η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := aux_le_lem_4454 hη aux_sym_600
  obtain ⟨c₁, c₂, -⟩ := aux_le_lem_4407 h0 h1 hη aux_sym_600
  obtain ⟨s₁, s₂⟩ := log_finset_le_lem_57 (sq_nonneg (θ * L)) (pow_pos (one_pos.trans r₁) 2) (aux_decl_297 θ η)
  rw [finset_sum_eq_lem_109 h0 hη aux_sym_600 hL (· ^ 2 * aux_sym_1256.aux_sym_197 η)]
  set S := ∑ k ∈ Finset.range (aux_decl_297 θ η), (θ * L * aux_sym_177 η ^ k) ^ 2 * aux_sym_1256.aux_sym_197 η
  have aux_sym_10228 : ∑ k ∈ Finset.range (aux_decl_297 θ η), (θ * L) ^ 2 * (aux_sym_177 η ^ 2) ^ k * Real.log (aux_sym_177 η ^ 2) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2 * (_ * Real.log (aux_sym_177 η))
    push_cast
    ring
  have last : (θ * L) ^ 2 * (aux_sym_177 η ^ 2) ^ aux_decl_297 θ η = (θ * aux_sym_177 η ^ aux_decl_297 θ η) ^ 2 * L ^ 2 := by
    rw [pow_right_comm]
    ring
  rw [aux_sym_10228, last] at s₁ s₂
  set u := θ * aux_sym_177 η ^ aux_decl_297 θ η
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁ : u ^ 2 * L ^ 2 ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂ : (1 - 2 * η) * L ^ 2 ≤ u ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃ : aux_sym_177 η ^ 2 * (2 * S) ≤ (1 + 3 * η) * (2 * S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h_step_25487 : η * (2 * S) ≤ η * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ * L)]) hη.le
  have h_step_41891 : 0 ≤ η * L ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end aux_sym_4249.AuxNs1028.AuxNs5013
