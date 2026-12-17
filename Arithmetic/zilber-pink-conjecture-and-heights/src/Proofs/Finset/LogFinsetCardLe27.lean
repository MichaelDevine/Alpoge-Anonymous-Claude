module

public import Proofs.Measure.MeasurableMeasureIntegrable176

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators
noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs5013
open _root_.aux_sym_4249

theorem log_finset_le_lem_57 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have hl : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have hu : ρ - 1 ≤ ρ * Real.log ρ := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le, mul_inv_cancel₀ hρ.ne']
  induction K with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ a * ρ ^ n := mul_nonneg ha (pow_nonneg hρ.le n)
    simp only [Finset.sum_range_succ, show a * ρ ^ (n + 1) = a * ρ ^ n * ρ by ring]
    exact ⟨by linarith [ih.1, mul_le_mul_of_nonneg_left hl hp], by linarith [ih.2, mul_le_mul_of_nonneg_left hu hp]⟩

def aux_sym_177 (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def aux_decl_297 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / aux_sym_1256.aux_sym_197 η⌋₊
def aux_decl_415 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * aux_sym_177 η ^ k / (1 - η / 4)
def aux_sym_8493 (θ η L : ℝ) : Finset ℝ := (Finset.range (aux_decl_297 θ η)).image (aux_decl_415 θ η L)

variable {θ η L : ℝ}

theorem aux_le_lem_4454 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) : 1 < aux_sym_177 η ∧ aux_sym_177 η ≤ 1 + η ∧ η / 2 ≤ aux_sym_1256.aux_sym_197 η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have r₁ : 1 < aux_sym_177 η := by rw [aux_sym_177, lt_div_iff₀ hd]; linarith
  have r₃ : (aux_sym_177 η)⁻¹ ≤ 1 - η / 2 := by rw [aux_sym_177, inv_div, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨r₁, by rw [aux_sym_177, div_le_iff₀ hd]; nlinarith, (show η / 2 ≤ 1 - (aux_sym_177 η)⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < aux_sym_177 η))⟩

theorem aux_eq_lem_13878 (aux_sym_600 : η < 1 / 4) (k : ℕ) : aux_sym_1256.lo η (aux_decl_415 θ η L k) = θ * L * aux_sym_177 η ^ k := by
  unfold aux_sym_1256.lo aux_decl_415; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem aux_eq_lem_15706 (k : ℕ) : aux_sym_1256.aux_sym_231 η (aux_decl_415 θ η L k) = θ * L * aux_sym_177 η ^ (k + 1) := by
  rw [aux_sym_1256.aux_sym_231, aux_decl_415, pow_succ]
  generalize aux_sym_177 η ^ k = p; rw [aux_sym_177]; ring

theorem aux_lem_29983 (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) (hL : 0 < L) :
    StrictMono (aux_decl_415 θ η L) := by
  intro a b hab
  unfold aux_decl_415
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (aux_le_lem_4454 hη aux_sym_600).1 hab)
    (mul_pos (by linarith) hL)) (by linarith)

theorem aux_le_lem_4407 (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) :
    θ * aux_sym_177 η ^ aux_decl_297 θ η ≤ 1 ∧ 1 - η ≤ θ * aux_sym_177 η ^ aux_decl_297 θ η ∧ (aux_decl_297 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, hw₂⟩ := aux_le_lem_4454 hη aux_sym_600
  have hθ : 0 < θ := by linarith
  have hρ : 0 < aux_sym_177 η := by linarith
  have wpos : 0 < aux_sym_1256.aux_sym_197 η := by linarith
  have inv : Real.log θ⁻¹ = -Real.log θ := Real.log_inv θ
  have two : θ⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hθ]; linarith
  have fl : (aux_decl_297 θ η : ℝ) * aux_sym_1256.aux_sym_197 η ≤ Real.log θ⁻¹ := (le_div_iff₀ wpos).1 (Nat.floor_le (div_nonneg (by rw [inv]; linarith [Real.log_neg hθ h1]) wpos.le))
  have aux_sym_4002 : Real.log θ⁻¹ < ((aux_decl_297 θ η : ℝ) + 1) * aux_sym_1256.aux_sym_197 η := (div_lt_iff₀ wpos).1 (Nat.lt_floor_add_one _)
  have aux_sym_6360 : ∀ k : ℕ, Real.log (θ * aux_sym_177 η ^ k) = Real.log θ + k * aux_sym_1256.aux_sym_197 η := fun k => by rw [show aux_sym_1256.aux_sym_197 η = Real.log (aux_sym_177 η) from rfl, Real.log_mul hθ.ne' (pow_pos hρ k).ne', Real.log_pow]
  have hpos : 0 < θ * aux_sym_177 η ^ aux_decl_297 θ η := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.log_le_iff_le_exp hpos).1 (show Real.log (θ * aux_sym_177 η ^ aux_decl_297 θ η) ≤ 0 by rw [aux_sym_6360]; linarith)
    rwa [Real.exp_zero] at h
  · have h : 0 < Real.log (θ * aux_sym_177 η ^ (aux_decl_297 θ η + 1)) := by rw [aux_sym_6360]; push_cast; linarith
    have h' := (Real.lt_log_iff_exp_lt (by positivity)).1 h
    rw [Real.exp_zero, pow_succ, ← mul_assoc] at h'
    have e : 1 < θ * aux_sym_177 η ^ aux_decl_297 θ η * (1 + η) := by linarith [mul_le_mul_of_nonneg_left r₂ hpos.le]
    nlinarith [mul_pos (sub_pos.2 e) (show (0 : ℝ) < 1 - η by linarith), mul_nonneg hpos.le (sq_nonneg η)]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg (α := ℝ) (aux_decl_297 θ η)), Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη aux_sym_600 hL

theorem aux_le_lem_2175 : ∀ l ∈ aux_sym_8493 θ η L, L / 2 ≤ l ∧ aux_sym_1256.aux_sym_231 η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨r₁, -, -⟩ := aux_le_lem_4454 hη aux_sym_600
  have h_step_14401 : 0 < θ * L := mul_pos (by linarith) hL
  have mono : aux_sym_177 η ^ (k + 1) ≤ aux_sym_177 η ^ aux_decl_297 θ η := pow_le_pow_right₀ r₁.le (Finset.mem_range.1 hk)
  refine ⟨?_, ?_⟩
  · rw [aux_decl_415, le_div_iff₀ (by linarith)]
    nlinarith [le_mul_of_one_le_right h_step_14401.le (one_le_pow₀ r₁.le (n := k)), mul_le_mul_of_nonneg_right h0 hL.le, mul_pos hL hη]
  · rw [aux_eq_lem_15706]
    nlinarith [mul_le_mul_of_nonneg_left mono h_step_14401.le, mul_le_mul_of_nonneg_left (aux_le_lem_4407 h0 h1 hη aux_sym_600).1 hL.le]

omit h1 in
theorem aux_le_lem_2636 : ∀ l ∈ aux_sym_8493 θ η L, ∀ l' ∈ aux_sym_8493 θ η L, l < l' → aux_sym_1256.aux_sym_231 η l ≤ aux_sym_1256.lo η l' := by
  intro l hl l' hl' hlt
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  have step : aux_sym_177 η ^ (k + 1) ≤ aux_sym_177 η ^ k' :=
    pow_le_pow_right₀ (aux_le_lem_4454 hη aux_sym_600).1.le ((aux_lem_29983 h0 hη aux_sym_600 hL).lt_iff_lt.1 hlt)
  rw [aux_eq_lem_15706, aux_eq_lem_13878 aux_sym_600]
  exact mul_le_mul_of_nonneg_left step (mul_pos (by linarith) hL).le

omit hL in
theorem card_le_lem_288 : ((aux_sym_8493 θ η L).card : ℝ) ≤ 2 / η := by
  have hc : (aux_sym_8493 θ η L).card ≤ aux_decl_297 θ η := Finset.card_image_le.trans (Finset.card_range _).le
  exact le_trans (by exact_mod_cast hc) (aux_le_lem_4407 h0 h1 hη aux_sym_600).2.2

omit h1 in
theorem finset_sum_eq_lem_109 (f : ℝ → ℝ) :
    ∑ l ∈ aux_sym_8493 θ η L, f (aux_sym_1256.lo η l) = ∑ k ∈ Finset.range (aux_decl_297 θ η), f (θ * L * aux_sym_177 η ^ k) := by
  unfold aux_sym_8493
  rw [Finset.sum_image (Set.injOn_of_injective (aux_lem_29983 h0 hη aux_sym_600 hL).injective)]
  exact Finset.sum_congr rfl fun k _ => by rw [aux_eq_lem_13878 aux_sym_600]

theorem sum_le_lem_95 : |∑ l ∈ aux_sym_8493 θ η L, aux_sym_1256.lo η l * aux_sym_1256.aux_sym_197 η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, -⟩ := aux_le_lem_4454 hη aux_sym_600
  obtain ⟨u₁, aux_sym_2424, -⟩ := aux_le_lem_4407 h0 h1 hη aux_sym_600
  have h_step_14401 : 0 ≤ θ * L := (mul_pos (by linarith) hL).le
  rw [finset_sum_eq_lem_109 h0 hη aux_sym_600 hL (· * aux_sym_1256.aux_sym_197 η)]
  change |∑ k ∈ Finset.range (aux_decl_297 θ η), θ * L * aux_sym_177 η ^ k * Real.log (aux_sym_177 η) - (1 - θ) * L| ≤ 3 * η * L
  obtain ⟨g₁, g₂⟩ := log_finset_le_lem_57 h_step_14401 (by linarith : 0 < aux_sym_177 η) (aux_decl_297 θ η)
  set S := ∑ k ∈ Finset.range (aux_decl_297 θ η), θ * L * aux_sym_177 η ^ k * Real.log (aux_sym_177 η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg h_step_14401 (pow_nonneg (by linarith) k)) (Real.log_nonneg r₁.le)
  have a₄ : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right u₁ hL.le]) hη.le
  rw [abs_le]
  constructor <;> linarith [mul_pos hη hL, mul_le_mul_of_nonneg_right u₁ hL.le, mul_le_mul_of_nonneg_right aux_sym_2424 hL.le, mul_le_mul_of_nonneg_right r₂ S₀]

theorem sum_le_lem_276 :
    |∑ l ∈ aux_sym_8493 θ η L, aux_sym_1256.lo η l ^ 2 * aux_sym_1256.aux_sym_197 η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := aux_le_lem_4454 hη aux_sym_600
  obtain ⟨u₁, aux_sym_2424, -⟩ := aux_le_lem_4407 h0 h1 hη aux_sym_600
  rw [finset_sum_eq_lem_109 h0 hη aux_sym_600 hL (· ^ 2 * aux_sym_1256.aux_sym_197 η)]
  obtain ⟨g₁, g₂⟩ := log_finset_le_lem_57 (sq_nonneg (θ * L)) (pow_pos (by linarith : 0 < aux_sym_177 η) 2) (aux_decl_297 θ η)
  have two : ∑ k ∈ Finset.range (aux_decl_297 θ η), (θ * L) ^ 2 * (aux_sym_177 η ^ 2) ^ k * Real.log (aux_sym_177 η ^ 2) =
      2 * ∑ k ∈ Finset.range (aux_decl_297 θ η), (θ * L * aux_sym_177 η ^ k) ^ 2 * aux_sym_1256.aux_sym_197 η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, show aux_sym_1256.aux_sym_197 η = Real.log (aux_sym_177 η) from rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    push_cast; ring
  have e : (θ * L) ^ 2 * (aux_sym_177 η ^ 2) ^ aux_decl_297 θ η = (θ * aux_sym_177 η ^ aux_decl_297 θ η) ^ 2 * L ^ 2 := by rw [← pow_mul, mul_comm 2 (aux_decl_297 θ η), pow_mul]; ring
  rw [two, e] at g₁ g₂
  set T := ∑ k ∈ Finset.range (aux_decl_297 θ η), (θ * L * aux_sym_177 η ^ k) ^ 2 * aux_sym_1256.aux_sym_197 η
  set u := θ * aux_sym_177 η ^ aux_decl_297 θ η
  have T₀ : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have q₁ : u ^ 2 ≤ 1 := by nlinarith
  have q₂ : 1 - 2 * η ≤ u ^ 2 := by nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 - η) aux_sym_2424]
  have q₃ : aux_sym_177 η ^ 2 ≤ 1 + 3 * η := by nlinarith [mul_le_mul r₂ r₂ (by linarith : (0 : ℝ) ≤ aux_sym_177 η) (by linarith)]
  have T₁ : T ≤ L ^ 2 / 2 := by linarith [sq_nonneg (θ * L), mul_le_mul_of_nonneg_right q₁ (sq_nonneg L)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (θ * L), mul_pos hη (pow_pos hL 2), mul_le_mul_of_nonneg_left T₁ hη.le, mul_le_mul_of_nonneg_right q₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right q₂ (sq_nonneg L), mul_le_mul_of_nonneg_right q₃ (by linarith : (0 : ℝ) ≤ 2 * T)]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs5013
