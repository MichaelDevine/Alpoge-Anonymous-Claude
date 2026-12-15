module

public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators
noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
open _root_.PlacedTensorLiouville

theorem log_sum_le_lem_196 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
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

def artin_galois_eq_lem_56 (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def count_2 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / MatrixLinearNs370.absDef_16 η⌋₊
def polynomial_rings_prop_lem_22 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * artin_galois_eq_lem_56 η ^ k / (1 - η / 4)
def core_arithmetic_prop_of_inj_lem_46 (θ η L : ℝ) : Finset ℝ := (Finset.range (count_2 θ η)).image (polynomial_rings_prop_lem_22 θ η L)

variable {θ η L : ℝ}

theorem combinatorics_graph_le_lem_1278 (hη : 0 < η) (val_fld_128 : η < 1 / 4) : 1 < artin_galois_eq_lem_56 η ∧ artin_galois_eq_lem_56 η ≤ 1 + η ∧ η / 2 ≤ MatrixLinearNs370.absDef_16 η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have r₁ : 1 < artin_galois_eq_lem_56 η := by rw [artin_galois_eq_lem_56, lt_div_iff₀ hd]; linarith
  have r₃ : (artin_galois_eq_lem_56 η)⁻¹ ≤ 1 - η / 2 := by rw [artin_galois_eq_lem_56, inv_div, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨r₁, by rw [artin_galois_eq_lem_56, div_le_iff₀ hd]; nlinarith, (show η / 2 ≤ 1 - (artin_galois_eq_lem_56 η)⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < artin_galois_eq_lem_56 η))⟩

theorem combinatorics_graph_eq_lem_5278 (val_fld_128 : η < 1 / 4) (k : ℕ) : MatrixLinearNs370.lo η (polynomial_rings_prop_lem_22 θ η L k) = θ * L * artin_galois_eq_lem_56 η ^ k := by
  unfold MatrixLinearNs370.lo polynomial_rings_prop_lem_22; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem combinatorics_graph_le_lem_2980 (k : ℕ) : MatrixLinearNs370.polynomial_rings_prop_lem_12 η (polynomial_rings_prop_lem_22 θ η L k) = θ * L * artin_galois_eq_lem_56 η ^ (k + 1) := by
  rw [MatrixLinearNs370.polynomial_rings_prop_lem_12, polynomial_rings_prop_lem_22, pow_succ]
  generalize artin_galois_eq_lem_56 η ^ k = p; rw [artin_galois_eq_lem_56]; ring

theorem combinatorics_graph_prop_lem_1484 (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (val_fld_128 : η < 1 / 4) (hL : 0 < L) :
    StrictMono (polynomial_rings_prop_lem_22 θ η L) := by
  intro a b hab
  unfold polynomial_rings_prop_lem_22
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (combinatorics_graph_le_lem_1278 hη val_fld_128).1 hab)
    (mul_pos (by linarith) hL)) (by linarith)

theorem combinatorics_graph_le_lem_1266 (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (val_fld_128 : η < 1 / 4) :
    θ * artin_galois_eq_lem_56 η ^ count_2 θ η ≤ 1 ∧ 1 - η ≤ θ * artin_galois_eq_lem_56 η ^ count_2 θ η ∧ (count_2 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, hw₂⟩ := combinatorics_graph_le_lem_1278 hη val_fld_128
  have hθ : 0 < θ := by linarith
  have hρ : 0 < artin_galois_eq_lem_56 η := by linarith
  have wpos : 0 < MatrixLinearNs370.absDef_16 η := by linarith
  have inv : Real.log θ⁻¹ = -Real.log θ := Real.log_inv θ
  have two : θ⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hθ]; linarith
  have fl : (count_2 θ η : ℝ) * MatrixLinearNs370.absDef_16 η ≤ Real.log θ⁻¹ := (le_div_iff₀ wpos).1 (Nat.floor_le (div_nonneg (by rw [inv]; linarith [Real.log_neg hθ h1]) wpos.le))
  have matrixLinearDef_580 : Real.log θ⁻¹ < ((count_2 θ η : ℝ) + 1) * MatrixLinearNs370.absDef_16 η := (div_lt_iff₀ wpos).1 (Nat.lt_floor_add_one _)
  have matrixLinearDef_900 : ∀ k : ℕ, Real.log (θ * artin_galois_eq_lem_56 η ^ k) = Real.log θ + k * MatrixLinearNs370.absDef_16 η := fun k => by rw [show MatrixLinearNs370.absDef_16 η = Real.log (artin_galois_eq_lem_56 η) from rfl, Real.log_mul hθ.ne' (pow_pos hρ k).ne', Real.log_pow]
  have hpos : 0 < θ * artin_galois_eq_lem_56 η ^ count_2 θ η := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.log_le_iff_le_exp hpos).1 (show Real.log (θ * artin_galois_eq_lem_56 η ^ count_2 θ η) ≤ 0 by rw [matrixLinearDef_900]; linarith)
    rwa [Real.exp_zero] at h
  · have h : 0 < Real.log (θ * artin_galois_eq_lem_56 η ^ (count_2 θ η + 1)) := by rw [matrixLinearDef_900]; push_cast; linarith
    have h' := (Real.lt_log_iff_exp_lt (by positivity)).1 h
    rw [Real.exp_zero, pow_succ, ← mul_assoc] at h'
    have e : 1 < θ * artin_galois_eq_lem_56 η ^ count_2 θ η * (1 + η) := by linarith [mul_le_mul_of_nonneg_left r₂ hpos.le]
    nlinarith [mul_pos (sub_pos.2 e) (show (0 : ℝ) < 1 - η by linarith), mul_nonneg hpos.le (sq_nonneg η)]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg (α := ℝ) (count_2 θ η)), Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (val_fld_128 : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη val_fld_128 hL

theorem combinatorics_graph_le_lem_624 : ∀ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, L / 2 ≤ l ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨r₁, -, -⟩ := combinatorics_graph_le_lem_1278 hη val_fld_128
  have h_mem_hyp_1158 : 0 < θ * L := mul_pos (by linarith) hL
  have mono : artin_galois_eq_lem_56 η ^ (k + 1) ≤ artin_galois_eq_lem_56 η ^ count_2 θ η := pow_le_pow_right₀ r₁.le (Finset.mem_range.1 hk)
  refine ⟨?_, ?_⟩
  · rw [polynomial_rings_prop_lem_22, le_div_iff₀ (by linarith)]
    nlinarith [le_mul_of_one_le_right h_mem_hyp_1158.le (one_le_pow₀ r₁.le (n := k)), mul_le_mul_of_nonneg_right h0 hL.le, mul_pos hL hη]
  · rw [combinatorics_graph_le_lem_2980]
    nlinarith [mul_le_mul_of_nonneg_left mono h_mem_hyp_1158.le, mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_1266 h0 h1 hη val_fld_128).1 hL.le]

omit h1 in
theorem combinatorics_graph_le_lem_764 : ∀ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, ∀ l' ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, l < l' → MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ MatrixLinearNs370.lo η l' := by
  intro l hl l' hl' hlt
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  have step : artin_galois_eq_lem_56 η ^ (k + 1) ≤ artin_galois_eq_lem_56 η ^ k' :=
    pow_le_pow_right₀ (combinatorics_graph_le_lem_1278 hη val_fld_128).1.le ((combinatorics_graph_prop_lem_1484 h0 hη val_fld_128 hL).lt_iff_lt.1 hlt)
  rw [combinatorics_graph_le_lem_2980, combinatorics_graph_eq_lem_5278 val_fld_128]
  exact mul_le_mul_of_nonneg_left step (mul_pos (by linarith) hL).le

omit hL in
theorem card_sum_le_lem_120 : ((core_arithmetic_prop_of_inj_lem_46 θ η L).card : ℝ) ≤ 2 / η := by
  have hc : (core_arithmetic_prop_of_inj_lem_46 θ η L).card ≤ count_2 θ η := Finset.card_image_le.trans (Finset.card_range _).le
  exact le_trans (by exact_mod_cast hc) (combinatorics_graph_le_lem_1266 h0 h1 hη val_fld_128).2.2

omit h1 in
theorem sum_mem_lem_1344 (f : ℝ → ℝ) :
    ∑ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, f (MatrixLinearNs370.lo η l) = ∑ k ∈ Finset.range (count_2 θ η), f (θ * L * artin_galois_eq_lem_56 η ^ k) := by
  unfold core_arithmetic_prop_of_inj_lem_46
  rw [Finset.sum_image (Set.injOn_of_injective (combinatorics_graph_prop_lem_1484 h0 hη val_fld_128 hL).injective)]
  exact Finset.sum_congr rfl fun k _ => by rw [combinatorics_graph_eq_lem_5278 val_fld_128]

theorem abs_sum_le_lem_46 : |∑ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, MatrixLinearNs370.lo η l * MatrixLinearNs370.absDef_16 η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, -⟩ := combinatorics_graph_le_lem_1278 hη val_fld_128
  obtain ⟨u₁, tensorLiouvilleDef_56, -⟩ := combinatorics_graph_le_lem_1266 h0 h1 hη val_fld_128
  have h_mem_hyp_1158 : 0 ≤ θ * L := (mul_pos (by linarith) hL).le
  rw [sum_mem_lem_1344 h0 hη val_fld_128 hL (· * MatrixLinearNs370.absDef_16 η)]
  change |∑ k ∈ Finset.range (count_2 θ η), θ * L * artin_galois_eq_lem_56 η ^ k * Real.log (artin_galois_eq_lem_56 η) - (1 - θ) * L| ≤ 3 * η * L
  obtain ⟨g₁, g₂⟩ := log_sum_le_lem_196 h_mem_hyp_1158 (by linarith : 0 < artin_galois_eq_lem_56 η) (count_2 θ η)
  set S := ∑ k ∈ Finset.range (count_2 θ η), θ * L * artin_galois_eq_lem_56 η ^ k * Real.log (artin_galois_eq_lem_56 η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg h_mem_hyp_1158 (pow_nonneg (by linarith) k)) (Real.log_nonneg r₁.le)
  have a₄ : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right u₁ hL.le]) hη.le
  rw [abs_le]
  constructor <;> linarith [mul_pos hη hL, mul_le_mul_of_nonneg_right u₁ hL.le, mul_le_mul_of_nonneg_right tensorLiouvilleDef_56 hL.le, mul_le_mul_of_nonneg_right r₂ S₀]

theorem abs_sum_le_lem_138 :
    |∑ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, MatrixLinearNs370.lo η l ^ 2 * MatrixLinearNs370.absDef_16 η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := combinatorics_graph_le_lem_1278 hη val_fld_128
  obtain ⟨u₁, tensorLiouvilleDef_56, -⟩ := combinatorics_graph_le_lem_1266 h0 h1 hη val_fld_128
  rw [sum_mem_lem_1344 h0 hη val_fld_128 hL (· ^ 2 * MatrixLinearNs370.absDef_16 η)]
  obtain ⟨g₁, g₂⟩ := log_sum_le_lem_196 (sq_nonneg (θ * L)) (pow_pos (by linarith : 0 < artin_galois_eq_lem_56 η) 2) (count_2 θ η)
  have two : ∑ k ∈ Finset.range (count_2 θ η), (θ * L) ^ 2 * (artin_galois_eq_lem_56 η ^ 2) ^ k * Real.log (artin_galois_eq_lem_56 η ^ 2) =
      2 * ∑ k ∈ Finset.range (count_2 θ η), (θ * L * artin_galois_eq_lem_56 η ^ k) ^ 2 * MatrixLinearNs370.absDef_16 η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, show MatrixLinearNs370.absDef_16 η = Real.log (artin_galois_eq_lem_56 η) from rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    push_cast; ring
  have e : (θ * L) ^ 2 * (artin_galois_eq_lem_56 η ^ 2) ^ count_2 θ η = (θ * artin_galois_eq_lem_56 η ^ count_2 θ η) ^ 2 * L ^ 2 := by rw [← pow_mul, mul_comm 2 (count_2 θ η), pow_mul]; ring
  rw [two, e] at g₁ g₂
  set T := ∑ k ∈ Finset.range (count_2 θ η), (θ * L * artin_galois_eq_lem_56 η ^ k) ^ 2 * MatrixLinearNs370.absDef_16 η
  set u := θ * artin_galois_eq_lem_56 η ^ count_2 θ η
  have T₀ : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have q₁ : u ^ 2 ≤ 1 := by nlinarith
  have q₂ : 1 - 2 * η ≤ u ^ 2 := by nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 - η) tensorLiouvilleDef_56]
  have q₃ : artin_galois_eq_lem_56 η ^ 2 ≤ 1 + 3 * η := by nlinarith [mul_le_mul r₂ r₂ (by linarith : (0 : ℝ) ≤ artin_galois_eq_lem_56 η) (by linarith)]
  have T₁ : T ≤ L ^ 2 / 2 := by linarith [sq_nonneg (θ * L), mul_le_mul_of_nonneg_right q₁ (sq_nonneg L)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (θ * L), mul_pos hη (pow_pos hL 2), mul_le_mul_of_nonneg_left T₁ hη.le, mul_le_mul_of_nonneg_right q₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right q₂ (sq_nonneg L), mul_le_mul_of_nonneg_right q₃ (by linarith : (0 : ℝ) ≤ 2 * T)]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
