module
public import Proofs.Measure.MeasurableMeasureLinIndep2
public import Proofs.Measure.MeasurePolyZmodEq5
public import Proofs.Measure.MeasurableMeasureIntegrable176

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5099

variable {p : ℕ} [Fact p.Prime]

theorem nnreal_eq_of_zmod_finset_lem_2 (N : Finset (OnePoint (ZMod p))) (n : ℕ) (ω : ℝ≥0) :
    aux_sym_10664 N ((p : ℝ≥0) ^ n * ω) = (p : ℝ≥0) ^ n * aux_sym_10664 N ω := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    have h := (aux_lt_lem_818 N (fun _ => (p : ℝ≥0) ^ n * ω)).1
    rw [pow_succ', mul_assoc]
    rw [show aux_sym_10664 N ((p : ℝ≥0) * ((p : ℝ≥0) ^ n * ω)) = (p : ℝ≥0) * aux_sym_10664 N ((p : ℝ≥0) ^ n * ω) from h, ih,
      mul_assoc]

theorem nnreal_eq_of_zmod_finset_lem (N : Finset (OnePoint (ZMod p))) (i : ℤ) (ω : ℝ≥0) :
    aux_sym_10664 N ((p : ℝ≥0) ^ i * ω) = (p : ℝ≥0) ^ i * aux_sym_10664 N ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using nnreal_eq_of_zmod_finset_lem_2 N n ω
  · have h := nnreal_eq_of_zmod_finset_lem_2 N n ((p : ℝ≥0) ^ (-(n : ℤ)) * ω)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul] at h
    rw [h, ← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]

theorem le_of_nnreal_lem_61 (hp : 7 ≤ p) {ω : ℝ≥0} {i : ℤ} (h₁ : 2 * (p : ℝ) ^ i < 3 * ω)
    (h₂ : 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i) :
    (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) ≤ 3 * ω - 2 * (p : ℝ) ^ i ∧ (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) ≤ 4 * (p : ℝ) ^ i - 3 * ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : (0 : ℝ) < (p : ℝ) ^ i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) i
  set ω' : ℝ≥0 := ((p : ℝ≥0) ^ i)⁻¹ * ω with h_step_22505
  have hω : ω = (p : ℝ≥0) ^ i * ω' := by
    rw [h_step_22505, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero i hp0), one_mul]
  have h_step_11316 : (ω' : ℝ) = (ω : ℝ) / (p : ℝ) ^ i := by
    rw [h_step_22505, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_zpow, NNReal.coe_natCast, inv_mul_eq_div]
  have hd : (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) = (p : ℝ) ^ i * aux_sym_10664 (aux_sym_1150 p) ω' := by
    conv_lhs => rw [hω]
    rw [nnreal_eq_of_zmod_finset_lem, NNReal.coe_mul, NNReal.coe_zpow, NNReal.coe_natCast]
  have e1 : (p : ℝ) ^ i * (ω' : ℝ) = ω := by rw [h_step_11316]; field_simp
  have h_step_48525 : 2 < 3 * (ω' : ℝ) := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have h2' : 3 * (ω' : ℝ) < 4 := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have hw := (AuxNs5099.aux_sym_6851 hp h_step_48525 h2' OnePoint.infty).1
  constructor
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_left (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_right (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith

theorem le_of_nnreal_lem_45 (hp : 7 ≤ p) {η l μ : ℝ} (h_step_25833 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hlo : 1 ≤ lo η l) (hhi : aux_sym_231 η l ≤ p) (hμ1 : 1 ≤ μ) (hμp : μ < p) (hμ : μ ∉ aux_sym_3054 η l) {ω : ℝ≥0}
    (h_step_26627 : μ * ω ≤ l) : μ * ((3 * ω + aux_sym_10664 (aux_sym_1150 p) ω) / 2) ≤ l * (2 - η / 2) := by
  have h_step_50089 : lo η l = l * (1 - η / 4) := rfl
  have h_step_9441 : aux_sym_231 η l = l * (1 + η / 2) := rfl
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hw : ∃ i : ℤ, 2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i
  · obtain ⟨i, h₁, h₂⟩ := hw
    obtain ⟨d1, d2⟩ := le_of_nnreal_lem_61 hp h₁ h₂
    have m1 := mul_le_mul_of_nonneg_left d1 hμ0
    have aux_sym_1112 := mul_le_mul_of_nonneg_left d2 hμ0
    have A : μ * ((3 * ω + aux_sym_10664 (aux_sym_1150 p) ω) / 2) ≤ 3 * l - μ * (p : ℝ) ^ i := by nlinarith
    have B : μ * ((3 * ω + aux_sym_10664 (aux_sym_1150 p) ω) / 2) ≤ 2 * (μ * (p : ℝ) ^ i) := by nlinarith
    by_contra hcon
    push_neg at hcon
    have hlt : μ * (p : ℝ) ^ i < aux_sym_231 η l := by rw [h_step_9441]; linarith
    have hgt : lo η l < μ * (p : ℝ) ^ i := by rw [h_step_50089]; linarith
    rcases lt_trichotomy i 0 with aux_sym_8999 | rfl | aux_sym_8999
    · have h3 : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1 (by omega)
      have h4 : (p : ℝ) * (p : ℝ) ^ (-1 : ℤ) = 1 := by
        rw [zpow_neg_one, mul_inv_cancel₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      have aux_sym_10106 : μ * (p : ℝ) ^ (-1 : ℤ) < 1 := by
        have hq : (0 : ℝ) < (p : ℝ) ^ (-1 : ℤ) := zpow_pos (by linarith) _
        nlinarith
      linarith
    · simp only [zpow_zero, mul_one] at hlt hgt
      exact hμ ⟨hgt, hlt⟩
    · have h3 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hp1 (by omega)
      rw [zpow_one] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      nlinarith
  · push_neg at hw
    have h5 := le_of_card_lem_6 (aux_sym_1150 p) ω (card_eq_lem_58 hp) (fun i h => not_lt.2 (hw i h.1) h.2)
    have h_step_5302 : 5 * (aux_sym_10664 (aux_sym_1150 p) ω : ℝ) ≤ 3 * ω := by exact_mod_cast h5
    have m := mul_le_mul_of_nonneg_left h_step_5302 hμ0
    have m' := mul_le_mul_of_nonneg_left hη hl.le
    nlinarith

theorem eq_of_nnreal_lem_277 (hp : 7 ≤ p) {η l μ : ℝ} (h_step_25833 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hμ : μ ∈ aux_sym_3054 η l) {ω : ℝ≥0} (hω : μ * ω = l) :
    μ * ((3 * ω + aux_sym_10664 (aux_sym_1150 p) ω) / 2) = min (3 * l - μ) (2 * μ) ∧ ∀ s, aux_decl_26 (aux_sym_1150 p) ω s = s := by
  obtain ⟨h1, h2⟩ := hμ
  have h_step_50089 : lo η l = l * (1 - η / 4) := rfl
  have h_step_9441 : aux_sym_231 η l = l * (1 + η / 2) := rfl
  rw [h_step_50089] at h1
  rw [h_step_9441] at h2
  have hμ0 : 0 < μ := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left hη hl.le
  have aux_sym_3055 : 2 < 3 * (ω : ℝ) := by nlinarith
  have aux_sym_2416 : 3 * (ω : ℝ) < 4 := by nlinarith
  have hw := (AuxNs5099.aux_sym_6851 hp aux_sym_3055 aux_sym_2416 OnePoint.infty).1
  refine ⟨?_, fun s => (AuxNs5099.aux_sym_6851 hp aux_sym_3055 aux_sym_2416 s).2⟩
  rw [hw]
  rcases le_total (3 * (ω : ℝ) - 2) (4 - 3 * ω) with h | h
  · rw [min_eq_left h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_left (by nlinarith)]
    linear_combination 3 * hω
  · rw [min_eq_right h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_right (by nlinarith)]
    ring

end aux_sym_9833
