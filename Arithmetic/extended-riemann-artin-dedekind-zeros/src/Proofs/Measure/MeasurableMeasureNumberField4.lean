module

public import Proofs.Measure.MeasureGaloisNumberField172

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

theorem of_nnreal_lem_302 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa only [Pi.smul_apply] using (hm m).const_smul t
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · funext μ
    simp [hz m hm']

theorem of_nnreal_lem_35 {n r : ℕ} {b c : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (hc : AuxNs5949 n c) (i : Fin (r + 1)) :
    AuxNs5949 n (nnrealDef_146 r b c i) := by
  obtain ⟨aux_sym_4348, ⟨B, hB⟩, aux_sym_7917, hbz⟩ := hb
  obtain ⟨aux_sym_7610, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + C, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ
    exact (measurable_const.mul (aux_sym_4348 m)).add (aux_sym_7610 m)
  · simp only [nnrealDef_146]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hC m μ)
  · simp only [nnrealDef_146]
    exact add_le_add (mul_le_mul_of_nonneg_left (aux_sym_7917 m μ) (by positivity)) (hcd m μ)
  · funext μ
    simp [nnrealDef_146, hbz m hm, hcz m hm]

theorem nnreal_le_lem_51 {r : ℕ} {a μ : ℝ} (ha : 0 < a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 * a) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_10207.AuxNs829.aux_sym_7793 r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  have aux_sym_9449 : 0 ≤ 2 * μ / (3 * a) := by positivity
  have aux_sym_799 : 2 * μ / (3 * a) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have aux_sym_8999 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hir : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  simp only [aux_sym_10207.AuxNs829.aux_sym_7793]
  nlinarith [mul_nonneg aux_sym_9449 (sub_nonneg.2 hir), mul_nonneg (sub_nonneg.2 aux_sym_799) aux_sym_8999]

theorem of_nnreal_lem_413 {n r : ℕ} {a : ℝ} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b)
    (hc : AuxNs5949 n c) (hbs : ∀ j μ, b j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * a) (i : Fin (r + 1)) :
    AuxNs5949 n (nnrealDef_140 r a b c i) := by
  obtain ⟨aux_sym_4348, ⟨B, hB⟩, aux_sym_7917, hbz⟩ := hb
  obtain ⟨aux_sym_7610, ⟨C, hC⟩, hcd, hcz⟩ := hc
  have aux_sym_8282 : ∀ j μ, ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_10207.AuxNs829.aux_sym_7793 r i).toNNReal * b j μ ≤
      (r : ℝ≥0) * B := by
    intro j μ
    by_cases h0 : b j μ = 0
    · simp [h0]
    obtain ⟨hμ0, hμ1⟩ := hbs j μ h0
    exact mul_le_mul' (nnreal_le_lem_51 ha hμ0 hμ1 i) (hB j μ)
  refine ⟨fun m => ?_, ⟨C + (r : ℝ≥0) * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_10207.AuxNs829.aux_sym_7793 r i).toNNReal * b m μ
    exact (aux_sym_7610 m).add ((Measurable.real_toNNReal (by fun_prop)).mul (aux_sym_4348 m))
  · simp only [nnrealDef_140]
    exact add_le_add (hC m μ) (aux_sym_8282 m μ)
  · simp only [nnrealDef_140]
    exact add_le_add (hcd m μ) (mul_le_mul_of_nonneg_left (aux_sym_7917 m μ) (by positivity))
  · funext μ
    simp [nnrealDef_140, hbz m hm, hcz m hm]

end aux_sym_10207.AuxNs214.AuxNs6437
