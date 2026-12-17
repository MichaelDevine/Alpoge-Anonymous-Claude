module
public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureFilterNs8

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem log_le_of_finset_lem_2 {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} (hinj : Function.Injective (finsetDef_400 𝓔 N))
    {aux_sym_2776 : ℝ} (h1 : 1 ≤ aux_sym_2776) (hR : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (hX : AuxNs2909 X) :
    H X ≤ κ * (m + 1) * Real.log (3 * aux_sym_2776) := by
  classical
  rw [hX.H]
  set F : ℤ := ⌊aux_sym_2776⌋ with hF
  have hF0 : (0 : ℤ) ≤ F := Int.floor_nonneg.mpr (by linarith)
  have h_step_41516 : (F : ℝ) ≤ aux_sym_2776 := Int.floor_le aux_sym_2776
  have hmem : ∀ x α, finsetDef_400 𝓔 N x α ∈ Finset.Icc (-F) F := by
    intro x α
    have h := hR x α
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-finsetDef_400 𝓔 N x α : ℤ) : ℝ) ≤ aux_sym_2776 := by push_cast; linarith
      have := Int.le_floor.mpr h'
      linarith
    · exact Int.le_floor.mpr h.2
  let f : aux_sym_8954 𝓔 N → (AuxStruct196 κ m → ↥(Finset.Icc (-F) F)) := fun x α => ⟨finsetDef_400 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrArg Subtype.val (congrFun hxy α)
    simpa [f] using this
  have hc1 := Fintype.card_le_of_injective f hf
  have h_step_32804 : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
    ring
  have aux_sym_514 : Fintype.card (AuxStruct196 κ m → ↥(Finset.Icc (-F) F)) = (Finset.Icc (-F) F).card ^ (κ * (m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  have h_step_9558 : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by
    exact_mod_cast h_step_32804
  have h_step_31557 : (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ (3 * aux_sym_2776) ^ (κ * (m + 1)) := by
    have h1 : (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ (((Finset.Icc (-F) F).card : ℕ) : ℝ) ^ (κ * (m + 1)) := by
      exact_mod_cast hc1.trans (le_of_eq aux_sym_514)
    refine h1.trans ?_
    rw [h_step_9558]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hpos : (0 : ℝ) < 3 * aux_sym_2776 := by linarith
  have h_step_46413 : 0 ≤ Real.log (3 * aux_sym_2776) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos (Fintype.card (aux_sym_8954 𝓔 N)) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have := Real.log_le_log (by exact_mod_cast h0) h_step_31557
    rw [Real.log_pow] at this
    push_cast at this
    linarith

end aux_sym_10207.Filter.MeasureFilterNs8
