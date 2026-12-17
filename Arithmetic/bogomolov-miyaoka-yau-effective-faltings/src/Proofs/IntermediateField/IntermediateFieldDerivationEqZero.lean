module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22
public import Proofs.Valuation.ValuationDerivationPolyEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5351
open aux_sym_4157

private theorem eq_zero_of_derivation_lem_80 {K : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {a : K} (ha : D a = 0) : D a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h := aux_sym_5167.V.AuxNs5957.eq_of_derivation_lem_232 D ha0
  rw [ha, zero_div, neg_zero, div_eq_zero_iff] at h
  exact h.resolve_right (inv_ne_zero ha0)

private def aux_sym_391 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) :
    IntermediateField ℚ K where
  carrier := {a | D a = 0}
  mul_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq] at ha hc ⊢
    rw [Derivation.leibniz, ha, hc, smul_zero, smul_zero, add_zero]
  add_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq] at ha hc ⊢
    rw [map_add, ha, hc, add_zero]
  algebraMap_mem' q := Derivation.map_algebraMap D q
  inv_mem' _ ha := eq_zero_of_derivation_lem_80 D ha

theorem eq_zero_of_derivation_lem_63 (P : Pair) (b : Fin (P.M + 1)) (D : Derivation ℚ P.K P.K)
    (hD : ∀ i, D (P.x i / P.x b) = 0) : D = 0 := by
  have hb : D (P.x b) = 0 := by
    have h := eq_zero_of_derivation_lem_80 D (hD 0)
    rwa [P.x_zero, one_div, inv_inv] at h
  have hx : ∀ i, D (P.x i) = 0 := fun i => by
    have h : P.x i = P.x i / P.x b * P.x b := (div_mul_cancel₀ _ (P.x_ne b)).symm
    rw [h, Derivation.leibniz, hD i, hb, smul_zero, smul_zero, add_zero]
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ aux_sym_391 D :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  rw [P.intermediate_field_fld_3] at hle
  ext a
  exact hle IntermediateField.mem_top

end aux_sym_5167.AuxNs890.AuxNs5351
