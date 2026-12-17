module
public import Proofs.NumberField.NumberFieldDerivationMvpoly49

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open aux_sym_5167.V

private lemma aux_eq_zero_lem_891 {L F : Type} [Field L] [Field F] (z : AuxStruct13 L F) : z.val 0 = 0 := by
  rw [AuxStruct13.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private lemma aux_eq_lem_10059 {L F : Type} [Field L] [Field F] (z : AuxStruct13 L F) : z.val 1 = 1 := by
  rw [AuxStruct13.val, dite_eq_left z.A.one_mem]
  exact map_one z.φ

private lemma aux_eq_lem_4885 {L F : Type} [Field L] [Field F] (z : AuxStruct13 L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [AuxStruct13.val, AuxStruct13.val, AuxStruct13.val, dite_eq_left ha, dite_eq_left hb,
    dite_eq_left (z.A.mul_mem ha hb), ← map_mul]
  rfl

private lemma aux_lem_6743 {L F : Type} [Field L] [Field F] (z : AuxStruct13 L F) {a : L} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, aux_eq_zero_lem_891, inv_zero]
  · have hmul : z.val a * z.val a⁻¹ = 1 := by
      rw [← aux_eq_lem_4885 z ha hi, mul_inv_cancel₀ h0, aux_eq_lem_10059]
    exact eq_inv_of_mul_eq_one_right hmul

theorem aux_lem_32841 : derivationMatrixDetDef_8 := by
  intro k L F M _ _ _ _ _ _ D Ξ z a hT hmem hA
  obtain ⟨r, hr, hD⟩ := hT
  let _ : LinearOrder M := LinearOrder.lift' r hr
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, div_eq_mul_inv, div_eq_mul_inv,
      aux_eq_lem_4885 z ((hA i).2.2 i) (hA i).2.1,
      aux_lem_6743 z (hA i).1 (hA i).2.1]
  · intro s i hlt
    have aux_sym_6647 : D s (a i) = 0 := (hD i (a i) (hmem i)).2 s hlt
    rw [Matrix.of_apply, aux_sym_6647, aux_eq_zero_lem_891, zero_div]

end AuxNs3019.AuxNs6255
