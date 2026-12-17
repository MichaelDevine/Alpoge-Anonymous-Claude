module
public import Proofs.IntermediateField.IntermediateFieldValuationRingHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4065
open AuxNs6310
open scoped NNReal

variable {Ω : Type} [Field Ω]

private theorem local_ring_eq_of_valuation_nnreal_lem (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    aux_decl_974 w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem aux_iff_lem_1495 (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    aux_decl_974 w x = 0 ↔ w x < 1 := by
  rw [local_ring_eq_of_valuation_nnreal_lem w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem aux_eq_zero_lem_597 (w : Valuation Ω ℝ≥0) : aux_decl_974 w 0 = 0 :=
  (aux_iff_lem_1495 w (by simp)).2 (by simp)

private theorem aux_eq_lem_9408 (w : Valuation Ω ℝ≥0) : aux_decl_974 w 1 = 1 := by
  rw [local_ring_eq_of_valuation_nnreal_lem w (by simp)]
  exact map_one _

private theorem aux_eq_lem_10977 (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    aux_decl_974 w (x + y) = aux_decl_974 w x + aux_decl_974 w y := by
  rw [local_ring_eq_of_valuation_nnreal_lem w ((w.map_add x y).trans (max_le hx hy)), local_ring_eq_of_valuation_nnreal_lem w hx, local_ring_eq_of_valuation_nnreal_lem w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem aux_eq_lem_9174 (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    aux_decl_974 w (x * y) = aux_decl_974 w x * aux_decl_974 w y := by
  rw [local_ring_eq_of_valuation_nnreal_lem w ((map_mul w x y).trans_le (mul_le_one' hx hy)), local_ring_eq_of_valuation_nnreal_lem w hx, local_ring_eq_of_valuation_nnreal_lem w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem eq_of_valuation_nnreal_lem_8 (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    aux_decl_974 w (-x) = -aux_decl_974 w x := by
  rw [local_ring_eq_of_valuation_nnreal_lem w ((Valuation.map_neg w x).trans_le hx), local_ring_eq_of_valuation_nnreal_lem w hx,
    ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def valuationLocalRingRingHomDef {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) : Subring Φ where
  carrier := {y | w (l y) ≤ 1 ∧ aux_decl_974 w (l y) ∈ K}
  mul_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_mul, map_mul]; exact mul_le_one' hy hz, ?_⟩
    rw [map_mul, aux_eq_lem_9174 w hy hz]
    exact K.mul_mem hy' hz'
  one_mem' := ⟨by simp, by rw [map_one, aux_eq_lem_9408]; exact K.one_mem⟩
  add_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_add]; exact (w.map_add _ _).trans (max_le hy hz), ?_⟩
    rw [map_add, aux_eq_lem_10977 w hy hz]
    exact K.add_mem hy' hz'
  zero_mem' := ⟨by simp, by rw [map_zero, aux_eq_zero_lem_597]; exact K.zero_mem⟩
  neg_mem' := by
    rintro y ⟨hy, hy'⟩
    refine ⟨by rw [map_neg, Valuation.map_neg]; exact hy, ?_⟩
    rw [map_neg, eq_of_valuation_nnreal_lem_8 w hy]
    exact K.neg_mem hy'

private theorem iff_of_valuation_local_ring_lem {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) {y : Φ} :
    y ∈ valuationLocalRingRingHomDef l w K ↔ w (l y) ≤ 1 ∧ aux_decl_974 w (l y) ∈ K :=
  Iff.rfl

theorem aux_lem_30836 : valuationRingHomSubfieldDef_2 := by
  intro Φ Ω _ _ _ l w S hS hF x hx
  set K := Subfield.closure (aux_decl_974 w '' (l '' S)) with hK
  have hsub : Subring.closure S ≤ valuationLocalRingRingHomDef l w K :=
    Subring.closure_le.2 fun y hy => (iff_of_valuation_local_ring_lem l w K).2
      ⟨hS y hy, Subfield.subset_closure ⟨l y, ⟨y, hy, rfl⟩, rfl⟩⟩
  obtain ⟨a, ha, b, hb, hb1, hxb⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  have haK := ((iff_of_valuation_local_ring_lem l w K).1 (hsub ha)).2
  have h_step_44602 := ((iff_of_valuation_local_ring_lem l w K).1 (hsub hb)).2
  have hmul : aux_decl_974 w (l x) * aux_decl_974 w (l b) = aux_decl_974 w (l a) := by
    rw [← aux_eq_lem_9174 w hx hb1.le, ← map_mul, hxb]
  have aux_sym_8036 : aux_decl_974 w (l b) ≠ 0 := fun h => by
    have h' := (aux_iff_lem_1495 w hb1.le).1 h
    rw [hb1] at h'
    exact lt_irrefl _ h'
  have hx' : aux_decl_974 w (l x) = aux_decl_974 w (l a) * (aux_decl_974 w (l b))⁻¹ := by
    rw [← hmul, mul_inv_cancel_right₀ aux_sym_8036]
  rw [hx']
  exact K.mul_mem haK (K.inv_mem h_step_44602)

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4065
