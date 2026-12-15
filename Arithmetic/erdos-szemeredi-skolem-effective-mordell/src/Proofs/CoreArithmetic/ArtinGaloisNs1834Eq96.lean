module
public import Proofs.ArtinGalois.ArtinGaloisNs1834ArtinGaloisStruct160

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1834
open PolynomialRingsNs2126
open scoped NNReal

variable {Ω : Type} [Field Ω]

private theorem val_eq_lem_96 (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    polynomialRingsDef_1170 w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem polynomial_rings_iff_lem_384 (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    polynomialRingsDef_1170 w x = 0 ↔ w x < 1 := by
  rw [val_eq_lem_96 w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem polynomial_rings_eq_zero_lem_162 (w : Valuation Ω ℝ≥0) : polynomialRingsDef_1170 w 0 = 0 :=
  (polynomial_rings_iff_lem_384 w (by simp)).2 (by simp)

private theorem polynomial_rings_le_lem_1108 (w : Valuation Ω ℝ≥0) : polynomialRingsDef_1170 w 1 = 1 := by
  rw [val_eq_lem_96 w (by simp)]
  exact map_one _

private theorem polynomial_rings_eq_lem_4900 (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    polynomialRingsDef_1170 w (x + y) = polynomialRingsDef_1170 w x + polynomialRingsDef_1170 w y := by
  rw [val_eq_lem_96 w ((w.map_add x y).trans (max_le hx hy)), val_eq_lem_96 w hx, val_eq_lem_96 w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem polynomial_rings_eq_lem_4084 (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    polynomialRingsDef_1170 w (x * y) = polynomialRingsDef_1170 w x * polynomialRingsDef_1170 w y := by
  rw [val_eq_lem_96 w ((map_mul w x y).trans_le (mul_le_one' hx hy)), val_eq_lem_96 w hx, val_eq_lem_96 w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem polynomial_rings_eq_lem_1156 (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    polynomialRingsDef_1170 w (-x) = -polynomialRingsDef_1170 w x := by
  rw [val_eq_lem_96 w ((Valuation.map_neg w x).trans_le hx), val_eq_lem_96 w hx,
    ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def valDef_14 {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) : Subring Φ where
  carrier := {y | w (l y) ≤ 1 ∧ polynomialRingsDef_1170 w (l y) ∈ K}
  mul_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_mul, map_mul]; exact mul_le_one' hy hz, ?_⟩
    rw [map_mul, polynomial_rings_eq_lem_4084 w hy hz]
    exact K.mul_mem hy' hz'
  one_mem' := ⟨by simp, by rw [map_one, polynomial_rings_le_lem_1108]; exact K.one_mem⟩
  add_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_add]; exact (w.map_add _ _).trans (max_le hy hz), ?_⟩
    rw [map_add, polynomial_rings_eq_lem_4900 w hy hz]
    exact K.add_mem hy' hz'
  zero_mem' := ⟨by simp, by rw [map_zero, polynomial_rings_eq_zero_lem_162]; exact K.zero_mem⟩
  neg_mem' := by
    rintro y ⟨hy, hy'⟩
    refine ⟨by rw [map_neg, Valuation.map_neg]; exact hy, ?_⟩
    rw [map_neg, polynomial_rings_eq_lem_1156 w hy]
    exact K.neg_mem hy'

private theorem core_arithmetic_iff_of_val_lem_2 {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) {y : Φ} :
    y ∈ valDef_14 l w K ↔ w (l y) ≤ 1 ∧ polynomialRingsDef_1170 w (l y) ∈ K :=
  Iff.rfl

theorem core_arithmetic_eq_lem_23870 : ArtinGaloisStruct588 := by
  intro Φ Ω _ _ _ l w S hS hF x hx
  set K := Subfield.closure (polynomialRingsDef_1170 w '' (l '' S)) with hK
  have hsub : Subring.closure S ≤ valDef_14 l w K :=
    Subring.closure_le.2 fun y hy => (core_arithmetic_iff_of_val_lem_2 l w K).2
      ⟨hS y hy, Subfield.subset_closure ⟨l y, ⟨y, hy, rfl⟩, rfl⟩⟩
  obtain ⟨a, ha, b, hb, hb1, hxb⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  have haK := ((core_arithmetic_iff_of_val_lem_2 l w K).1 (hsub ha)).2
  have h_step_hyp_50392 := ((core_arithmetic_iff_of_val_lem_2 l w K).1 (hsub hb)).2
  have hmul : polynomialRingsDef_1170 w (l x) * polynomialRingsDef_1170 w (l b) = polynomialRingsDef_1170 w (l a) := by
    rw [← polynomial_rings_eq_lem_4084 w hx hb1.le, ← map_mul, hxb]
  have coeff_ne_zero_of_val_lem : polynomialRingsDef_1170 w (l b) ≠ 0 := fun h => by
    have h' := (polynomial_rings_iff_lem_384 w hb1.le).1 h
    rw [hb1] at h'
    exact lt_irrefl _ h'
  have hx' : polynomialRingsDef_1170 w (l x) = polynomialRingsDef_1170 w (l a) * (polynomialRingsDef_1170 w (l b))⁻¹ := by
    rw [← hmul, mul_inv_cancel_right₀ coeff_ne_zero_of_val_lem]
  rw [hx']
  exact K.mul_mem haK (K.inv_mem h_step_hyp_50392)

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1834
