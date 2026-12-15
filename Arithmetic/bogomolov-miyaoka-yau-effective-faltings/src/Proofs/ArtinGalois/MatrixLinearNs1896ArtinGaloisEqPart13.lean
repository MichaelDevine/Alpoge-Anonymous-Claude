import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs202

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem artin_galois_eq_zero_lem_6 (hL : LinearRecurrenceNs64) (P : Place Ω F) : P.val (0 : F) = 0 := by
  simpa using P.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (0 : Ω)

theorem artin_galois_le_lem_2308 (hL : LinearRecurrenceNs64) (P : Place Ω F) (b : Valuation Ω ℝ≥0) {a : F}
    (ha : a ≠ 0) (h : ¬P.suppSumProdDef 0 a⁻¹) : P.suppSumProdDef 0 a ∧ b (P.val a) ≤ 1 := by
  have hi : a⁻¹ ≠ 0 := inv_ne_zero ha
  rw [P.matrix_linear_iff_lem_570 hi, P.artin_galois_eq_lem_9850 hL.val_eq_lem_308 ha] at h
  have h1 : P.suppSumProdDef 1 a := (P.matrix_linear_iff_lem_570 ha).2 (by omega)
  have core_arithmetic_eq_lem_15176 : P.val a = 0 :=
    P.matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (c := 0) (by simpa using h1)
  exact ⟨P.sum_mem_lem_1812 (by norm_num) h1, by simp [core_arithmetic_eq_lem_15176]⟩

def ring (hL : LinearRecurrenceNs64) (P : Place Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F where
  carrier := {a | P.suppSumProdDef 0 a ∧ b (P.val a) ≤ 1}
  zero_mem' := ⟨P.matrix_linear_le_lem_2294 0, by simp [artin_galois_eq_zero_lem_6 hL P]⟩
  one_mem' := by
    refine ⟨by simpa using P.artin_galois_eq_lem_1500 hL.val_fld_270 (1 : Ω), ?_⟩
    have := P.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (1 : Ω)
    rw [map_one] at this
    simp [this]
  add_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨hL.artinGaloisDef_482 Ω F P 0 a c ha hc, ?_⟩
    rw [P.artin_galois_mem_lem_22 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 ha hc]
    exact (b.map_add _ _).trans (max_le ha' hc')
  mul_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨by simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 ha hc, ?_⟩
    rw [P.artin_galois_mem_lem_24 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 ha hc, map_mul]
    exact mul_le_one' ha' hc'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨P.matrix_linear_eq_lem_9004 hL.val_eq_lem_308 ha, ?_⟩
    have core_arithmetic_eq_lem_15176 : P.val (-a) = -P.val a := by
      apply P.matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816
      have h := P.matrix_linear_eq_lem_9004 hL.val_eq_lem_308 (P.matrix_linear_prop_lem_254 hL.val_fld_4816 ha)
      convert h using 1
      rw [map_neg]; ring
    rw [core_arithmetic_eq_lem_15176, Valuation.map_neg]
    exact ha'
  mem_or_inv_mem' := by
    intro a
    by_cases h0 : a = 0
    · left
      subst h0
      exact ⟨P.matrix_linear_le_lem_2294 0, by simp [artin_galois_eq_zero_lem_6 hL P]⟩
    by_cases h1 : P.suppSumProdDef 0 a⁻¹
    · by_cases h2 : P.suppSumProdDef 0 a
      · have core_arithmetic_eq_lem_15176 : P.val a * P.val a⁻¹ = 1 := by
          rw [← P.artin_galois_mem_lem_24 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 h2 h1, mul_inv_cancel₀ h0]
          simpa using P.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (1 : Ω)
        have hb : b (P.val a) * b (P.val a⁻¹) = 1 := by rw [← map_mul, core_arithmetic_eq_lem_15176, map_one]
        rcases le_total (b (P.val a)) 1 with h | h
        · exact Or.inl ⟨h2, h⟩
        · refine Or.inr ⟨h1, ?_⟩
          calc b (P.val a⁻¹) = 1 * b (P.val a⁻¹) := (one_mul _).symm
            _ ≤ b (P.val a) * b (P.val a⁻¹) := mul_le_mul_of_nonneg_right h zero_le
            _ = 1 := hb
      · right
        refine artin_galois_le_lem_2308 hL P b (inv_ne_zero h0) ?_
        rwa [inv_inv]
    · exact Or.inl (artin_galois_le_lem_2308 hL P b h0 h1)

end ArtinGaloisNs202

theorem ArtinGaloisNs202 : IsArtinGaloisEqPred752 := by
  unfold IsArtinGaloisEqPred752 IsArtinGaloisIffPred50 IsArtinGaloisPropPred58 IsArtinGaloisPropPred84
  intro hB L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ P b
  obtain ⟨hL, -⟩ := hB
  let A := ArtinGaloisNs202.ring hL P b.1
  let f := algebraMap F K
  obtain ⟨V, hV⟩ := (LocalSubring.map f A.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have mvpoly_poly_coeff_eq_lem_106 : ∀ a ∈ A, f a ∈ V := fun a ha => hle (Subring.mem_map.2 ⟨a, ha, rfl⟩)
  refine ⟨V, ?_, ?_⟩
  · intro c hc
    have h_step_hyp_61688 : algebraMap Ω F c ∈ A := by
      refine ⟨P.artin_galois_eq_lem_1500 hL.val_fld_270 c, ?_⟩
      rw [P.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816]
      exact hc
    rw [IsScalarTower.algebraMap_apply Ω F K]
    exact mvpoly_poly_coeff_eq_lem_106 _ h_step_hyp_61688
  · intro a
    constructor
    · intro ha
      by_contra hna
      change a ∉ A at hna
      have a0 : a ≠ 0 := fun h => hna (h ▸ A.zero_mem)
      have hi : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left hna
      let y : (LocalSubring.map f A.toLocalSubring).toSubring :=
        ⟨f a⁻¹, Subring.mem_map.2 ⟨_, hi, rfl⟩⟩
      have matrix_eq_lem_2288 : f a ≠ 0 := (map_ne_zero f).2 a0
      have hu : IsUnit (Subring.inclusion hle y) := by
        refine IsUnit.of_mul_eq_one ⟨f a, ha⟩ (Subtype.ext ?_)
        change f a⁻¹ * f a = 1
        rw [map_inv₀, inv_mul_cancel₀ matrix_eq_lem_2288]
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit y hu)
      obtain ⟨c, hc, h_step_hyp_22396⟩ := Subring.mem_map.1 w.2
      have h1 : f (a⁻¹ * c) = f 1 := by
        rw [map_mul, h_step_hyp_22396, map_one]
        exact congrArg Subtype.val hw
      have h2 : a⁻¹ * c = 1 := f.injective h1
      have h3 : c = a := by
        rw [← mul_right_inj' (inv_ne_zero a0), h2, inv_mul_cancel₀ a0]
      exact hna (h3 ▸ hc)
    · intro ha
      exact mvpoly_poly_coeff_eq_lem_106 a ha

end Arithmetic2.Parshin.MatrixLinearNs1896
