import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs708

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

theorem aux_sym_290 (hL : AuxNs2638) (P : aux_sym_9762 Ω F) : P.val (0 : F) = 0 := by
  simpa using P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (0 : Ω)

theorem le_of_valuation_nnreal_lem_13 (hL : AuxNs2638) (P : aux_sym_9762 Ω F) (b : Valuation Ω ℝ≥0) {a : F}
    (ha : a ≠ 0) (h : ¬P.aux_decl_218 0 a⁻¹) : P.aux_decl_218 0 a ∧ b (P.val a) ≤ 1 := by
  have hi : a⁻¹ ≠ 0 := inv_ne_zero ha
  rw [P.aux_iff_lem_967 hi, P.aux_eq_lem_15486 hL.aux_sym_7194 ha] at h
  have h1 : P.aux_decl_218 1 a := (P.aux_iff_lem_967 ha).2 (by omega)
  have aux_sym_6589 : P.val a = 0 :=
    P.aux_lem_611 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (c := 0) (by simpa using h1)
  exact ⟨P.aux_lem_27824 (by norm_num) h1, by simp [aux_sym_6589]⟩

def ring (hL : AuxNs2638) (P : aux_sym_9762 Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F where
  carrier := {a | P.aux_decl_218 0 a ∧ b (P.val a) ≤ 1}
  zero_mem' := ⟨P.aux_sym_10205 0, by simp [aux_sym_290 hL P]⟩
  one_mem' := by
    refine ⟨by simpa using P.aux_sym_1816 hL.fld_124 (1 : Ω), ?_⟩
    have := P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (1 : Ω)
    rw [map_one] at this
    simp [this]
  add_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨hL.aux_sym_3120 Ω F P 0 a c ha hc, ?_⟩
    rw [P.aux_lem_530 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 ha hc]
    exact (b.map_add _ _).trans (max_le ha' hc')
  mul_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨by simpa using P.aux_sym_1014 hL.aux_sym_7194 ha hc, ?_⟩
    rw [P.aux_lem_585 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 ha hc, map_mul]
    exact mul_le_one' ha' hc'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨P.aux_sym_7075 hL.aux_sym_7194 ha, ?_⟩
    have aux_sym_6589 : P.val (-a) = -P.val a := by
      apply P.aux_lem_611 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926
      have h := P.aux_sym_7075 hL.aux_sym_7194 (P.aux_sym_1310 hL.aux_sym_7926 ha)
      convert h using 1
      rw [map_neg]; ring
    rw [aux_sym_6589, Valuation.map_neg]
    exact ha'
  mem_or_inv_mem' := by
    intro a
    by_cases h0 : a = 0
    · left
      subst h0
      exact ⟨P.aux_sym_10205 0, by simp [aux_sym_290 hL P]⟩
    by_cases h1 : P.aux_decl_218 0 a⁻¹
    · by_cases h2 : P.aux_decl_218 0 a
      · have aux_sym_6589 : P.val a * P.val a⁻¹ = 1 := by
          rw [← P.aux_lem_585 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 h2 h1, mul_inv_cancel₀ h0]
          simpa using P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (1 : Ω)
        have hb : b (P.val a) * b (P.val a⁻¹) = 1 := by rw [← map_mul, aux_sym_6589, map_one]
        rcases le_total (b (P.val a)) 1 with h | h
        · exact Or.inl ⟨h2, h⟩
        · refine Or.inr ⟨h1, ?_⟩
          calc b (P.val a⁻¹) = 1 * b (P.val a⁻¹) := (one_mul _).symm
            _ ≤ b (P.val a) * b (P.val a⁻¹) := mul_le_mul_of_nonneg_right h zero_le
            _ = 1 := hb
      · right
        refine le_of_valuation_nnreal_lem_13 hL P b (inv_ne_zero h0) ?_
        rwa [inv_inv]
    · exact Or.inl (le_of_valuation_nnreal_lem_13 hL P b h0 h1)

end AuxNs708

theorem AuxNs708 : auxDef_4618 := by
  unfold auxDef_4618 auxDef_5149 auxDef_4675 auxDef_6339
  intro hB L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ P b
  obtain ⟨hL, -⟩ := hB
  let A := AuxNs708.ring hL P b.1
  let f := algebraMap F K
  obtain ⟨V, hV⟩ := (LocalSubring.map f A.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have aux_sym_5060 : ∀ a ∈ A, f a ∈ V := fun a ha => hle (Subring.mem_map.2 ⟨a, ha, rfl⟩)
  refine ⟨V, ?_, ?_⟩
  · intro c hc
    have h_step_54585 : algebraMap Ω F c ∈ A := by
      refine ⟨P.aux_sym_1816 hL.fld_124 c, ?_⟩
      rw [P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926]
      exact hc
    rw [IsScalarTower.algebraMap_apply Ω F K]
    exact aux_sym_5060 _ h_step_54585
  · intro a
    constructor
    · intro ha
      by_contra hna
      change a ∉ A at hna
      have a0 : a ≠ 0 := fun h => hna (h ▸ A.zero_mem)
      have hi : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left hna
      let y : (LocalSubring.map f A.toLocalSubring).toSubring :=
        ⟨f a⁻¹, Subring.mem_map.2 ⟨_, hi, rfl⟩⟩
      have aux_sym_8343 : f a ≠ 0 := (map_ne_zero f).2 a0
      have hu : IsUnit (Subring.inclusion hle y) := by
        refine IsUnit.of_mul_eq_one ⟨f a, ha⟩ (Subtype.ext ?_)
        change f a⁻¹ * f a = 1
        rw [map_inv₀, inv_mul_cancel₀ aux_sym_8343]
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit y hu)
      obtain ⟨c, hc, h_step_19795⟩ := Subring.mem_map.1 w.2
      have h1 : f (a⁻¹ * c) = f 1 := by
        rw [map_mul, h_step_19795, map_one]
        exact congrArg Subtype.val hw
      have h2 : a⁻¹ * c = 1 := f.injective h1
      have h3 : c = a := by
        rw [← mul_right_inj' (inv_ne_zero a0), h2, inv_mul_cancel₀ a0]
      exact hna (h3 ▸ hc)
    · intro ha
      exact aux_sym_5060 a ha

end aux_sym_5167.AuxNs6225.AuxNs4727
