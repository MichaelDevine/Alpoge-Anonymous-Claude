module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [CharZero F]

abbrev weierstrassIntermediateFieldDef_3 (W : WeierstrassCurve F) : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ {aux_sym_4971 W}

noncomputable def weierstrassIntermediateFieldDef (W : WeierstrassCurve F) : WeierstrassCurve (weierstrassIntermediateFieldDef_3 W) :=
  WeierstrassCurve.ofJNe0Or1728 ⟨aux_sym_4971 W, IntermediateField.mem_adjoin_simple_self ℚ (aux_sym_4971 W)⟩

private noncomputable abbrev weierstrassIntermediateFieldDef_2 (W : WeierstrassCurve F) : weierstrassIntermediateFieldDef_3 W :=
  ⟨aux_sym_4971 W, IntermediateField.mem_adjoin_simple_self ℚ (aux_sym_4971 W)⟩

private lemma ne_zero_of_weierstrass_lem_14 {W : WeierstrassCurve F} (aux_sym_1391 : aux_sym_4971 W ≠ 0) : weierstrassIntermediateFieldDef_2 W ≠ 0 := by
  intro h
  exact aux_sym_1391 (congrArg Subtype.val h)

private lemma ne_zero_of_weierstrass_lem_15 {W : WeierstrassCurve F} (hj₁ : aux_sym_4971 W ≠ 1728) :
    weierstrassIntermediateFieldDef_2 W - 1728 ≠ 0 := by
  intro h
  apply hj₁
  have h' := congrArg (algebraMap (weierstrassIntermediateFieldDef_3 W) F) h
  rwa [map_sub, map_ofNat, map_zero, sub_eq_zero] at h'

private lemma eq_of_weierstrass_lem_81 {W : WeierstrassCurve F} (aux_sym_1391 : aux_sym_4971 W ≠ 0) (hj₁ : aux_sym_4971 W ≠ 1728) :
    aux_sym_4971 (weierstrassIntermediateFieldDef W) = weierstrassIntermediateFieldDef_2 W := by
  have h₀ := ne_zero_of_weierstrass_lem_14 aux_sym_1391
  have h₁ := ne_zero_of_weierstrass_lem_15 hj₁
  rw [aux_sym_4971, weierstrassIntermediateFieldDef, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
  field_simp

theorem ne_zero_of_weierstrass_lem_9 {W : WeierstrassCurve F} (aux_sym_1391 : aux_sym_4971 W ≠ 0) (hj₁ : aux_sym_4971 W ≠ 1728) :
    (weierstrassIntermediateFieldDef W).Δ ≠ 0 := by
  rw [weierstrassIntermediateFieldDef, WeierstrassCurve.ofJNe0Or1728_Δ]
  exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_weierstrass_lem_14 aux_sym_1391)) (pow_ne_zero _ (ne_zero_of_weierstrass_lem_15 hj₁))

theorem alg_hom_eq_of_weierstrass_lem {W : WeierstrassCurve F} (aux_sym_1391 : aux_sym_4971 W ≠ 0) (hj₁ : aux_sym_4971 W ≠ 1728) :
    algebraMap (weierstrassIntermediateFieldDef_3 W) F (aux_sym_4971 (weierstrassIntermediateFieldDef W)) = aux_sym_4971 W := by
  rw [eq_of_weierstrass_lem_81 aux_sym_1391 hj₁]
  rfl

theorem intermediate_field_eq_of_weierstrass_lem {W : WeierstrassCurve F} (aux_sym_1391 : aux_sym_4971 W ≠ 0) (hj₁ : aux_sym_4971 W ≠ 1728) :
    IntermediateField.adjoin ℚ {aux_sym_4971 (weierstrassIntermediateFieldDef W)} = (⊤ : IntermediateField ℚ (weierstrassIntermediateFieldDef_3 W)) := by
  apply IntermediateField.map_injective (weierstrassIntermediateFieldDef_3 W).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  have h : (weierstrassIntermediateFieldDef_3 W).val (aux_sym_4971 (weierstrassIntermediateFieldDef W)) = aux_sym_4971 W := alg_hom_eq_of_weierstrass_lem aux_sym_1391 hj₁
  rw [h]

theorem finrank_le_of_weierstrass_number_field_lem [NumberField F] (W : WeierstrassCurve F) :
    finrank ℚ (weierstrassIntermediateFieldDef_3 W) ≤ finrank ℚ F :=
  Submodule.finrank_le (weierstrassIntermediateFieldDef_3 W).toSubalgebra.toSubmodule

end AuxNs3019.AuxNs273
