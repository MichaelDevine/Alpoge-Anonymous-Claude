module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [CharZero F]

abbrev artinGaloisDef_1334 (W : WeierstrassCurve F) : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ {jInv W}

noncomputable def artinGaloisDef_370 (W : WeierstrassCurve F) : WeierstrassCurve (artinGaloisDef_1334 W) :=
  WeierstrassCurve.ofJNe0Or1728 ⟨jInv W, IntermediateField.mem_adjoin_simple_self ℚ (jInv W)⟩

private noncomputable abbrev artinGaloisDef_894 (W : WeierstrassCurve F) : artinGaloisDef_1334 W :=
  ⟨jInv W, IntermediateField.mem_adjoin_simple_self ℚ (jInv W)⟩

private lemma artin_galois_ne_zero_lem_370 {W : WeierstrassCurve F} (prop_fld_236 : jInv W ≠ 0) : artinGaloisDef_894 W ≠ 0 := by
  intro h
  exact prop_fld_236 (congrArg Subtype.val h)

private lemma artin_galois_ne_zero_lem_392 {W : WeierstrassCurve F} (hj₁ : jInv W ≠ 1728) :
    artinGaloisDef_894 W - 1728 ≠ 0 := by
  intro h
  apply hj₁
  have h' := congrArg (algebraMap (artinGaloisDef_1334 W) F) h
  rwa [map_sub, map_ofNat, map_zero, sub_eq_zero] at h'

private lemma artin_galois_eq_lem_8848 {W : WeierstrassCurve F} (prop_fld_236 : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728) :
    jInv (artinGaloisDef_370 W) = artinGaloisDef_894 W := by
  have h₀ := artin_galois_ne_zero_lem_370 prop_fld_236
  have h₁ := artin_galois_ne_zero_lem_392 hj₁
  rw [jInv, artinGaloisDef_370, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
  field_simp

theorem artin_galois_ne_zero_lem_246 {W : WeierstrassCurve F} (prop_fld_236 : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728) :
    (artinGaloisDef_370 W).Δ ≠ 0 := by
  rw [artinGaloisDef_370, WeierstrassCurve.ofJNe0Or1728_Δ]
  exact mul_ne_zero (pow_ne_zero _ (artin_galois_ne_zero_lem_370 prop_fld_236)) (pow_ne_zero _ (artin_galois_ne_zero_lem_392 hj₁))

theorem artin_galois_eq_lem_406 {W : WeierstrassCurve F} (prop_fld_236 : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728) :
    algebraMap (artinGaloisDef_1334 W) F (jInv (artinGaloisDef_370 W)) = jInv W := by
  rw [artin_galois_eq_lem_8848 prop_fld_236 hj₁]
  rfl

theorem artin_galois_eq_lem_10370 {W : WeierstrassCurve F} (prop_fld_236 : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728) :
    IntermediateField.adjoin ℚ {jInv (artinGaloisDef_370 W)} = (⊤ : IntermediateField ℚ (artinGaloisDef_1334 W)) := by
  apply IntermediateField.map_injective (artinGaloisDef_1334 W).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  have h : (artinGaloisDef_1334 W).val (jInv (artinGaloisDef_370 W)) = jInv W := artin_galois_eq_lem_406 prop_fld_236 hj₁
  rw [h]

theorem finrank_le_lem_94 [NumberField F] (W : WeierstrassCurve F) :
    finrank ℚ (artinGaloisDef_1334 W) ≤ finrank ℚ F :=
  Submodule.finrank_le (artinGaloisDef_1334 W).toSubalgebra.toSubmodule

end Corollaries.ConvexMeasureNs62
