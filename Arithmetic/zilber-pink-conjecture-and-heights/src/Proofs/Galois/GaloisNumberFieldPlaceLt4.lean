import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlaceLt

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma aux_lt_lem_327 (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (if 0 < x * y then (1 : ℤˣ) else -1) =
      (if 0 < x then (1 : ℤˣ) else -1) * (if 0 < y then (1 : ℤˣ) else -1) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · rw [if_pos (mul_pos_of_neg_of_neg hx hy), if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le), if_neg (not_lt.mpr hx.le),
      if_pos hy]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le), if_pos hx,
      if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_pos (mul_pos hx hy), if_pos hx, if_pos hy]
    decide

private noncomputable def numberFieldDef_5 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] : Kˣ →* (↥(placeAlgHomFinsetDef K M) → ℤˣ) where
  toFun a v := if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1
  map_one' := by
    funext v
    simp
  map_mul' a b := by
    funext v
    simp only [Units.val_mul, map_mul, Pi.mul_apply]
    exact aux_lt_lem_327 _ _ (by simp) (by simp)

omit [IsGalois K M] in
private lemma aux_lt_lem_26 (a : Kˣ) (v : ↥(placeAlgHomFinsetDef K M)) :
    numberFieldDef_5 K M a v = if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1 := rfl

private lemma aux_eq_lem_3814 : (numberFieldDef_5 K M).ker = subgroupDef_42 K M := by
  ext a
  rw [MonoidHom.mem_ker, aux_iff_lem_1741, funext_iff]
  constructor
  · intro h v aux_sym_6589
    have := h ⟨v, aux_sym_6589⟩
    rw [aux_lt_lem_26, Pi.one_apply] at this
    by_contra hc
    rw [if_neg hc] at this
    exact absurd this (by decide : (-1 : ℤˣ) ≠ 1)
  · intro h v
    rw [aux_lt_lem_26, Pi.one_apply, if_pos (h v.1 v.2)]

private lemma aux_surjective_lem_72 : Function.Surjective (numberFieldDef_5 K M) := by
  classical
  intro f
  let s : {v : InfinitePlace K // v.IsReal} → Kˣ := fun v =>
    if h : v ∈ placeAlgHomFinsetDef K M then (if f ⟨v, h⟩ = 1 then 1 else -1) else 1
  obtain ⟨b, -, hb⟩ := aux_lem_14989 (K := K) ∅ (by simp) (fun _ => 0) (fun _ => 1) s
  refine ⟨b, ?_⟩
  funext v
  rw [aux_lt_lem_26]
  have aux_sym_4750 : s v.1 = if f v = 1 then 1 else -1 := by
    simp only [s, dif_pos v.2]
  have hb' := hb v.1
  rw [aux_sym_4750] at hb'
  rcases Int.units_eq_one_or (f v) with h1 | h1
  · rw [if_pos h1] at hb'
    rw [h1, if_pos (hb'.mpr (by simp))]
  · have aux_sym_8036 : f v ≠ 1 := by rw [h1]; decide
    rw [if_neg aux_sym_8036] at hb'
    rw [h1, if_neg]
    rw [hb']
    simp

theorem card_eq_lem_209 : (subgroupDef_42 K M).index = 2 ^ (placeAlgHomFinsetDef K M).card := by
  rw [← aux_eq_lem_3814, Subgroup.index_ker,
    (MonoidHom.range_eq_top (f := numberFieldDef_5 K M)).mpr aux_surjective_lem_72, Subgroup.card_top,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end AuxNs5869

end AuxNs3766

end AuxNs288
