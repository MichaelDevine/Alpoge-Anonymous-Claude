import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionAbsLt232

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma artin_galois_lt_lem_212 (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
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

private noncomputable def artinGaloisDef_24 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] : Kˣ →* (↥(IsInfPlaceIdealExistsPred K M) → ℤˣ) where
  toFun a v := if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1
  map_one' := by
    funext v
    simp
  map_mul' a b := by
    funext v
    simp only [Units.val_mul, map_mul, Pi.mul_apply]
    exact artin_galois_lt_lem_212 _ _ (by simp) (by simp)

omit [IsGalois K M] in
private lemma artin_galois_lt_lem_4 (a : Kˣ) (v : ↥(IsInfPlaceIdealExistsPred K M)) :
    artinGaloisDef_24 K M a v = if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1 := rfl

private lemma artin_galois_eq_lem_2304 : (artinGaloisDef_24 K M).ker = IsIdealAbsLtPred K M := by
  ext a
  rw [MonoidHom.mem_ker, artin_galois_iff_lem_720, funext_iff]
  constructor
  · intro h v core_arithmetic_eq_lem_15176
    have := h ⟨v, core_arithmetic_eq_lem_15176⟩
    rw [artin_galois_lt_lem_4, Pi.one_apply] at this
    by_contra hc
    rw [if_neg hc] at this
    exact absurd this (by decide : (-1 : ℤˣ) ≠ 1)
  · intro h v
    rw [artin_galois_lt_lem_4, Pi.one_apply, if_pos (h v.1 v.2)]

private lemma inf_place_surj_eq_lem : Function.Surjective (artinGaloisDef_24 K M) := by
  classical
  intro f
  let s : {v : InfinitePlace K // v.IsReal} → Kˣ := fun v =>
    if h : v ∈ IsInfPlaceIdealExistsPred K M then (if f ⟨v, h⟩ = 1 then 1 else -1) else 1
  obtain ⟨b, -, hb⟩ := witt_subspace_le_of_matrix_zmod_lem (K := K) ∅ (by simp) (fun _ => 0) (fun _ => 1) s
  refine ⟨b, ?_⟩
  funext v
  rw [artin_galois_lt_lem_4]
  have artin_galois_eq_lem_4258 : s v.1 = if f v = 1 then 1 else -1 := by
    simp only [s, dif_pos v.2]
  have hb' := hb v.1
  rw [artin_galois_eq_lem_4258] at hb'
  rcases Int.units_eq_one_or (f v) with h1 | h1
  · rw [if_pos h1] at hb'
    rw [h1, if_pos (hb'.mpr (by simp))]
  · have coeff_ne_zero_of_val_lem : f v ≠ 1 := by rw [h1]; decide
    rw [if_neg coeff_ne_zero_of_val_lem] at hb'
    rw [h1, if_neg]
    rw [hb']
    simp

theorem card_eq_lem_668 : (IsIdealAbsLtPred K M).index = 2 ^ (IsInfPlaceIdealExistsPred K M).card := by
  rw [← artin_galois_eq_lem_2304, Subgroup.index_ker,
    (MonoidHom.range_eq_top (f := artinGaloisDef_24 K M)).mpr inf_place_surj_eq_lem, Subgroup.card_top,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
