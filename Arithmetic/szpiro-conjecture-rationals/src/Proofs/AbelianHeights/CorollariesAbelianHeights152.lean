module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

public section

namespace Corollaries

open PowerSeries

variable {A : Type} [CommRing A]

private noncomputable def abelianHeightsDef_152 (W : WeierstrassCurve A) (t w : A⟦X⟧) : A⟦X⟧ :=
  t ^ 3 + C W.a₁ * t * w + C W.a₂ * t ^ 2 * w + C W.a₃ * w ^ 2 + C W.a₄ * t * w ^ 2 +
    C W.a₆ * w ^ 3

private lemma abelian_heights_eq_zero_lem_134 (W : WeierstrassCurve A) {t w : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) :
    constantCoeff (abelianHeightsDef_152 W t w) = 0 := by
  simp [abelianHeightsDef_152, ht, hw]

private lemma abelian_heights_dvd_lem_194 (W : WeierstrassCurve A) {t w w' : A⟦X⟧} {n : ℕ}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (h : X ^ n ∣ w - w') : X ^ (n + 1) ∣ abelianHeightsDef_152 W t w - abelianHeightsDef_152 W t w' := by
  have hg : X ∣ C W.a₁ * t + C W.a₂ * t ^ 2 + C W.a₃ * (w + w') + C W.a₄ * t * (w + w') +
      C W.a₆ * (w ^ 2 + w * w' + w' ^ 2) := by
    rw [X_dvd_iff]
    simp [ht, hw, hw']
  have he : abelianHeightsDef_152 W t w - abelianHeightsDef_152 W t w' = (w - w') * (C W.a₁ * t + C W.a₂ * t ^ 2 +
      C W.a₃ * (w + w') + C W.a₄ * t * (w + w') + C W.a₆ * (w ^ 2 + w * w' + w' ^ 2)) := by
    simp only [abelianHeightsDef_152]
    ring
  rw [he, pow_succ]
  exact mul_dvd_mul h hg

private lemma core_arithmetic_eq_zero_lem_580 {φ : A⟦X⟧} (h : ∀ n : ℕ, X ^ n ∣ φ) : φ = 0 := by
  ext m
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)

private lemma abelian_heights_eq_zero_lem_160 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) : constantCoeff ((abelianHeightsDef_152 W t)^[k] 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact abelian_heights_eq_zero_lem_134 W ht ih

private lemma abelian_heights_dvd_lem_180 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ (abelianHeightsDef_152 W t)^[k + 1] 0 - (abelianHeightsDef_152 W t)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := abelian_heights_dvd_lem_194 W ht (abelian_heights_eq_zero_lem_160 W ht (k + 1))
      (abelian_heights_eq_zero_lem_160 W ht k) ih
    simpa only [Function.iterate_succ_apply'] using h

private lemma abelian_heights_dvd_lem_14 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) {k m : ℕ} (artin_galois_eq_lem_8704 : k ≤ m) :
    X ^ k ∣ (abelianHeightsDef_152 W t)^[m] 0 - (abelianHeightsDef_152 W t)^[k] 0 := by
  induction m, artin_galois_eq_lem_8704 using Nat.le_induction with
  | base => simp
  | succ m artin_galois_eq_lem_8704 ih =>
    have hs : (abelianHeightsDef_152 W t)^[m + 1] 0 - (abelianHeightsDef_152 W t)^[k] 0 =
        ((abelianHeightsDef_152 W t)^[m + 1] 0 - (abelianHeightsDef_152 W t)^[m] 0) +
          ((abelianHeightsDef_152 W t)^[m] 0 - (abelianHeightsDef_152 W t)^[k] 0) := by ring
    rw [hs]
    exact dvd_add ((pow_dvd_pow X artin_galois_eq_lem_8704).trans (abelian_heights_dvd_lem_180 W ht m)) ih

private noncomputable def coeffDef_58 (W : WeierstrassCurve A) (t : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => coeff n ((abelianHeightsDef_152 W t)^[n + 1] 0)

private lemma abelian_heights_dvd_lem_120 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ coeffDef_58 W t - (abelianHeightsDef_152 W t)^[k] 0 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := X_pow_dvd_iff.mp (abelian_heights_dvd_lem_14 W ht (Nat.succ_le_of_lt hm)) m
    (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, coeffDef_58, coeff_mk, ← h, sub_self]

private lemma abelian_heights_eq_zero_lem_244 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : constantCoeff (coeffDef_58 W t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeffDef_58, coeff_mk,
    coeff_zero_eq_constantCoeff_apply]
  exact abelian_heights_eq_zero_lem_160 W ht 1

private lemma abelian_heights_eq_lem_3164 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : abelianHeightsDef_152 W t (coeffDef_58 W t) = coeffDef_58 W t := by
  rw [← sub_eq_zero]
  refine core_arithmetic_eq_zero_lem_580 fun n => ?_
  have h₁ := abelian_heights_dvd_lem_194 W ht (abelian_heights_eq_zero_lem_244 W ht)
    (abelian_heights_eq_zero_lem_160 W ht n) (abelian_heights_dvd_lem_120 W ht n)
  have h₂ := abelian_heights_dvd_lem_120 W ht (n + 1)
  rw [Function.iterate_succ_apply'] at h₂
  have hs : abelianHeightsDef_152 W t (coeffDef_58 W t) - coeffDef_58 W t =
      (abelianHeightsDef_152 W t (coeffDef_58 W t) - abelianHeightsDef_152 W t ((abelianHeightsDef_152 W t)^[n] 0)) -
        (coeffDef_58 W t - abelianHeightsDef_152 W t ((abelianHeightsDef_152 W t)^[n] 0)) := by ring
  rw [hs]
  exact (pow_dvd_pow X (Nat.le_succ n)).trans (dvd_sub h₁ h₂)

private lemma abelian_heights_eq_lem_1092 (W : WeierstrassCurve A) {t w w' : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (hf : w = abelianHeightsDef_152 W t w) (hf' : w' = abelianHeightsDef_152 W t w') : w = w' := by
  rw [← sub_eq_zero]
  refine core_arithmetic_eq_zero_lem_580 fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h := abelian_heights_dvd_lem_194 W ht hw hw' ih
    rwa [← hf, ← hf'] at h

theorem abelian_heights_eq_lem_2992 : AbelianHeightsStruct24 := by
  intro A _ W t ht
  refine ⟨coeffDef_58 W t, ⟨ht, abelian_heights_eq_zero_lem_244 W ht,
    (abelian_heights_eq_lem_3164 W ht).symm⟩, ?_⟩
  rintro w ⟨-, hw, hf⟩
  exact abelian_heights_eq_lem_1092 W ht hw (abelian_heights_eq_zero_lem_244 W ht) hf
    (abelian_heights_eq_lem_3164 W ht).symm

end Corollaries
