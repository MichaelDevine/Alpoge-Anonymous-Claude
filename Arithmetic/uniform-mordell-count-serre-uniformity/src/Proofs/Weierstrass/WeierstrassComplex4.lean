module
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

@[expose] public section

namespace AuxNs3019

open PeriodPair

private noncomputable def complexDef_140 (L L' : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (hL : ∀ w, w ∈ L'.lattice ↔ ∃ v ∈ L.lattice, w = c * v) : L.lattice ≃ L'.lattice where
  toFun v := ⟨c * v, (hL _).mpr ⟨v, v.2, rfl⟩⟩
  invFun w := ⟨c⁻¹ * w, by
    obtain ⟨v, aux_sym_6589, hw⟩ := (hL w).mp w.2
    rw [hw, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact aux_sym_6589⟩
  left_inv v := Subtype.ext (by simp [hc])
  right_inv w := Subtype.ext (by simp [hc])

theorem weierstrass_eq_of_complex_lem_31 (L L' : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (hL : ∀ w, w ∈ L'.lattice ↔ ∃ v ∈ L.lattice, w = c * v) (z : ℂ) :
    L'.weierstrassP (c * z) = c⁻¹ ^ 2 * L.weierstrassP z := by
  simp only [PeriodPair.weierstrassP]
  rw [← (complexDef_140 L L' c hc hL).tsum_eq, ← tsum_mul_left]
  congr 1
  ext v
  simp only [complexDef_140, Equiv.coe_fn_mk]
  rw [← mul_sub, mul_pow, mul_pow]
  simp only [one_div, mul_inv, inv_pow]
  ring

theorem eq_of_complex_lem_658 (L L' : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (hL : ∀ w, w ∈ L'.lattice ↔ ∃ v ∈ L.lattice, w = c * v) (z : ℂ) :
    L'.derivWeierstrassP (c * z) = c⁻¹ ^ 3 * L.derivWeierstrassP z := by
  simp only [PeriodPair.derivWeierstrassP]
  rw [← (complexDef_140 L L' c hc hL).tsum_eq, mul_neg, ← tsum_mul_left]
  refine congrArg Neg.neg (tsum_congr fun v ↦ ?_)
  simp only [complexDef_140, Equiv.coe_fn_mk]
  rw [← mul_sub, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
  ring

theorem weierstrass_eq_of_complex_lem_22 (L : PeriodPair) (c : ℂ) (hc : c ^ 2 = -1)
    (hL : ∀ w, w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = c * v) (z : ℂ) :
    L.weierstrassP (c * z) = -L.weierstrassP z := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  rw [weierstrass_eq_of_complex_lem_31 L L c hc0 hL, inv_pow, hc]
  ring

theorem weierstrass_eq_of_complex_lem_5 (L : PeriodPair) (c : ℂ) (hc : c ^ 3 = 1)
    (hL : ∀ w, w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = c * v) (z : ℂ) :
    L.weierstrassP (c * z) = c * L.weierstrassP z := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  rw [weierstrass_eq_of_complex_lem_31 L L c hc0 hL]
  congr 1
  have h : c⁻¹ ^ 2 * c ^ 3 = c := by
    field_simp
  rw [hc, mul_one] at h
  exact h

end AuxNs3019
