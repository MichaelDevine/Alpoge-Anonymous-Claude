import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionWittSubspaceEqPart8

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal Classical in
noncomputable def wittSubspaceDef_628 (c : ZetaLSeriesNs6 K) (a : 𝓞 K) : ℂ :=
  if a = 0 then (if c.modulus = ⊤ then 1 else 0) else c.toFun (span {a}) * infPlaceProdInfPlaceDef c.inf_place_fld (a : K)

noncomputable def idealCardSumDef (c : ZetaLSeriesNs6 K) : ℂ :=
  (Nat.card (𝓞 K ⧸ c.modulus) : ℂ)⁻¹ * ∑ᶠ x : 𝓞 K ⧸ c.modulus, wittSubspaceDef_628 c (Quotient.out x)

open Ideal in
private theorem witt_subspace_eq_lem_120 (c : ZetaLSeriesNs6 K) (h : c.modulus = ⊤) {b : 𝓞 K} (hb : b ≠ 0) :
    c.toFun (span {b}) = infPlaceProdInfPlaceDef c.inf_place_fld (b : K) := by
  have hm : b - 1 ∈ c.modulus := by rw [h]; exact Submodule.mem_top
  rw [c.map_span b hb hm]
  rfl

omit [NumberField K] in
private theorem ideal_ne_zero_lem_6 {a : 𝓞 K} (ha : a ≠ 0) : (a : K) ≠ 0 := by
  exact_mod_cast ha

open Ideal Classical in
theorem witt_subspace_eq_zero_lem_172 (c : ZetaLSeriesNs6 K) (a b : 𝓞 K) : wittSubspaceDef_628 c (a * b) = wittSubspaceDef_628 c a * wittSubspaceDef_628 c b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [wittSubspaceDef_628, mul_zero, ite_true]
      split_ifs <;> simp
    · simp only [wittSubspaceDef_628, zero_mul, ite_true, if_neg hb]
      split_ifs with h
      · rw [witt_subspace_eq_lem_120 c h hb, witt_subspace_eq_of_inf_place_lem_18 _ (ideal_ne_zero_lem_6 hb), one_mul]
      · simp
  · by_cases hb : b = 0
    · subst hb
      simp only [wittSubspaceDef_628, mul_zero, ite_true, if_neg ha]
      split_ifs with h
      · rw [witt_subspace_eq_lem_120 c h ha, witt_subspace_eq_of_inf_place_lem_18 _ (ideal_ne_zero_lem_6 ha), mul_one]
      · simp
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [wittSubspaceDef_628, if_neg ha, if_neg hb, if_neg hab]
      rw [← Ideal.span_singleton_mul_span_singleton, c.map_mul]
      have : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by push_cast; rfl
      rw [this, witt_subspace_eq_of_inf_place_lem_12 _ (ideal_ne_zero_lem_6 ha) (ideal_ne_zero_lem_6 hb)]
      ring

open Ideal Classical in
theorem witt_subspace_eq_lem_1056 (c : ZetaLSeriesNs6 K) (ε : (𝓞 K)ˣ) (a : 𝓞 K) :
    wittSubspaceDef_628 c ((ε : 𝓞 K) * a) = infPlaceProdInfPlaceDef c.inf_place_fld ((ε : 𝓞 K) : K) * wittSubspaceDef_628 c a := by
  have he : (ε : 𝓞 K) ≠ 0 := Units.ne_zero ε
  by_cases ha : a = 0
  · subst ha
    simp only [wittSubspaceDef_628, mul_zero, ite_true]
    split_ifs with h
    · have h1 := witt_subspace_eq_lem_120 c h he
      rw [Ideal.span_singleton_eq_top.mpr ε.isUnit, c.map_top] at h1
      rw [← h1, mul_one]
    · simp
  · have h_dvd_hyp_70 : (ε : 𝓞 K) * a ≠ 0 := mul_ne_zero he ha
    simp only [wittSubspaceDef_628, if_neg ha, if_neg h_dvd_hyp_70]
    rw [Ideal.span_singleton_mul_left_unit ε.isUnit a]
    have : (((ε : 𝓞 K) * a : 𝓞 K) : K) = ((ε : 𝓞 K) : K) * (a : K) := by push_cast; rfl
    rw [this, witt_subspace_eq_of_inf_place_lem_12 _ (ideal_ne_zero_lem_6 he) (ideal_ne_zero_lem_6 ha)]
    ring

open Classical in
theorem ideal_norm_ne_zero_lem (c : ZetaLSeriesNs6 K) (a : 𝓞 K) : ‖wittSubspaceDef_628 c a‖ ≤ 1 := by
  unfold wittSubspaceDef_628
  split_ifs with h1 h2
  · simp
  · simp
  · rw [norm_mul, norm_eq_of_inf_place_lem _ (ideal_ne_zero_lem_6 h1), mul_one]
    exact c.norm_le_one _

open Ideal Classical in
theorem witt_subspace_eq_lem_2232 (c : ZetaLSeriesNs6 K) {a : 𝓞 K} (ha : a ≠ 0) :
    c.toFun (span {a}) = wittSubspaceDef_628 c a * infPlaceProdInfPlaceDef c.inf_place_fld (a : K) := by
  simp only [wittSubspaceDef_628, if_neg ha]
  rw [mul_assoc, witt_subspace_eq_of_inf_place_lem_18 _ (ideal_ne_zero_lem_6 ha), mul_one]

end ZetaLSeriesNs44

end Deduction
