import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.NumberField.NumberFieldPlaceComplexEq3

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal Classical in
noncomputable def aux_sym_6469 (c : aux_sym_851 K) (a : 𝓞 K) : ℂ :=
  if a = 0 then (if c.modulus = ⊤ then 1 else 0) else c.toFun (span {a}) * aux_sym_2475 c.aux_sym_4017 (a : K)

noncomputable def complexCardSumDef_3 (c : aux_sym_851 K) : ℂ :=
  (Nat.card (𝓞 K ⧸ c.modulus) : ℂ)⁻¹ * ∑ᶠ x : 𝓞 K ⧸ c.modulus, aux_sym_6469 c (Quotient.out x)

open Ideal in
private theorem aux_eq_lem_727 (c : aux_sym_851 K) (h : c.modulus = ⊤) {b : 𝓞 K} (hb : b ≠ 0) :
    c.toFun (span {b}) = aux_sym_2475 c.aux_sym_4017 (b : K) := by
  have hm : b - 1 ∈ c.modulus := by rw [h]; exact Submodule.mem_top
  rw [c.map_span b hb hm]
  rfl

omit [NumberField K] in
private theorem aux_ne_zero_lem_447 {a : 𝓞 K} (ha : a ≠ 0) : (a : K) ≠ 0 := by
  exact_mod_cast ha

open Ideal Classical in
theorem aux_eq_lem_9835 (c : aux_sym_851 K) (a b : 𝓞 K) : aux_sym_6469 c (a * b) = aux_sym_6469 c a * aux_sym_6469 c b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [aux_sym_6469, mul_zero, ite_true]
      split_ifs <;> simp
    · simp only [aux_sym_6469, zero_mul, ite_true, if_neg hb]
      split_ifs with h
      · rw [aux_eq_lem_727 c h hb, eq_of_place_finset_lem_3 _ (aux_ne_zero_lem_447 hb), one_mul]
      · simp
  · by_cases hb : b = 0
    · subst hb
      simp only [aux_sym_6469, mul_zero, ite_true, if_neg ha]
      split_ifs with h
      · rw [aux_eq_lem_727 c h ha, eq_of_place_finset_lem_3 _ (aux_ne_zero_lem_447 ha), mul_one]
      · simp
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [aux_sym_6469, if_neg ha, if_neg hb, if_neg hab]
      rw [← Ideal.span_singleton_mul_span_singleton, c.map_mul]
      have : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by push_cast; rfl
      rw [this, eq_of_place_finset_lem _ (aux_ne_zero_lem_447 ha) (aux_ne_zero_lem_447 hb)]
      ring

open Ideal Classical in
theorem aux_eq_lem_5077 (c : aux_sym_851 K) (ε : (𝓞 K)ˣ) (a : 𝓞 K) :
    aux_sym_6469 c ((ε : 𝓞 K) * a) = aux_sym_2475 c.aux_sym_4017 ((ε : 𝓞 K) : K) * aux_sym_6469 c a := by
  have he : (ε : 𝓞 K) ≠ 0 := Units.ne_zero ε
  by_cases ha : a = 0
  · subst ha
    simp only [aux_sym_6469, mul_zero, ite_true]
    split_ifs with h
    · have h1 := aux_eq_lem_727 c h he
      rw [Ideal.span_singleton_eq_top.mpr ε.isUnit, c.map_top] at h1
      rw [← h1, mul_one]
    · simp
  · have h_step_15935 : (ε : 𝓞 K) * a ≠ 0 := mul_ne_zero he ha
    simp only [aux_sym_6469, if_neg ha, if_neg h_step_15935]
    rw [Ideal.span_singleton_mul_left_unit ε.isUnit a]
    have : (((ε : 𝓞 K) * a : 𝓞 K) : K) = ((ε : 𝓞 K) : K) * (a : K) := by push_cast; rfl
    rw [this, eq_of_place_finset_lem _ (aux_ne_zero_lem_447 he) (aux_ne_zero_lem_447 ha)]
    ring

open Classical in
theorem norm_le_lem_78 (c : aux_sym_851 K) (a : 𝓞 K) : ‖aux_sym_6469 c a‖ ≤ 1 := by
  unfold aux_sym_6469
  split_ifs with h1 h2
  · simp
  · simp
  · rw [norm_mul, norm_eq_of_place_finset_lem _ (aux_ne_zero_lem_447 h1), mul_one]
    exact c.norm_le_one _

open Ideal Classical in
theorem aux_eq_lem_10374 (c : aux_sym_851 K) {a : 𝓞 K} (ha : a ≠ 0) :
    c.toFun (span {a}) = aux_sym_6469 c a * aux_sym_2475 c.aux_sym_4017 (a : K) := by
  simp only [aux_sym_6469, if_neg ha]
  rw [mul_assoc, eq_of_place_finset_lem_3 _ (aux_ne_zero_lem_447 ha), mul_one]

end aux_sym_9369

end AuxNs288
