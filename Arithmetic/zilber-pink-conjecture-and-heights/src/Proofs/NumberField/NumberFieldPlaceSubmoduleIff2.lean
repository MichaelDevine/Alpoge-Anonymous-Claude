import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.NumberField.NumberFieldPlaceSubmodule7

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
open Ideal in
private theorem iff_of_ideal_lem_38 (I : Ideal (𝓞 K)) (a : 𝓞 K) :
    IsCoprime (span {a}) I ↔ ∃ u : 𝓞 K, u * a - 1 ∈ I := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hi
    refine ⟨u, ?_⟩
    have : u * a - 1 = -j := by rw [← hij]; ring
    rw [this]
    exact I.neg_mem hj
  · rintro ⟨u, hu⟩
    refine ⟨u * a, Ideal.mem_span_singleton'.mpr ⟨u, rfl⟩, 1 - u * a, ?_, by ring⟩
    have : 1 - u * a = -(u * a - 1) := by ring
    rw [this]
    exact I.neg_mem hu

open Ideal in
private theorem aux_eq_lem_8013 (c : aux_sym_851 K) (htop : c.modulus = ⊤) (a : 𝓞 K) :
    aux_sym_6469 c a = 1 := by
  by_cases ha : a = 0
  · simp [aux_sym_6469, ha, htop]
  · have h1 : c.toFun (span {a}) = aux_sym_2475 c.aux_sym_4017 (a : K) := by
      rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top)]
      rfl
    have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
    simp only [aux_sym_6469, ha, ite_false]
    rw [h1, eq_of_place_finset_lem_3 _ ha']

open Ideal in
private theorem aux_eq_zero_lem_876 (c : aux_sym_851 K) (htop : c.modulus ≠ ⊤) {a : 𝓞 K}
    (ha : a ∈ c.modulus) : aux_sym_6469 c a = 0 := by
  by_cases h0 : a = 0
  · simp [aux_sym_6469, h0, htop]
  · have aux_sym_8036 : span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact h0
    have hnc : ¬ IsCoprime (span {a}) c.modulus := by
      rw [iff_of_ideal_lem_38]
      rintro ⟨u, hu⟩
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = u * a - (u * a - 1) := by ring
      rw [this]
      exact c.modulus.sub_mem (c.modulus.mul_mem_left u ha) hu
    have hz : c.toFun (span {a}) = 0 := ((c.eq_zero_iff _ aux_sym_8036).mpr hnc)
    simp only [aux_sym_6469, h0, ite_false]
    rw [hz, zero_mul]

open Ideal in
private theorem aux_eq_lem_12576 (c : aux_sym_851 K) {x : 𝓞 K} (hx : x ≠ 0)
    (h : x - 1 ∈ c.modulus) : aux_sym_6469 c x = 1 := by
  have h1 : c.toFun (span {x}) = aux_sym_2475 c.aux_sym_4017 (x : K) := by
    rw [c.map_span x hx h]
    rfl
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  simp only [aux_sym_6469, hx, ite_false]
  rw [h1, eq_of_place_finset_lem_3 _ hx']

open Ideal in
theorem aux_eq_lem_13827 (c : aux_sym_851 K) {a b : 𝓞 K} (h : a - b ∈ c.modulus) :
    aux_sym_6469 c a = aux_sym_6469 c b := by
  by_cases htop : c.modulus = ⊤
  · rw [aux_eq_lem_8013 c htop, aux_eq_lem_8013 c htop]
  by_cases haM : a ∈ c.modulus
  · have h_step_43635 : b ∈ c.modulus := by
      have : b = a - (a - b) := by ring
      rw [this]; exact c.modulus.sub_mem haM h
    rw [aux_eq_zero_lem_876 c htop haM, aux_eq_zero_lem_876 c htop h_step_43635]
  have h_step_43635 : b ∉ c.modulus := by
    intro hb
    apply haM
    have : a = (a - b) + b := by ring
    rw [this]; exact c.modulus.add_mem h hb
  have ha0 : a ≠ 0 := fun h0 => haM (h0 ▸ c.modulus.zero_mem)
  have aux_sym_989 : b ≠ 0 := fun h0 => h_step_43635 (h0 ▸ c.modulus.zero_mem)
  by_cases aux_sym_8282 : IsCoprime (span {a}) c.modulus
  · obtain ⟨u, hu⟩ := (iff_of_ideal_lem_38 _ a).mp aux_sym_8282
    have aux_sym_1520 : u * b - 1 ∈ c.modulus := by
      have : u * b - 1 = (u * a - 1) - u * (a - b) := by ring
      rw [this]
      exact c.modulus.sub_mem hu (c.modulus.mul_mem_left u h)
    have aux_sym_8036 : ∀ {x : 𝓞 K}, x - 1 ∈ c.modulus → x ≠ 0 := by
      intro x hx hx0
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = -(x - 1) := by rw [hx0]; ring
      rw [this]; exact c.modulus.neg_mem hx
    have aux_sym_10896 := aux_eq_lem_12576 c (aux_sym_8036 hu) hu
    have aux_sym_8738 := aux_eq_lem_12576 c (aux_sym_8036 aux_sym_1520) aux_sym_1520
    rw [aux_eq_lem_9835] at aux_sym_10896 aux_sym_8738
    have hu0 : aux_sym_6469 c u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at aux_sym_10896; exact zero_ne_one aux_sym_10896
    exact mul_left_cancel₀ hu0 (aux_sym_10896.trans aux_sym_8738.symm)
  · have hcb : ¬ IsCoprime (span {b}) c.modulus := by
      intro hcb
      apply aux_sym_8282
      obtain ⟨u, hu⟩ := (iff_of_ideal_lem_38 _ b).mp hcb
      refine (iff_of_ideal_lem_38 _ a).mpr ⟨u, ?_⟩
      have : u * a - 1 = (u * b - 1) + u * (a - b) := by ring
      rw [this]
      exact c.modulus.add_mem hu (c.modulus.mul_mem_left u h)
    have hna : span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha0
    have hnb : span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact aux_sym_989
    have aux_sym_3384 : c.toFun (span {a}) = 0 := (c.eq_zero_iff _ hna).mpr aux_sym_8282
    have aux_sym_10669 : c.toFun (span {b}) = 0 := (c.eq_zero_iff _ hnb).mpr hcb
    simp only [aux_sym_6469, ha0, aux_sym_989, ite_false]
    rw [aux_sym_3384, aux_sym_10669, zero_mul, zero_mul]

end aux_sym_9369

end AuxNs288
