import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionWittSubspace628

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
open Ideal in
private theorem witt_subspace_mem_of_ideal_coprime_lem (I : Ideal (𝓞 K)) (a : 𝓞 K) :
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
private theorem witt_subspace_eq_lem_1738 (c : ZetaLSeriesNs6 K) (htop : c.modulus = ⊤) (a : 𝓞 K) :
    wittSubspaceDef_628 c a = 1 := by
  by_cases ha : a = 0
  · simp [wittSubspaceDef_628, ha, htop]
  · have h1 : c.toFun (span {a}) = infPlaceProdInfPlaceDef c.inf_place_fld (a : K) := by
      rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top)]
      rfl
    have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
    simp only [wittSubspaceDef_628, ha, ite_false]
    rw [h1, witt_subspace_eq_of_inf_place_lem_18 _ ha']

open Ideal in
private theorem witt_subspace_eq_zero_lem_108 (c : ZetaLSeriesNs6 K) (htop : c.modulus ≠ ⊤) {a : 𝓞 K}
    (ha : a ∈ c.modulus) : wittSubspaceDef_628 c a = 0 := by
  by_cases h0 : a = 0
  · simp [wittSubspaceDef_628, h0, htop]
  · have coeff_ne_zero_of_val_lem : span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact h0
    have hnc : ¬ IsCoprime (span {a}) c.modulus := by
      rw [witt_subspace_mem_of_ideal_coprime_lem]
      rintro ⟨u, hu⟩
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = u * a - (u * a - 1) := by ring
      rw [this]
      exact c.modulus.sub_mem (c.modulus.mul_mem_left u ha) hu
    have hz : c.toFun (span {a}) = 0 := ((c.eq_zero_iff _ coeff_ne_zero_of_val_lem).mpr hnc)
    simp only [wittSubspaceDef_628, h0, ite_false]
    rw [hz, zero_mul]

open Ideal in
private theorem witt_subspace_eq_lem_2710 (c : ZetaLSeriesNs6 K) {x : 𝓞 K} (hx : x ≠ 0)
    (h : x - 1 ∈ c.modulus) : wittSubspaceDef_628 c x = 1 := by
  have h1 : c.toFun (span {x}) = infPlaceProdInfPlaceDef c.inf_place_fld (x : K) := by
    rw [c.map_span x hx h]
    rfl
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  simp only [wittSubspaceDef_628, hx, ite_false]
  rw [h1, witt_subspace_eq_of_inf_place_lem_18 _ hx']

open Ideal in
theorem witt_subspace_eq_lem_2964 (c : ZetaLSeriesNs6 K) {a b : 𝓞 K} (h : a - b ∈ c.modulus) :
    wittSubspaceDef_628 c a = wittSubspaceDef_628 c b := by
  by_cases htop : c.modulus = ⊤
  · rw [witt_subspace_eq_lem_1738 c htop, witt_subspace_eq_lem_1738 c htop]
  by_cases haM : a ∈ c.modulus
  · have h_step_hyp_49306 : b ∈ c.modulus := by
      have : b = a - (a - b) := by ring
      rw [this]; exact c.modulus.sub_mem haM h
    rw [witt_subspace_eq_zero_lem_108 c htop haM, witt_subspace_eq_zero_lem_108 c htop h_step_hyp_49306]
  have h_step_hyp_49306 : b ∉ c.modulus := by
    intro hb
    apply haM
    have : a = (a - b) + b := by ring
    rw [this]; exact c.modulus.add_mem h hb
  have ha0 : a ≠ 0 := fun h0 => haM (h0 ▸ c.modulus.zero_mem)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h0 => h_step_hyp_49306 (h0 ▸ c.modulus.zero_mem)
  by_cases matrix_linear_eq_lem_10524 : IsCoprime (span {a}) c.modulus
  · obtain ⟨u, hu⟩ := (witt_subspace_mem_of_ideal_coprime_lem _ a).mp matrix_linear_eq_lem_10524
    have combinatoricsGraphDef_132 : u * b - 1 ∈ c.modulus := by
      have : u * b - 1 = (u * a - 1) - u * (a - b) := by ring
      rw [this]
      exact c.modulus.sub_mem hu (c.modulus.mul_mem_left u h)
    have coeff_ne_zero_of_val_lem : ∀ {x : 𝓞 K}, x - 1 ∈ c.modulus → x ≠ 0 := by
      intro x hx hx0
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = -(x - 1) := by rw [hx0]; ring
      rw [this]; exact c.modulus.neg_mem hx
    have matrix_linear_eq_lem_13958 := witt_subspace_eq_lem_2710 c (coeff_ne_zero_of_val_lem hu) hu
    have artin_galois_le_lem_2990 := witt_subspace_eq_lem_2710 c (coeff_ne_zero_of_val_lem combinatoricsGraphDef_132) combinatoricsGraphDef_132
    rw [witt_subspace_eq_zero_lem_172] at matrix_linear_eq_lem_13958 artin_galois_le_lem_2990
    have hu0 : wittSubspaceDef_628 c u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at matrix_linear_eq_lem_13958; exact zero_ne_one matrix_linear_eq_lem_13958
    exact mul_left_cancel₀ hu0 (matrix_linear_eq_lem_13958.trans artin_galois_le_lem_2990.symm)
  · have hcb : ¬ IsCoprime (span {b}) c.modulus := by
      intro hcb
      apply matrix_linear_eq_lem_10524
      obtain ⟨u, hu⟩ := (witt_subspace_mem_of_ideal_coprime_lem _ b).mp hcb
      refine (witt_subspace_mem_of_ideal_coprime_lem _ a).mpr ⟨u, ?_⟩
      have : u * a - 1 = (u * b - 1) + u * (a - b) := by ring
      rw [this]
      exact c.modulus.add_mem hu (c.modulus.mul_mem_left u h)
    have hna : span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha0
    have hnb : span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact polynomial_rings_eq_lem_496
    have norm_abs_le_lem_50 : c.toFun (span {a}) = 0 := (c.eq_zero_iff _ hna).mpr matrix_linear_eq_lem_10524
    have surjDef_24 : c.toFun (span {b}) = 0 := (c.eq_zero_iff _ hnb).mpr hcb
    simp only [wittSubspaceDef_628, ha0, polynomial_rings_eq_lem_496, ite_false]
    rw [norm_abs_le_lem_50, surjDef_24, zero_mul, zero_mul]

end ZetaLSeriesNs44

end Deduction
