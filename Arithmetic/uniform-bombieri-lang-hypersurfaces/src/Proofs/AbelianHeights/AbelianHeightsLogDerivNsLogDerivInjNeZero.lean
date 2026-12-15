import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.VAbs186

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

open Polynomial

noncomputable section

section WittSubspaceNs1056

universe u

variable {towerBound : Type u} [Field towerBound]

theorem inj_ne_zero_lem_20 : Function.Injective (algebraMap towerBound[X] (RatFunc towerBound)) :=
  IsFractionRing.injective towerBound[X] (RatFunc towerBound)

theorem abelian_heights_ne_zero_lem_356 {q : towerBound[X]} (hq : q ≠ 0) : algebraMap towerBound[X] (RatFunc towerBound) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero hq

theorem abelian_heights_eq_lem_708 (p q : towerBound[X]) (hq : q ≠ 0) :
    p * (algebraMap towerBound[X] (RatFunc towerBound) p / algebraMap towerBound[X] (RatFunc towerBound) q).denom =
      (algebraMap towerBound[X] (RatFunc towerBound) p / algebraMap towerBound[X] (RatFunc towerBound) q).num * q := by
  set z := algebraMap towerBound[X] (RatFunc towerBound) p / algebraMap towerBound[X] (RatFunc towerBound) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have e : algebraMap towerBound[X] (RatFunc towerBound) z.num / algebraMap towerBound[X] (RatFunc towerBound) z.denom = z :=
    RatFunc.num_div_denom z
  rw [hz, div_eq_div_iff (abelian_heights_ne_zero_lem_356 hd) (abelian_heights_ne_zero_lem_356 hq)] at e
  apply inj_ne_zero_lem_20
  simp only [map_mul]
  linear_combination -e

theorem deriv_eq_lem_98 (p q : towerBound[X]) (hq : q ≠ 0) :
    derivDef_24 (algebraMap towerBound[X] (RatFunc towerBound) p / algebraMap towerBound[X] (RatFunc towerBound) q) =
      algebraMap towerBound[X] (RatFunc towerBound) (derivative p * q - p * derivative q) /
        algebraMap towerBound[X] (RatFunc towerBound) q ^ 2 := by
  have h1 := abelian_heights_eq_lem_708 p q hq
  set z := algebraMap towerBound[X] (RatFunc towerBound) p / algebraMap towerBound[X] (RatFunc towerBound) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have H1 := congrArg (algebraMap towerBound[X] (RatFunc towerBound)) h1
  have H2 := congrArg (algebraMap towerBound[X] (RatFunc towerBound)) h2
  simp only [map_mul, map_add] at H1 H2
  unfold derivDef_24
  rw [div_eq_div_iff (pow_ne_zero 2 (abelian_heights_ne_zero_lem_356 hd)) (pow_ne_zero 2 (abelian_heights_ne_zero_lem_356 hq))]
  simp only [map_sub, map_mul]
  linear_combination (-(algebraMap towerBound[X] (RatFunc towerBound) z.denom * algebraMap towerBound[X] (RatFunc towerBound) q)) * H2 +
    (algebraMap towerBound[X] (RatFunc towerBound) (derivative z.denom) * algebraMap towerBound[X] (RatFunc towerBound) q +
      algebraMap towerBound[X] (RatFunc towerBound) (derivative q) * algebraMap towerBound[X] (RatFunc towerBound) z.denom) * H1

theorem abelian_heights_eq_lem_3124 {L : Type u} [Field L] (φ : towerBound →+* L) (a : L) (p q : towerBound[X])
    (hq : q.eval₂ φ a ≠ 0) :
    RatFunc.eval φ a (algebraMap towerBound[X] (RatFunc towerBound) p / algebraMap towerBound[X] (RatFunc towerBound) q) =
      p.eval₂ φ a / q.eval₂ φ a := by
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; simp at hq
  have h1 := abelian_heights_eq_lem_708 p q polynomial_rings_eq_lem_1442
  set z := algebraMap towerBound[X] (RatFunc towerBound) p / algebraMap towerBound[X] (RatFunc towerBound) q with hz
  have e := congrArg (eval₂ φ a) h1
  simp only [eval₂_mul] at e
  have hden : z.denom.eval₂ φ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    have hn : z.num.eval₂ φ a = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    have := congrArg (eval₂ φ a) huv
    simp [eval₂_mul, eval₂_add, h0, hn] at this
  unfold RatFunc.eval
  rw [div_eq_div_iff hden hq]
  linear_combination -e

def AbelianHeightsLogDerivNs {L : Type u} [Field L] (φ : towerBound →+* L) (a : L) (z : RatFunc towerBound) (v w : L) : Prop :=
  ∃ p q : towerBound[X], q.eval₂ φ a ≠ 0 ∧
    z = algebraMap towerBound[X] (RatFunc towerBound) p / algebraMap towerBound[X] (RatFunc towerBound) q ∧
    v = p.eval₂ φ a / q.eval₂ φ a ∧
    w = (derivative p * q - p * derivative q).eval₂ φ a / q.eval₂ φ a ^ 2

theorem AbelianHeightsLogDerivNs.abelian_heights_eq_lem_30 {L : Type u} [Field L] {φ : towerBound →+* L} {a : L} {z : RatFunc towerBound} {v w : L}
    (h : AbelianHeightsLogDerivNs φ a z v w) : RatFunc.eval φ a z = v ∧ RatFunc.eval φ a (derivDef_24 z) = w := by
  obtain ⟨p, q, hq, rfl, rfl, rfl⟩ := h
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨abelian_heights_eq_lem_3124 φ a p q hq, ?_⟩
  rw [deriv_eq_lem_98 p q polynomial_rings_eq_lem_1442, ← map_pow, abelian_heights_eq_lem_3124 φ a _ _ (by rw [eval₂_pow]; exact pow_ne_zero 2 hq),
    eval₂_pow]

theorem AbelianHeightsLogDerivNs.add {L : Type u} [Field L] {φ : towerBound →+* L} {a : L} {matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 : RatFunc towerBound} {v1 abelianHeightsDef_260 v2 complexAnalyticDef_38 : L}
    (h1 : AbelianHeightsLogDerivNs φ a matrix_linear_mem_lem_1776 v1 abelianHeightsDef_260) (h2 : AbelianHeightsLogDerivNs φ a matrix_linear_ne_zero_lem_38 v2 complexAnalyticDef_38) : AbelianHeightsLogDerivNs φ a (matrix_linear_mem_lem_1776 + matrix_linear_ne_zero_lem_38) (v1 + v2) (abelianHeightsDef_260 + complexAnalyticDef_38) := by
  obtain ⟨p1, witt_subspace_eq_lem_336, polynomial_rings_eq_lem_774, rfl, rfl, rfl⟩ := h1
  obtain ⟨p2, core_arithmetic_exists_lem_182, norm_le_lem_540, rfl, rfl, rfl⟩ := h2
  have h_ne_zero_hyp_1046 : witt_subspace_eq_lem_336 ≠ 0 := by rintro rfl; simp at polynomial_rings_eq_lem_774
  have h_ne_zero_hyp_226 : core_arithmetic_exists_lem_182 ≠ 0 := by rintro rfl; simp at norm_le_lem_540
  refine ⟨p1 * core_arithmetic_exists_lem_182 + p2 * witt_subspace_eq_lem_336, witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182, by rw [eval₂_mul]; exact mul_ne_zero polynomial_rings_eq_lem_774 norm_le_lem_540, ?_, ?_, ?_⟩
  · rw [div_add_div _ _ (abelian_heights_ne_zero_lem_356 h_ne_zero_hyp_1046) (abelian_heights_ne_zero_lem_356 h_ne_zero_hyp_226)]
    simp only [map_add, map_mul]
    ring
  · simp only [eval₂_mul, eval₂_add]
    field_simp
  · simp only [derivative_mul, derivative_add, eval₂_mul, eval₂_add, eval₂_sub]
    field_simp
    ring

theorem AbelianHeightsLogDerivNs.mvpoly_poly_eq_lem_20 {L : Type u} [Field L] (φ : towerBound →+* L) (a : L) : AbelianHeightsLogDerivNs φ a 0 0 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem AbelianHeightsLogDerivNs.core_arithmetic_prop_lem_8 {L : Type u} [Field L] {φ : towerBound →+* L} {a : L} {ι : Type*} (s : Finset ι)
    (z : ι → RatFunc towerBound) (v w : ι → L) (h : ∀ i ∈ s, AbelianHeightsLogDerivNs φ a (z i) (v i) (w i)) :
    AbelianHeightsLogDerivNs φ a (∑ i ∈ s, z i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AbelianHeightsLogDerivNs.mvpoly_poly_eq_lem_20 φ a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end WittSubspaceNs1056

end

end AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

namespace AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

open Polynomial

noncomputable section

section LogDeriv

universe u

variable {towerBound : Type u} [Field towerBound]

theorem abelian_heights_ne_zero_lem_82 (c : towerBound) : (RatFunc.X - algebraMap towerBound (RatFunc towerBound) c) ≠ 0 := by
  have : RatFunc.X - algebraMap towerBound (RatFunc towerBound) c = algebraMap towerBound[X] (RatFunc towerBound) (X - Polynomial.C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this]; exact abelian_heights_ne_zero_lem_356 (X_sub_C_ne_zero c)

theorem poly_deriv_ne_zero_lem_12 (c : towerBound) (E : towerBound[X]) (S1 CoreArithmeticNs2740 : RatFunc towerBound) (hE : E ≠ 0)
    (h1 : algebraMap towerBound[X] (RatFunc towerBound) (derivative E) / algebraMap towerBound[X] (RatFunc towerBound) E = S1)
    (h2 : algebraMap towerBound[X] (RatFunc towerBound) (derivative (derivative E) * E - derivative E ^ 2) /
        algebraMap towerBound[X] (RatFunc towerBound) E ^ 2 = -CoreArithmeticNs2740) :
    (X - Polynomial.C c) * E ≠ 0 ∧
    algebraMap towerBound[X] (RatFunc towerBound) (derivative ((X - Polynomial.C c) * E)) /
        algebraMap towerBound[X] (RatFunc towerBound) ((X - Polynomial.C c) * E) =
      1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) c) + S1 ∧
    algebraMap towerBound[X] (RatFunc towerBound) (derivative (derivative ((X - Polynomial.C c) * E)) *
          ((X - Polynomial.C c) * E) - derivative ((X - Polynomial.C c) * E) ^ 2) /
        algebraMap towerBound[X] (RatFunc towerBound) ((X - Polynomial.C c) * E) ^ 2 =
      -(1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) c) ^ 2 + CoreArithmeticNs2740) := by
  have hu := abelian_heights_ne_zero_lem_82 c
  have h_step_hyp_59776 := abelian_heights_ne_zero_lem_356 hE
  have hxu : algebraMap towerBound[X] (RatFunc towerBound) (X - Polynomial.C c) =
      RatFunc.X - algebraMap towerBound (RatFunc towerBound) c := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  refine ⟨mul_ne_zero (X_sub_C_ne_zero _) hE, ?_, ?_⟩
  · rw [← h1]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, hxu]
    field_simp
  · rw [neg_add, ← h2]
    simp only [derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, map_sub, map_pow, hxu]
    field_simp
    ring

theorem poly_deriv_sum_ne_zero_lem {ι : Type*} (s : Finset ι) (c : ι → towerBound) :
    (∏ i ∈ s, (X - Polynomial.C (c i))) ≠ 0 ∧
    algebraMap towerBound[X] (RatFunc towerBound) (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) /
        algebraMap towerBound[X] (RatFunc towerBound) (∏ i ∈ s, (X - Polynomial.C (c i))) =
      ∑ i ∈ s, 1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (c i)) ∧
    algebraMap towerBound[X] (RatFunc towerBound) (derivative (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) *
          (∏ i ∈ s, (X - Polynomial.C (c i))) - derivative (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2) /
        algebraMap towerBound[X] (RatFunc towerBound) (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2 =
      -∑ i ∈ s, 1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (c i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hE, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact poly_deriv_ne_zero_lem_12 (c i) _ _ _ hE h1 h2

end LogDeriv

end

end AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

namespace AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

open Polynomial

noncomputable section

section h_step_hyp_54456

variable {towerBound : Type} [Field towerBound] [DecidableEq towerBound]

theorem abelian_heights_finite_lem_8 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    (abelianHeightsDef_522 l C).Finite :=
  (Set.toFinite (C : Set (CoreArithmeticNs2748 l).toAffine.Point)).sdiff

theorem card_eq_lem_2 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    nat_deg_exists_lem l C = (abelian_heights_finite_lem_8 l C).toFinset.card + 1 := by
  unfold nat_deg_exists_lem
  rw [← Set.ncard_eq_toFinset_card _ (abelian_heights_finite_lem_8 l C),
    Set.ncard_sdiff_singleton_add_one C.zero_mem (Set.toFinite _)]
  exact Nat.card_coe_set_eq _

theorem abelian_heights_eq_lem_3062 (l : towerBound) : algebraMap towerBound[X] (RatFunc towerBound) (f l) =
    RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap towerBound (RatFunc towerBound) l) := by
  simp [f, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem deriv_eq_lem_434 (l : towerBound) : algebraMap towerBound[X] (RatFunc towerBound) (derivative (f l)) =
    3 * RatFunc.X ^ 2 - 2 * (1 + algebraMap towerBound (RatFunc towerBound) l) * RatFunc.X +
      algebraMap towerBound (RatFunc towerBound) l := by
  simp [f, derivative_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  ring

theorem deriv_eq_lem_446 (l c : towerBound) : (f l).eval c = c * (c - 1) * (c - l) := by simp [f]

theorem deriv_eq_lem_626 (l c : towerBound) : (derivative (f l)).eval c = 3 * c ^ 2 - 2 * (1 + l) * c + l := by
  simp [f, derivative_mul]; ring

theorem deriv_eq_lem_130 (l c : towerBound) :
    algebraMap towerBound (RatFunc towerBound) ((derivative (f l)).eval c) /
        (RatFunc.X - algebraMap towerBound (RatFunc towerBound) c) +
      2 * algebraMap towerBound (RatFunc towerBound) ((f l).eval c) /
        (RatFunc.X - algebraMap towerBound (RatFunc towerBound) c) ^ 2 =
    RatFunc.X - algebraMap towerBound (RatFunc towerBound) c -
      algebraMap towerBound[X] (RatFunc towerBound) (derivative (f l)) *
        (1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) c)) +
      2 * algebraMap towerBound[X] (RatFunc towerBound) (f l) *
        (1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) c) ^ 2) := by
  have hu := abelian_heights_ne_zero_lem_82 c
  rw [abelian_heights_eq_lem_3062, deriv_eq_lem_434, deriv_eq_lem_446, deriv_eq_lem_626]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  field_simp
  ring

end h_step_hyp_54456

end

end AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

namespace AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

open Polynomial

noncomputable section

theorem abelian_heights_ne_zero_lem_144 {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] : (nat_deg_exists_lem l C : RatFunc towerBound) ≠ 0 := by
  rw [← map_natCast (algebraMap towerBound (RatFunc towerBound))]
  refine (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ?_)
  rw [card_eq_lem_2 l C]; exact Nat.succ_ne_zero _

end

end AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

namespace AbelianHeightsNs446.V

open Polynomial AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

theorem abelian_heights_eq_lem_2598 : IsAbelianHeightsEqPred664 := by
  intro towerBound _ _ _ l C _
  have hfin := abelian_heights_finite_lem_8 l C
  have hn := abelian_heights_ne_zero_lem_144 l C
  obtain ⟨hD, hD1, val_fld_5152⟩ := poly_deriv_sum_ne_zero_lem hfin.toFinset (fun T => wittSubspaceDef_1026 T)
  have h_exists_hyp_264 : CoreArithmeticNs3878 l C = ∏ T ∈ hfin.toFinset, (X - Polynomial.C (wittSubspaceDef_1026 T)) :=
    finprod_mem_eq_finite_toFinset_prod _ hfin
  have h_step_hyp_2850 : MatrixLinearNs596 l C = (1 / (nat_deg_exists_lem l C : RatFunc towerBound)) *
      ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) := by
    rw [← hD1, MatrixLinearNs596, h_exists_hyp_264]
    field_simp
  have h_step_hyp_28942 : derivDef_24 (MatrixLinearNs596 l C) = (1 / (nat_deg_exists_lem l C : RatFunc towerBound)) *
      -∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) ^ 2 := by
    rw [← val_fld_5152]
    have e : MatrixLinearNs596 l C = algebraMap towerBound[X] (RatFunc towerBound)
        (Polynomial.C (1 / (nat_deg_exists_lem l C : towerBound)) * derivative (∏ T ∈ hfin.toFinset, (X - Polynomial.C (wittSubspaceDef_1026 T)))) /
        algebraMap towerBound[X] (RatFunc towerBound) (∏ T ∈ hfin.toFinset, (X - Polynomial.C (wittSubspaceDef_1026 T))) := by
      rw [MatrixLinearNs596, h_exists_hyp_264, map_mul, RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
      field_simp
    rw [e, deriv_eq_lem_98 _ _ hD]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, map_sub, map_pow,
      RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
    field_simp
  have hsum : ∑ᶠ T ∈ abelianHeightsDef_522 l C,
      (algebraMap towerBound (RatFunc towerBound) ((derivative (f l)).eval (wittSubspaceDef_1026 T)) /
          (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) +
        2 * algebraMap towerBound (RatFunc towerBound) ((f l).eval (wittSubspaceDef_1026 T)) /
          (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) ^ 2) =
      (hfin.toFinset.card : RatFunc towerBound) * RatFunc.X -
        algebraMap towerBound (RatFunc towerBound) (∑ T ∈ hfin.toFinset, wittSubspaceDef_1026 T) -
        algebraMap towerBound[X] (RatFunc towerBound) (derivative (f l)) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) +
        2 * algebraMap towerBound[X] (RatFunc towerBound) (f l) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [deriv_eq_lem_130, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, map_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hsx : matrixLinearDef_1608 l C = ∑ T ∈ hfin.toFinset, wittSubspaceDef_1026 T := finsum_mem_eq_finite_toFinset_sum _ hfin
  unfold abelianHeightsDef_156 zmodDef_102 M p
  rw [hsum, h_step_hyp_28942, h_step_hyp_2850, hsx]
  have hcard : (nat_deg_exists_lem l C : RatFunc towerBound) = (hfin.toFinset.card : RatFunc towerBound) + 1 := by
    rw [card_eq_lem_2 l C]; push_cast; ring
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) = A
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) ^ 2 = B
  simp only [map_div₀, map_sub, map_natCast]
  rw [hcard] at hn ⊢
  field_simp
  ring

end AbelianHeightsNs446.V

namespace AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

open Polynomial WeierstrassCurve.Affine

noncomputable section

section h_step_hyp_26758

variable {towerBound : Type} [Field towerBound] [DecidableEq towerBound] {L : Type} [Field L] [Algebra towerBound L] [DecidableEq L]

theorem abelian_heights_eq_lem_2558 (l : towerBound) {x y : towerBound} (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + polynomial_rings_le_lem_2 l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [CoreArithmeticNs2748] at e
  linear_combination e

theorem abelian_heights_eq_lem_848 (l : towerBound) {x y : L} (h : ((CoreArithmeticNs2748 l).toAffine⁄L).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap towerBound L (polynomial_rings_le_lem_2 l) * x ^ 2 + algebraMap towerBound L l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [CoreArithmeticNs2748] at e
  linear_combination e

theorem deriv_ne_zero_lem_2 (l : towerBound) (S : ((CoreArithmeticNs2748 l).toAffine⁄L).Point) (T : (CoreArithmeticNs2748 l).toAffine.Point)
    (hS0 : S ≠ 0) (val_fld_2864 : T ≠ 0) (h1 : S ≠ complexAnalyticDef_134 l L T) (h2 : S ≠ complexAnalyticDef_134 l L (-T)) :
    wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T) ≠ 0 ∧
    wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L T) + wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L (-T)) =
      2 * algebraMap towerBound L (wittSubspaceDef_1026 T) +
        2 * algebraMap towerBound L ((derivative (f l)).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) +
        4 * algebraMap towerBound L ((f l).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 2 ∧
    absDef_186 (S + complexAnalyticDef_134 l L T) + absDef_186 (S + complexAnalyticDef_134 l L (-T)) =
      2 * absDef_186 S * (-(algebraMap towerBound L ((derivative (f l)).eval (wittSubspaceDef_1026 T)) /
          (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 2) -
        4 * algebraMap towerBound L ((f l).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 3) := by
  rcases S with _ | ⟨IsCoreArithmeticLtPred36, polynomial_rings_eq_lem_4506, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨sqrtDef_2, sqrtDef_16, hT⟩
  · exact absurd rfl val_fld_2864
  obtain ⟨hT', hbc⟩ : ∃ h', complexAnalyticDef_134 l L (.some sqrtDef_2 sqrtDef_16 hT) =
      .some (W' := (CoreArithmeticNs2748 l).toAffine⁄L) (algebraMap towerBound L sqrtDef_2) (algebraMap towerBound L sqrtDef_16) h' := ⟨_, rfl⟩
  have hx : IsCoreArithmeticLtPred36 ≠ algebraMap towerBound L sqrtDef_2 := by
    intro hx
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT')).mp hx with h | h
    · exact h1 (h.trans hbc.symm)
    · exact h2 (by rw [map_neg, hbc]; exact h)
  have hs : IsCoreArithmeticLtPred36 - algebraMap towerBound L sqrtDef_2 ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨hT'', h_step_hyp_29638⟩ : ∃ h', complexAnalyticDef_134 l L (-(.some sqrtDef_2 sqrtDef_16 hT)) =
      .some (W' := (CoreArithmeticNs2748 l).toAffine⁄L) (algebraMap towerBound L sqrtDef_2)
        (algebraMap towerBound L ((CoreArithmeticNs2748 l).toAffine.negY sqrtDef_2 sqrtDef_16)) h' := ⟨_, rfl⟩
  rw [hbc, h_step_hyp_29638, Point.add_some (fun h => hx h.1), Point.add_some (fun h => hx h.1)]
  have coreArithmeticDef_1410 := abelian_heights_eq_lem_848 l hS
  have eT := congrArg (algebraMap towerBound L) (abelian_heights_eq_lem_2558 l hT)
  simp only [map_add, map_mul, map_pow] at eT
  have hneg : algebraMap towerBound L ((CoreArithmeticNs2748 l).toAffine.negY sqrtDef_2 sqrtDef_16) = -algebraMap towerBound L sqrtDef_16 := by simp [CoreArithmeticNs2748]
  simp only [wittSubspaceDef_1026, absDef_186, addY, negAddY, addX, negY, slope_of_X_ne hx, hneg, deriv_eq_lem_446, deriv_eq_lem_626]
  simp only [CoreArithmeticNs2748, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.baseChange, map_zero, zero_mul, add_zero, sub_zero, neg_sub, neg_zero]
  have hA : algebraMap towerBound L (polynomial_rings_le_lem_2 l) = -(1 + algebraMap towerBound L l) := by simp [polynomial_rings_le_lem_2]
  rw [hA] at coreArithmeticDef_1410 eT
  simp only [hA, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  refine ⟨hs, ?_, ?_⟩
  · field_simp
    linear_combination 2 * coreArithmeticDef_1410 + 2 * eT
  · field_simp
    linear_combination (-2 * polynomial_rings_eq_lem_4506) * coreArithmeticDef_1410 + (-6 * polynomial_rings_eq_lem_4506) * eT

end h_step_hyp_26758

end

end AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

namespace AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

open Polynomial WeierstrassCurve.Affine

noncomputable section

section ConvexMeasureNs170

variable {towerBound : Type} [Field towerBound] [DecidableEq towerBound]

theorem abelian_heights_prop_lem_738 {L : Type} [Field L] (φ : towerBound →+* L) (a : L) :
    AbelianHeightsLogDerivNs φ a (RatFunc.X : RatFunc towerBound) a 1 :=
  ⟨X, 1, by simp, by simp [RatFunc.algebraMap_X], by simp, by simp⟩

theorem abelian_heights_prop_lem_38 {L : Type} [Field L] (φ : towerBound →+* L) (a : L) (c d e : towerBound) (h : a - φ c ≠ 0) :
    AbelianHeightsLogDerivNs φ a
      (algebraMap towerBound (RatFunc towerBound) d / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) c) +
        2 * algebraMap towerBound (RatFunc towerBound) e / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) c) ^ 2)
      (φ d / (a - φ c) + 2 * φ e / (a - φ c) ^ 2)
      (-(φ d / (a - φ c) ^ 2) - 4 * φ e / (a - φ c) ^ 3) := by
  have hu := abelian_heights_ne_zero_lem_82 c
  refine ⟨Polynomial.C d * (X - Polynomial.C c) + Polynomial.C e + Polynomial.C e,
    (X - Polynomial.C c) ^ 2, by rw [eval₂_pow]; simpa using pow_ne_zero 2 h, ?_, ?_, ?_⟩
  · have e1 : algebraMap towerBound[X] (RatFunc towerBound) (X - Polynomial.C c) =
        RatFunc.X - algebraMap towerBound (RatFunc towerBound) c := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have e2 : ∀ t : towerBound, algebraMap towerBound[X] (RatFunc towerBound) (Polynomial.C t) = algebraMap towerBound (RatFunc towerBound) t := by
      intro t; simp [RatFunc.algebraMap_C]
    simp only [map_add, map_mul, map_pow, e1, e2]
    field_simp
    ring
  · simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    field_simp
    ring
  · simp only [derivative_add, derivative_mul, derivative_sub, derivative_pow, derivative_X,
      derivative_C, eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one,
      eval₂_zero, eval₂_natCast, zero_mul, zero_add, add_zero, sub_zero, mul_one, map_ofNat, map_natCast, Nat.cast_ofNat, eval₂_ofNat]
    field_simp
    ring

theorem abelian_heights_iff_lem_188 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (T : (CoreArithmeticNs2748 l).toAffine.Point) : T ∈ (abelian_heights_finite_lem_8 l C).toFinset ↔ T ∈ C ∧ T ≠ 0 := by
  simp [abelianHeightsDef_522]

theorem sum_mem_lem_684 {M : Type*} [AddCommMonoid M] (l : towerBound)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (g : (CoreArithmeticNs2748 l).toAffine.Point → M) :
    ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, g (-T) = ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, g T := by
  apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
  · intro T hT
    rw [abelian_heights_iff_lem_188] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T hT
    rw [abelian_heights_iff_lem_188] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T _; simp
  · intro T _; simp
  · intro T _; rfl

theorem abs_eq_zero_lem_80 (l : towerBound) (T : (CoreArithmeticNs2748 l).toAffine.Point) : wittSubspaceDef_1026 (-T) = wittSubspaceDef_1026 T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem abelian_heights_eq_lem_398 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) :
    (C : Set (CoreArithmeticNs2748 l).toAffine.Point) = insert 0 (abelianHeightsDef_522 l C) := by
  rw [abelianHeightsDef_522, Set.insert_sdiff_singleton, Set.insert_eq_of_mem C.zero_mem]

theorem sum_mem_lem_754 {M : Type*} [AddCommMonoid M] (l : towerBound)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (g : (CoreArithmeticNs2748 l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), g T =
      g 0 + ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, g T := by
  rw [abelian_heights_eq_lem_398, finsum_mem_insert _ (by simp [abelianHeightsDef_522]) (abelian_heights_finite_lem_8 l C),
    finsum_mem_eq_finite_toFinset_sum _ (abelian_heights_finite_lem_8 l C)]

theorem sum_mem_lem_1234 {M : Type*} [AddCommMonoid M] (l : towerBound)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) (U : (CoreArithmeticNs2748 l).toAffine.Point) (hU : U ∈ C)
    (g : (CoreArithmeticNs2748 l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), g (U + T) =
      ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), g T := by
  apply finsum_mem_eq_of_bijOn (fun T => U + T)
  · refine ⟨fun T hT => C.add_mem hU hT, fun T _ T' _ h => add_left_cancel h, fun T hT => ?_⟩
    exact ⟨-U + T, C.add_mem (C.neg_mem hU) hT, by simp⟩
  · intro T _; rfl

variable [CharZero towerBound] {L : Type} [Field L] [Algebra towerBound L] [DecidableEq L]

omit [DecidableEq L] in
theorem deriv_sum_ne_zero_lem (towerBound : Type) [Field towerBound] [CharZero towerBound] [Algebra towerBound L] : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap towerBound L) 2]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem deriv_sum_mem_lem_10 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (a : L)
    (h : ∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, a - algebraMap towerBound L (wittSubspaceDef_1026 T) ≠ 0) :
    AbelianHeightsLogDerivNs (algebraMap towerBound L) a (zmodDef_102 l C)
      (a + ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
        (algebraMap towerBound L ((derivative (f l)).eval (wittSubspaceDef_1026 T)) / (a - algebraMap towerBound L (wittSubspaceDef_1026 T)) +
          2 * algebraMap towerBound L ((f l).eval (wittSubspaceDef_1026 T)) / (a - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 2))
      (1 + ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
        (-(algebraMap towerBound L ((derivative (f l)).eval (wittSubspaceDef_1026 T)) / (a - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 2) -
          4 * algebraMap towerBound L ((f l).eval (wittSubspaceDef_1026 T)) / (a - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 3)) := by
  unfold zmodDef_102
  rw [finsum_mem_eq_finite_toFinset_sum _ (abelian_heights_finite_lem_8 l C)]
  exact (abelian_heights_prop_lem_738 _ a).add (AbelianHeightsLogDerivNs.core_arithmetic_prop_lem_8 _ _ _ _ fun T hT => abelian_heights_prop_lem_38 _ a _ _ _ (h T hT))

theorem matrixLinearDef_604 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (S : ((CoreArithmeticNs2748 l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ complexAnalyticDef_134 l L T) :
    S ≠ 0 ∧ ∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
      wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T) ≠ 0 ∧
      wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L T) + wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L (-T)) =
        2 * algebraMap towerBound L (wittSubspaceDef_1026 T) +
          2 * algebraMap towerBound L ((derivative (f l)).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) +
          4 * algebraMap towerBound L ((f l).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 2 ∧
      absDef_186 (S + complexAnalyticDef_134 l L T) + absDef_186 (S + complexAnalyticDef_134 l L (-T)) =
        2 * absDef_186 S * (-(algebraMap towerBound L ((derivative (f l)).eval (wittSubspaceDef_1026 T)) /
            (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 2) -
          4 * algebraMap towerBound L ((f l).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 3) := by
  have hS0 : S ≠ 0 := by simpa using hSC 0 C.zero_mem
  refine ⟨hS0, fun T hT => ?_⟩
  rw [abelian_heights_iff_lem_188] at hT
  exact deriv_ne_zero_lem_2 l S T hS0 hT.2 (hSC T hT.1) (hSC (-T) (C.neg_mem hT.1))

end ConvexMeasureNs170

end

end AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

namespace AbelianHeightsNs446.V

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

theorem abelian_heights_eq_lem_266 : IsSumNeZeroPred12 := by
  intro towerBound _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := matrixLinearDef_604 l C S hSC
  have hrep := deriv_sum_mem_lem_10 l C (wittSubspaceDef_1026 S) (fun T hT => (key T hT).1)
  rw [hrep.abelian_heights_eq_lem_30.1, finsum_mem_eq_finite_toFinset_sum _ (abelian_heights_finite_lem_8 l C)]
  congr 1
  have hr := sum_mem_lem_684 l C (fun T => wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L T) - algebraMap towerBound L (wittSubspaceDef_1026 T))
  simp only [abs_eq_zero_lem_80] at hr
  have h2 : (2 : L) * ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
        (wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L T) - algebraMap towerBound L (wittSubspaceDef_1026 T)) =
      2 * ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
        (algebraMap towerBound L ((derivative (f l)).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) +
          2 * algebraMap towerBound L ((f l).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 2) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, hx, -⟩ := key T hT
    linear_combination hx
  exact (mul_left_cancel₀ (deriv_sum_ne_zero_lem towerBound) h2).symm

theorem abelian_heights_eq_lem_654 : IsSumNeZeroPred22 := by
  intro towerBound _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := matrixLinearDef_604 l C S hSC
  have hrep := deriv_sum_mem_lem_10 l C (wittSubspaceDef_1026 S) (fun T hT => (key T hT).1)
  rw [hrep.abelian_heights_eq_lem_30.2, sum_mem_lem_754 l C (fun T => absDef_186 (S + complexAnalyticDef_134 l L T))]
  simp only [map_zero, add_zero]
  rw [mul_add, mul_one]
  congr 1
  have hr := sum_mem_lem_684 l C (fun T => absDef_186 (S + complexAnalyticDef_134 l L T))
  have h2 : (2 : L) * ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, absDef_186 (S + complexAnalyticDef_134 l L T) =
      2 * (absDef_186 S * ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
        (-(algebraMap towerBound L ((derivative (f l)).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 2) -
          4 * algebraMap towerBound L ((f l).eval (wittSubspaceDef_1026 T)) / (wittSubspaceDef_1026 S - algebraMap towerBound L (wittSubspaceDef_1026 T)) ^ 3)) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, -, hy⟩ := key T hT
    linear_combination hy
  exact (mul_left_cancel₀ (deriv_sum_ne_zero_lem towerBound) h2).symm

end AbelianHeightsNs446.V

namespace AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] {L : Type} [Field L] [Algebra towerBound L]
  [DecidableEq L]

theorem abelian_heights_ne_lem_12 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point)
    (S : ((CoreArithmeticNs2748 l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ complexAnalyticDef_134 l L T) (U : (CoreArithmeticNs2748 l).toAffine.Point)
    (hU : U ∈ C) : ∀ T ∈ C, S + complexAnalyticDef_134 l L U ≠ complexAnalyticDef_134 l L T := by
  intro T hT h
  apply hSC (T - U) (C.sub_mem hT hU)
  rw [map_sub, ← h, add_sub_cancel_right]

theorem sum_mem_lem_1054 (l : towerBound) (h0 : l ≠ 0) (h1 : l ≠ 1)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (S : ((CoreArithmeticNs2748 l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ complexAnalyticDef_134 l L T) :
    RatFunc.eval (algebraMap towerBound L) (wittSubspaceDef_1026 S) (zmodDef_102 l C) =
      ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L T) -
        ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, algebraMap towerBound L (wittSubspaceDef_1026 T) := by
  rw [AbelianHeightsNs446.V.abelian_heights_eq_lem_266 towerBound l h0 h1 C L S hSC, sum_mem_lem_754 l C (fun T => wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L T)),
    finsum_mem_eq_finite_toFinset_sum _ (abelian_heights_finite_lem_8 l C), Finset.sum_sub_distrib]
  simp only [map_zero, add_zero]
  ring

end

end AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

namespace AbelianHeightsNs446.V

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

theorem abelian_heights_eq_lem_178 : IsAbelianHeightsNeZeroPred14 := by
  intro towerBound _ _ _ l h0 h1 C _ L _ _ _ S hSC U hU
  have h_eq_hyp_5328 := abelian_heights_ne_lem_12 l C S hSC U hU
  have matrix_linear_mem_lem_1702 : ∀ {M : Type} [AddCommMonoid M] (g : ((CoreArithmeticNs2748 l).toAffine⁄L).Point → M),
      ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), g (S + complexAnalyticDef_134 l L U + complexAnalyticDef_134 l L T) =
        ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), g (S + complexAnalyticDef_134 l L T) := by
    intro M _ g
    have := sum_mem_lem_1234 l C U hU (fun T => g (S + complexAnalyticDef_134 l L T))
    simp only [map_add, ← add_assoc] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [sum_mem_lem_1054 l h0 h1 C _ h_eq_hyp_5328, sum_mem_lem_1054 l h0 h1 C _ hSC,
      matrix_linear_mem_lem_1702 (fun P => wittSubspaceDef_1026 P)]
  · rw [abelian_heights_eq_lem_654 towerBound l h0 h1 C L _ h_eq_hyp_5328, abelian_heights_eq_lem_654 towerBound l h0 h1 C L _ hSC, matrix_linear_mem_lem_1702 (fun P => absDef_186 P)]

end AbelianHeightsNs446.V
