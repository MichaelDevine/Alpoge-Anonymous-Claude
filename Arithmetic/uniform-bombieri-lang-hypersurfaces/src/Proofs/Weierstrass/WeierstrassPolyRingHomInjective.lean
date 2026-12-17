import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace aux_sym_8266.V.WeierstrassPolyNs4

open Polynomial

noncomputable section

section aux_sym_9507

universe u

variable {aux_sym_1797 : Type u} [Field aux_sym_1797]

theorem poly_alg_hom_injective_lem_3 : Function.Injective (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797)) :=
  IsFractionRing.injective aux_sym_1797[X] (RatFunc aux_sym_1797)

theorem poly_alg_hom_ne_zero_lem_21 {q : aux_sym_1797[X]} (hq : q ≠ 0) : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero hq

theorem of_poly_lem_77 (p q : aux_sym_1797[X]) (hq : q ≠ 0) :
    p * (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q).denom =
      (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q).num * q := by
  set z := algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have e : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.num / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom = z :=
    RatFunc.num_div_denom z
  rw [hz, div_eq_div_iff (poly_alg_hom_ne_zero_lem_21 hd) (poly_alg_hom_ne_zero_lem_21 hq)] at e
  apply poly_alg_hom_injective_lem_3
  simp only [map_mul]
  linear_combination -e

theorem of_poly_lem_40 (p q : aux_sym_1797[X]) (hq : q ≠ 0) :
    polyAlgHomDef (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q) =
      algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative p * q - p * derivative q) /
        algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q ^ 2 := by
  have h1 := of_poly_lem_77 p q hq
  set z := algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have H1 := congrArg (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797)) h1
  have H2 := congrArg (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797)) h2
  simp only [map_mul, map_add] at H1 H2
  unfold polyAlgHomDef
  rw [div_eq_div_iff (pow_ne_zero 2 (poly_alg_hom_ne_zero_lem_21 hd)) (pow_ne_zero 2 (poly_alg_hom_ne_zero_lem_21 hq))]
  simp only [map_sub, map_mul]
  linear_combination (-(algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q)) * H2 +
    (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative z.denom) * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q +
      algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative q) * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom) * H1

theorem poly_alg_hom_of_ring_hom_lem_2 {L : Type u} [Field L] (φ : aux_sym_1797 →+* L) (a : L) (p q : aux_sym_1797[X])
    (hq : q.eval₂ φ a ≠ 0) :
    RatFunc.eval φ a (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q) =
      p.eval₂ φ a / q.eval₂ φ a := by
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; simp at hq
  have h1 := of_poly_lem_77 p q aux_sym_2439
  set z := algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q with hz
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

def AuxNs4076 {L : Type u} [Field L] (φ : aux_sym_1797 →+* L) (a : L) (z : RatFunc aux_sym_1797) (v w : L) : Prop :=
  ∃ p q : aux_sym_1797[X], q.eval₂ φ a ≠ 0 ∧
    z = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q ∧
    v = p.eval₂ φ a / q.eval₂ φ a ∧
    w = (derivative p * q - p * derivative q).eval₂ φ a / q.eval₂ φ a ^ 2

theorem AuxNs4076.eval_lem_2 {L : Type u} [Field L] {φ : aux_sym_1797 →+* L} {a : L} {z : RatFunc aux_sym_1797} {v w : L}
    (h : AuxNs4076 φ a z v w) : RatFunc.eval φ a z = v ∧ RatFunc.eval φ a (polyAlgHomDef z) = w := by
  obtain ⟨p, q, hq, rfl, rfl, rfl⟩ := h
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨poly_alg_hom_of_ring_hom_lem_2 φ a p q hq, ?_⟩
  rw [of_poly_lem_40 p q aux_sym_2439, ← map_pow, poly_alg_hom_of_ring_hom_lem_2 φ a _ _ (by rw [eval₂_pow]; exact pow_ne_zero 2 hq),
    eval₂_pow]

theorem AuxNs4076.add {L : Type u} [Field L] {φ : aux_sym_1797 →+* L} {a : L} {aux_sym_7014 aux_sym_619 : RatFunc aux_sym_1797} {v1 aux_sym_3055 v2 aux_sym_2416 : L}
    (h1 : AuxNs4076 φ a aux_sym_7014 v1 aux_sym_3055) (h2 : AuxNs4076 φ a aux_sym_619 v2 aux_sym_2416) : AuxNs4076 φ a (aux_sym_7014 + aux_sym_619) (v1 + v2) (aux_sym_3055 + aux_sym_2416) := by
  obtain ⟨p1, aux_sym_1323, aux_sym_1386, rfl, rfl, rfl⟩ := h1
  obtain ⟨p2, aux_sym_1492, aux_sym_5010, rfl, rfl, rfl⟩ := h2
  have h_step_28835 : aux_sym_1323 ≠ 0 := by rintro rfl; simp at aux_sym_1386
  have h_step_6767 : aux_sym_1492 ≠ 0 := by rintro rfl; simp at aux_sym_5010
  refine ⟨p1 * aux_sym_1492 + p2 * aux_sym_1323, aux_sym_1323 * aux_sym_1492, by rw [eval₂_mul]; exact mul_ne_zero aux_sym_1386 aux_sym_5010, ?_, ?_, ?_⟩
  · rw [div_add_div _ _ (poly_alg_hom_ne_zero_lem_21 h_step_28835) (poly_alg_hom_ne_zero_lem_21 h_step_6767)]
    simp only [map_add, map_mul]
    ring
  · simp only [eval₂_mul, eval₂_add]
    field_simp
  · simp only [derivative_mul, derivative_add, eval₂_mul, eval₂_add, eval₂_sub]
    field_simp
    ring

theorem AuxNs4076.aux_sym_256 {L : Type u} [Field L] (φ : aux_sym_1797 →+* L) (a : L) : AuxNs4076 φ a 0 0 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem AuxNs4076.aux_sym_39 {L : Type u} [Field L] {φ : aux_sym_1797 →+* L} {a : L} {ι : Type*} (s : Finset ι)
    (z : ι → RatFunc aux_sym_1797) (v w : ι → L) (h : ∀ i ∈ s, AuxNs4076 φ a (z i) (v i) (w i)) :
    AuxNs4076 φ a (∑ i ∈ s, z i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs4076.aux_sym_256 φ a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end aux_sym_9507

end

end aux_sym_8266.V.WeierstrassPolyNs4

namespace aux_sym_8266.V.WeierstrassPolyNs4

open Polynomial

noncomputable section

section LogDeriv

universe u

variable {aux_sym_1797 : Type u} [Field aux_sym_1797]

theorem aux_ne_zero_lem_309 (c : aux_sym_1797) : (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) ≠ 0 := by
  have : RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (X - Polynomial.C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this]; exact poly_alg_hom_ne_zero_lem_21 (X_sub_C_ne_zero c)

theorem poly_alg_hom_ne_zero_lem_14 (c : aux_sym_1797) (E : aux_sym_1797[X]) (S1 aux_sym_7370 : RatFunc aux_sym_1797) (hE : E ≠ 0)
    (h1 : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative E) / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) E = S1)
    (h2 : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (derivative E) * E - derivative E ^ 2) /
        algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) E ^ 2 = -aux_sym_7370) :
    (X - Polynomial.C c) * E ≠ 0 ∧
    algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative ((X - Polynomial.C c) * E)) /
        algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) ((X - Polynomial.C c) * E) =
      1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) + S1 ∧
    algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (derivative ((X - Polynomial.C c) * E)) *
          ((X - Polynomial.C c) * E) - derivative ((X - Polynomial.C c) * E) ^ 2) /
        algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) ((X - Polynomial.C c) * E) ^ 2 =
      -(1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) ^ 2 + aux_sym_7370) := by
  have hu := aux_ne_zero_lem_309 c
  have h_step_52888 := poly_alg_hom_ne_zero_lem_21 hE
  have hxu : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (X - Polynomial.C c) =
      RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c := by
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

theorem sum_prod_ne_zero_lem {ι : Type*} (s : Finset ι) (c : ι → aux_sym_1797) :
    (∏ i ∈ s, (X - Polynomial.C (c i))) ≠ 0 ∧
    algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) /
        algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (∏ i ∈ s, (X - Polynomial.C (c i))) =
      ∑ i ∈ s, 1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (c i)) ∧
    algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) *
          (∏ i ∈ s, (X - Polynomial.C (c i))) - derivative (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2) /
        algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2 =
      -∑ i ∈ s, 1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (c i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hE, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact poly_alg_hom_ne_zero_lem_14 (c i) _ _ _ hE h1 h2

end LogDeriv

end

end aux_sym_8266.V.WeierstrassPolyNs4

namespace aux_sym_8266.V.WeierstrassPolyNs4

open Polynomial

noncomputable section

section h_step_48229

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [DecidableEq aux_sym_1797]

theorem aux_lem_24202 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    (auxDef_8330 l C).Finite :=
  (Set.toFinite (C : Set (aux_sym_7379 l).toAffine.Point)).sdiff

theorem aux_lem_198 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    aux_sym_61 l C = (aux_lem_24202 l C).toFinset.card + 1 := by
  unfold aux_sym_61
  rw [← Set.ncard_eq_toFinset_card _ (aux_lem_24202 l C),
    Set.ncard_sdiff_singleton_add_one C.zero_mem (Set.toFinite _)]
  exact Nat.card_coe_set_eq _

theorem aux_lem_31454 (l : aux_sym_1797) : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) =
    RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) l) := by
  simp [f, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem poly_alg_hom_lem_19 (l : aux_sym_1797) : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (f l)) =
    3 * RatFunc.X ^ 2 - 2 * (1 + algebraMap aux_sym_1797 (RatFunc aux_sym_1797) l) * RatFunc.X +
      algebraMap aux_sym_1797 (RatFunc aux_sym_1797) l := by
  simp [f, derivative_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  ring

theorem eval_eq_lem_71 (l c : aux_sym_1797) : (f l).eval c = c * (c - 1) * (c - l) := by simp [f]

theorem eval_eq_lem_97 (l c : aux_sym_1797) : (derivative (f l)).eval c = 3 * c ^ 2 - 2 * (1 + l) * c + l := by
  simp [f, derivative_mul]; ring

theorem poly_alg_hom_lem_5 (l c : aux_sym_1797) :
    algebraMap aux_sym_1797 (RatFunc aux_sym_1797) ((derivative (f l)).eval c) /
        (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) +
      2 * algebraMap aux_sym_1797 (RatFunc aux_sym_1797) ((f l).eval c) /
        (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) ^ 2 =
    RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c -
      algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (f l)) *
        (1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c)) +
      2 * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) *
        (1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) ^ 2) := by
  have hu := aux_ne_zero_lem_309 c
  rw [aux_lem_31454, poly_alg_hom_lem_19, eval_eq_lem_71, eval_eq_lem_97]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  field_simp
  ring

end h_step_48229

end

end aux_sym_8266.V.WeierstrassPolyNs4

namespace aux_sym_8266.V.WeierstrassPolyNs4

open Polynomial

noncomputable section

theorem aux_ne_zero_lem_457 {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] : (aux_sym_61 l C : RatFunc aux_sym_1797) ≠ 0 := by
  rw [← map_natCast (algebraMap aux_sym_1797 (RatFunc aux_sym_1797))]
  refine (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ?_)
  rw [aux_lem_198 l C]; exact Nat.succ_ne_zero _

end

end aux_sym_8266.V.WeierstrassPolyNs4

namespace aux_sym_8266.V

open Polynomial aux_sym_8266.V.WeierstrassPolyNs4

theorem aux_lem_27196 : algHomDef_158 := by
  intro aux_sym_1797 _ _ _ l C _
  have hfin := aux_lem_24202 l C
  have hn := aux_ne_zero_lem_457 l C
  obtain ⟨hD, hD1, aux_sym_8433⟩ := sum_prod_ne_zero_lem hfin.toFinset (fun T => aux_sym_10735 T)
  have h_step_30864 : aux_sym_10647 l C = ∏ T ∈ hfin.toFinset, (X - Polynomial.C (aux_sym_10735 T)) :=
    finprod_mem_eq_finite_toFinset_prod _ hfin
  have h_step_2458 : aux_sym_2064 l C = (1 / (aux_sym_61 l C : RatFunc aux_sym_1797)) *
      ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) := by
    rw [← hD1, aux_sym_2064, h_step_30864]
    field_simp
  have h_step_25572 : polyAlgHomDef (aux_sym_2064 l C) = (1 / (aux_sym_61 l C : RatFunc aux_sym_1797)) *
      -∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) ^ 2 := by
    rw [← aux_sym_8433]
    have e : aux_sym_2064 l C = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797)
        (Polynomial.C (1 / (aux_sym_61 l C : aux_sym_1797)) * derivative (∏ T ∈ hfin.toFinset, (X - Polynomial.C (aux_sym_10735 T)))) /
        algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (∏ T ∈ hfin.toFinset, (X - Polynomial.C (aux_sym_10735 T))) := by
      rw [aux_sym_2064, h_step_30864, map_mul, RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
      field_simp
    rw [e, of_poly_lem_40 _ _ hD]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, map_sub, map_pow,
      RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
    field_simp
  have hsum : ∑ᶠ T ∈ auxDef_8330 l C,
      (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) ((derivative (f l)).eval (aux_sym_10735 T)) /
          (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) +
        2 * algebraMap aux_sym_1797 (RatFunc aux_sym_1797) ((f l).eval (aux_sym_10735 T)) /
          (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) ^ 2) =
      (hfin.toFinset.card : RatFunc aux_sym_1797) * RatFunc.X -
        algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (∑ T ∈ hfin.toFinset, aux_sym_10735 T) -
        algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (f l)) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) +
        2 * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [poly_alg_hom_lem_5, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, map_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hsx : aux_sym_10903 l C = ∑ T ∈ hfin.toFinset, aux_sym_10735 T := finsum_mem_eq_finite_toFinset_sum _ hfin
  unfold aux_sym_1849 aux_sym_3073 M p
  rw [hsum, h_step_25572, h_step_2458, hsx]
  have hcard : (aux_sym_61 l C : RatFunc aux_sym_1797) = (hfin.toFinset.card : RatFunc aux_sym_1797) + 1 := by
    rw [aux_lem_198 l C]; push_cast; ring
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) = A
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) ^ 2 = B
  simp only [map_div₀, map_sub, map_natCast]
  rw [hcard] at hn ⊢
  field_simp
  ring

end aux_sym_8266.V

namespace aux_sym_8266.V.WeierstrassPolyNs4

open Polynomial WeierstrassCurve.Affine

noncomputable section

section h_step_23664

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [DecidableEq aux_sym_1797] {L : Type} [Field L] [Algebra aux_sym_1797 L] [DecidableEq L]

theorem aux_eq_lem_13247 (l : aux_sym_1797) {x y : aux_sym_1797} (h : (aux_sym_7379 l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + aux_decl_67 l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [aux_sym_7379] at e
  linear_combination e

theorem alg_hom_eq_lem_103 (l : aux_sym_1797) {x y : L} (h : ((aux_sym_7379 l).toAffine⁄L).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap aux_sym_1797 L (aux_decl_67 l) * x ^ 2 + algebraMap aux_sym_1797 L l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [aux_sym_7379] at e
  linear_combination e

theorem alg_hom_eval_ne_zero_lem (l : aux_sym_1797) (S : ((aux_sym_7379 l).toAffine⁄L).Point) (T : (aux_sym_7379 l).toAffine.Point)
    (hS0 : S ≠ 0) (aux_sym_4786 : T ≠ 0) (h1 : S ≠ aux_sym_10091 l L T) (h2 : S ≠ aux_sym_10091 l L (-T)) :
    aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T) ≠ 0 ∧
    aux_sym_10735 (S + aux_sym_10091 l L T) + aux_sym_10735 (S + aux_sym_10091 l L (-T)) =
      2 * algebraMap aux_sym_1797 L (aux_sym_10735 T) +
        2 * algebraMap aux_sym_1797 L ((derivative (f l)).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) +
        4 * algebraMap aux_sym_1797 L ((f l).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 2 ∧
    aux_sym_3429 (S + aux_sym_10091 l L T) + aux_sym_3429 (S + aux_sym_10091 l L (-T)) =
      2 * aux_sym_3429 S * (-(algebraMap aux_sym_1797 L ((derivative (f l)).eval (aux_sym_10735 T)) /
          (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 2) -
        4 * algebraMap aux_sym_1797 L ((f l).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 3) := by
  rcases S with _ | ⟨aux_sym_4665, aux_sym_6838, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨aux_sym_1703, aux_sym_10145, hT⟩
  · exact absurd rfl aux_sym_4786
  obtain ⟨hT', hbc⟩ : ∃ h', aux_sym_10091 l L (.some aux_sym_1703 aux_sym_10145 hT) =
      .some (W' := (aux_sym_7379 l).toAffine⁄L) (algebraMap aux_sym_1797 L aux_sym_1703) (algebraMap aux_sym_1797 L aux_sym_10145) h' := ⟨_, rfl⟩
  have hx : aux_sym_4665 ≠ algebraMap aux_sym_1797 L aux_sym_1703 := by
    intro hx
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT')).mp hx with h | h
    · exact h1 (h.trans hbc.symm)
    · exact h2 (by rw [map_neg, hbc]; exact h)
  have hs : aux_sym_4665 - algebraMap aux_sym_1797 L aux_sym_1703 ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨hT'', h_step_26190⟩ : ∃ h', aux_sym_10091 l L (-(.some aux_sym_1703 aux_sym_10145 hT)) =
      .some (W' := (aux_sym_7379 l).toAffine⁄L) (algebraMap aux_sym_1797 L aux_sym_1703)
        (algebraMap aux_sym_1797 L ((aux_sym_7379 l).toAffine.negY aux_sym_1703 aux_sym_10145)) h' := ⟨_, rfl⟩
  rw [hbc, h_step_26190, Point.add_some (fun h => hx h.1), Point.add_some (fun h => hx h.1)]
  have aux_sym_5370 := alg_hom_eq_lem_103 l hS
  have eT := congrArg (algebraMap aux_sym_1797 L) (aux_eq_lem_13247 l hT)
  simp only [map_add, map_mul, map_pow] at eT
  have hneg : algebraMap aux_sym_1797 L ((aux_sym_7379 l).toAffine.negY aux_sym_1703 aux_sym_10145) = -algebraMap aux_sym_1797 L aux_sym_10145 := by simp [aux_sym_7379]
  simp only [aux_sym_10735, aux_sym_3429, addY, negAddY, addX, negY, slope_of_X_ne hx, hneg, eval_eq_lem_71, eval_eq_lem_97]
  simp only [aux_sym_7379, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.baseChange, map_zero, zero_mul, add_zero, sub_zero, neg_sub, neg_zero]
  have hA : algebraMap aux_sym_1797 L (aux_decl_67 l) = -(1 + algebraMap aux_sym_1797 L l) := by simp [aux_decl_67]
  rw [hA] at aux_sym_5370 eT
  simp only [hA, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  refine ⟨hs, ?_, ?_⟩
  · field_simp
    linear_combination 2 * aux_sym_5370 + 2 * eT
  · field_simp
    linear_combination (-2 * aux_sym_6838) * aux_sym_5370 + (-6 * aux_sym_6838) * eT

end h_step_23664

end

end aux_sym_8266.V.WeierstrassPolyNs4

namespace aux_sym_8266.V.WeierstrassPolyNs4

open Polynomial WeierstrassCurve.Affine

noncomputable section

section AuxNs786

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [DecidableEq aux_sym_1797]

theorem of_ring_hom_lem_233 {L : Type} [Field L] (φ : aux_sym_1797 →+* L) (a : L) :
    AuxNs4076 φ a (RatFunc.X : RatFunc aux_sym_1797) a 1 :=
  ⟨X, 1, by simp, by simp [RatFunc.algebraMap_X], by simp, by simp⟩

theorem alg_hom_of_ring_hom_lem {L : Type} [Field L] (φ : aux_sym_1797 →+* L) (a : L) (c d e : aux_sym_1797) (h : a - φ c ≠ 0) :
    AuxNs4076 φ a
      (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) d / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) +
        2 * algebraMap aux_sym_1797 (RatFunc aux_sym_1797) e / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) ^ 2)
      (φ d / (a - φ c) + 2 * φ e / (a - φ c) ^ 2)
      (-(φ d / (a - φ c) ^ 2) - 4 * φ e / (a - φ c) ^ 3) := by
  have hu := aux_ne_zero_lem_309 c
  refine ⟨Polynomial.C d * (X - Polynomial.C c) + Polynomial.C e + Polynomial.C e,
    (X - Polynomial.C c) ^ 2, by rw [eval₂_pow]; simpa using pow_ne_zero 2 h, ?_, ?_, ?_⟩
  · have e1 : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (X - Polynomial.C c) =
        RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have e2 : ∀ t : aux_sym_1797, algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (Polynomial.C t) = algebraMap aux_sym_1797 (RatFunc aux_sym_1797) t := by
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

theorem aux_iff_lem_1988 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (T : (aux_sym_7379 l).toAffine.Point) : T ∈ (aux_lem_24202 l C).toFinset ↔ T ∈ C ∧ T ≠ 0 := by
  simp [auxDef_8330]

theorem sum_eq_lem_305 {M : Type*} [AddCommMonoid M] (l : aux_sym_1797)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (g : (aux_sym_7379 l).toAffine.Point → M) :
    ∑ T ∈ (aux_lem_24202 l C).toFinset, g (-T) = ∑ T ∈ (aux_lem_24202 l C).toFinset, g T := by
  apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
  · intro T hT
    rw [aux_iff_lem_1988] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T hT
    rw [aux_iff_lem_1988] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T _; simp
  · intro T _; simp
  · intro T _; rfl

theorem aux_sym_2613 (l : aux_sym_1797) (T : (aux_sym_7379 l).toAffine.Point) : aux_sym_10735 (-T) = aux_sym_10735 T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem aux_eq_lem_2264 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) :
    (C : Set (aux_sym_7379 l).toAffine.Point) = insert 0 (auxDef_8330 l C) := by
  rw [auxDef_8330, Set.insert_sdiff_singleton, Set.insert_eq_of_mem C.zero_mem]

theorem sum_mem_lem_20 {M : Type*} [AddCommMonoid M] (l : aux_sym_1797)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (g : (aux_sym_7379 l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), g T =
      g 0 + ∑ T ∈ (aux_lem_24202 l C).toFinset, g T := by
  rw [aux_eq_lem_2264, finsum_mem_insert _ (by simp [auxDef_8330]) (aux_lem_24202 l C),
    finsum_mem_eq_finite_toFinset_sum _ (aux_lem_24202 l C)]

theorem sum_mem_lem_27 {M : Type*} [AddCommMonoid M] (l : aux_sym_1797)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) (U : (aux_sym_7379 l).toAffine.Point) (hU : U ∈ C)
    (g : (aux_sym_7379 l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), g (U + T) =
      ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), g T := by
  apply finsum_mem_eq_of_bijOn (fun T => U + T)
  · refine ⟨fun T hT => C.add_mem hU hT, fun T _ T' _ h => add_left_cancel h, fun T hT => ?_⟩
    exact ⟨-U + T, C.add_mem (C.neg_mem hU) hT, by simp⟩
  · intro T _; rfl

variable [CharZero aux_sym_1797] {L : Type} [Field L] [Algebra aux_sym_1797 L] [DecidableEq L]

omit [DecidableEq L] in
theorem aux_ne_zero_lem_430 (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [Algebra aux_sym_1797 L] : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap aux_sym_1797 L) 2]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem alg_hom_eval_mem_lem (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (a : L)
    (h : ∀ T ∈ (aux_lem_24202 l C).toFinset, a - algebraMap aux_sym_1797 L (aux_sym_10735 T) ≠ 0) :
    AuxNs4076 (algebraMap aux_sym_1797 L) a (aux_sym_3073 l C)
      (a + ∑ T ∈ (aux_lem_24202 l C).toFinset,
        (algebraMap aux_sym_1797 L ((derivative (f l)).eval (aux_sym_10735 T)) / (a - algebraMap aux_sym_1797 L (aux_sym_10735 T)) +
          2 * algebraMap aux_sym_1797 L ((f l).eval (aux_sym_10735 T)) / (a - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 2))
      (1 + ∑ T ∈ (aux_lem_24202 l C).toFinset,
        (-(algebraMap aux_sym_1797 L ((derivative (f l)).eval (aux_sym_10735 T)) / (a - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 2) -
          4 * algebraMap aux_sym_1797 L ((f l).eval (aux_sym_10735 T)) / (a - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 3)) := by
  unfold aux_sym_3073
  rw [finsum_mem_eq_finite_toFinset_sum _ (aux_lem_24202 l C)]
  exact (of_ring_hom_lem_233 _ a).add (AuxNs4076.aux_sym_39 _ _ _ _ fun T hT => alg_hom_of_ring_hom_lem _ a _ _ _ (h T hT))

theorem aux_sym_4228 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (S : ((aux_sym_7379 l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ aux_sym_10091 l L T) :
    S ≠ 0 ∧ ∀ T ∈ (aux_lem_24202 l C).toFinset,
      aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T) ≠ 0 ∧
      aux_sym_10735 (S + aux_sym_10091 l L T) + aux_sym_10735 (S + aux_sym_10091 l L (-T)) =
        2 * algebraMap aux_sym_1797 L (aux_sym_10735 T) +
          2 * algebraMap aux_sym_1797 L ((derivative (f l)).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) +
          4 * algebraMap aux_sym_1797 L ((f l).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 2 ∧
      aux_sym_3429 (S + aux_sym_10091 l L T) + aux_sym_3429 (S + aux_sym_10091 l L (-T)) =
        2 * aux_sym_3429 S * (-(algebraMap aux_sym_1797 L ((derivative (f l)).eval (aux_sym_10735 T)) /
            (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 2) -
          4 * algebraMap aux_sym_1797 L ((f l).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 3) := by
  have hS0 : S ≠ 0 := by simpa using hSC 0 C.zero_mem
  refine ⟨hS0, fun T hT => ?_⟩
  rw [aux_iff_lem_1988] at hT
  exact alg_hom_eval_ne_zero_lem l S T hS0 hT.2 (hSC T hT.1) (hSC (-T) (C.neg_mem hT.1))

end AuxNs786

end

end aux_sym_8266.V.WeierstrassPolyNs4

namespace aux_sym_8266.V

open Polynomial WeierstrassCurve.Affine aux_sym_8266.V.WeierstrassPolyNs4

theorem aux_lem_3056 : algHomEvalSumDef := by
  intro aux_sym_1797 _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := aux_sym_4228 l C S hSC
  have hrep := alg_hom_eval_mem_lem l C (aux_sym_10735 S) (fun T hT => (key T hT).1)
  rw [hrep.eval_lem_2.1, finsum_mem_eq_finite_toFinset_sum _ (aux_lem_24202 l C)]
  congr 1
  have hr := sum_eq_lem_305 l C (fun T => aux_sym_10735 (S + aux_sym_10091 l L T) - algebraMap aux_sym_1797 L (aux_sym_10735 T))
  simp only [aux_sym_2613] at hr
  have h2 : (2 : L) * ∑ T ∈ (aux_lem_24202 l C).toFinset,
        (aux_sym_10735 (S + aux_sym_10091 l L T) - algebraMap aux_sym_1797 L (aux_sym_10735 T)) =
      2 * ∑ T ∈ (aux_lem_24202 l C).toFinset,
        (algebraMap aux_sym_1797 L ((derivative (f l)).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) +
          2 * algebraMap aux_sym_1797 L ((f l).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 2) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, hx, -⟩ := key T hT
    linear_combination hx
  exact (mul_left_cancel₀ (aux_ne_zero_lem_430 aux_sym_1797) h2).symm

theorem aux_lem_6843 : algHomEvalSumDef_2 := by
  intro aux_sym_1797 _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := aux_sym_4228 l C S hSC
  have hrep := alg_hom_eval_mem_lem l C (aux_sym_10735 S) (fun T hT => (key T hT).1)
  rw [hrep.eval_lem_2.2, sum_mem_lem_20 l C (fun T => aux_sym_3429 (S + aux_sym_10091 l L T))]
  simp only [map_zero, add_zero]
  rw [mul_add, mul_one]
  congr 1
  have hr := sum_eq_lem_305 l C (fun T => aux_sym_3429 (S + aux_sym_10091 l L T))
  have h2 : (2 : L) * ∑ T ∈ (aux_lem_24202 l C).toFinset, aux_sym_3429 (S + aux_sym_10091 l L T) =
      2 * (aux_sym_3429 S * ∑ T ∈ (aux_lem_24202 l C).toFinset,
        (-(algebraMap aux_sym_1797 L ((derivative (f l)).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 2) -
          4 * algebraMap aux_sym_1797 L ((f l).eval (aux_sym_10735 T)) / (aux_sym_10735 S - algebraMap aux_sym_1797 L (aux_sym_10735 T)) ^ 3)) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, -, hy⟩ := key T hT
    linear_combination hy
  exact (mul_left_cancel₀ (aux_ne_zero_lem_430 aux_sym_1797) h2).symm

end aux_sym_8266.V

namespace aux_sym_8266.V.WeierstrassPolyNs4

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] {L : Type} [Field L] [Algebra aux_sym_1797 L]
  [DecidableEq L]

theorem aux_ne_lem_84 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point)
    (S : ((aux_sym_7379 l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ aux_sym_10091 l L T) (U : (aux_sym_7379 l).toAffine.Point)
    (hU : U ∈ C) : ∀ T ∈ C, S + aux_sym_10091 l L U ≠ aux_sym_10091 l L T := by
  intro T hT h
  apply hSC (T - U) (C.sub_mem hT hU)
  rw [map_sub, ← h, add_sub_cancel_right]

theorem alg_hom_eval_mem_lem_2 (l : aux_sym_1797) (h0 : l ≠ 0) (h1 : l ≠ 1)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (S : ((aux_sym_7379 l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ aux_sym_10091 l L T) :
    RatFunc.eval (algebraMap aux_sym_1797 L) (aux_sym_10735 S) (aux_sym_3073 l C) =
      ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), aux_sym_10735 (S + aux_sym_10091 l L T) -
        ∑ T ∈ (aux_lem_24202 l C).toFinset, algebraMap aux_sym_1797 L (aux_sym_10735 T) := by
  rw [aux_sym_8266.V.aux_lem_3056 aux_sym_1797 l h0 h1 C L S hSC, sum_mem_lem_20 l C (fun T => aux_sym_10735 (S + aux_sym_10091 l L T)),
    finsum_mem_eq_finite_toFinset_sum _ (aux_lem_24202 l C), Finset.sum_sub_distrib]
  simp only [map_zero, add_zero]
  ring

end

end aux_sym_8266.V.WeierstrassPolyNs4

namespace aux_sym_8266.V

open Polynomial WeierstrassCurve.Affine aux_sym_8266.V.WeierstrassPolyNs4

theorem aux_lem_2136 : algHomEvalDef := by
  intro aux_sym_1797 _ _ _ l h0 h1 C _ L _ _ _ S hSC U hU
  have h_step_30709 := aux_ne_lem_84 l C S hSC U hU
  have aux_sym_6778 : ∀ {M : Type} [AddCommMonoid M] (g : ((aux_sym_7379 l).toAffine⁄L).Point → M),
      ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), g (S + aux_sym_10091 l L U + aux_sym_10091 l L T) =
        ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), g (S + aux_sym_10091 l L T) := by
    intro M _ g
    have := sum_mem_lem_27 l C U hU (fun T => g (S + aux_sym_10091 l L T))
    simp only [map_add, ← add_assoc] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [alg_hom_eval_mem_lem_2 l h0 h1 C _ h_step_30709, alg_hom_eval_mem_lem_2 l h0 h1 C _ hSC,
      aux_sym_6778 (fun P => aux_sym_10735 P)]
  · rw [aux_lem_6843 aux_sym_1797 l h0 h1 C L _ h_step_30709, aux_lem_6843 aux_sym_1797 l h0 h1 C L _ hSC, aux_sym_6778 (fun P => aux_sym_3429 P)]

end aux_sym_8266.V
