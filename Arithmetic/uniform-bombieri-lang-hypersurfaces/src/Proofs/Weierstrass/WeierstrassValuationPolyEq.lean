import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.Weierstrass.WeierstrassPolyRingHomInjective

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.V.WeierstrassValuationNs2

open Polynomial

noncomputable section

section aux_sym_9507

variable {aux_sym_1797 : Type} [Field aux_sym_1797]

local notation "alg" => algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797)

theorem of_poly_lem_77 (p q : aux_sym_1797[X]) (hq : q ≠ 0) :
    (alg p / alg q).num * q = p * (alg p / alg q).denom := by
  have h := RatFunc.num_div_denom (alg p / alg q)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    (RatFunc.algebraMap_ne_zero hq)] at h
  rw [← map_mul, ← map_mul] at h
  exact IsFractionRing.injective aux_sym_1797[X] (RatFunc aux_sym_1797) h

theorem eq_of_poly_lem_122 (p q : aux_sym_1797[X]) (hq : q ≠ 0) :
    aux_sym_8266.polyAlgHomDef (alg p / alg q) = alg (derivative p * q - p * derivative q) / (alg q) ^ 2 := by
  set z := alg p / alg q
  have h1 := of_poly_lem_77 p q hq
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero _
  unfold aux_sym_8266.polyAlgHomDef
  rw [div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq))]
  simp only [← map_pow, ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h2 - (derivative z.denom * q + z.denom * derivative q) * h1

theorem rep (z : RatFunc aux_sym_1797) : z = alg z.num / alg z.denom := (RatFunc.num_div_denom z).symm

theorem aux_eq_lem_1956 (x y : RatFunc aux_sym_1797) :
    aux_sym_8266.polyAlgHomDef (x + y) = aux_sym_8266.polyAlgHomDef x + aux_sym_8266.polyAlgHomDef y := by
  have hx := RatFunc.denom_ne_zero x
  have hy := RatFunc.denom_ne_zero y
  have e : x + y = alg (x.num * y.denom + y.num * x.denom) / alg (x.denom * y.denom) := by
    conv_lhs => rw [rep x, rep y]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hx) (RatFunc.algebraMap_ne_zero hy)]
    simp only [map_add, map_mul]
    ring
  have ex : aux_sym_8266.polyAlgHomDef x = aux_sym_8266.polyAlgHomDef (alg x.num / alg x.denom) := by rw [← rep x]
  have aux_sym_5223 : aux_sym_8266.polyAlgHomDef y = aux_sym_8266.polyAlgHomDef (alg y.num / alg y.denom) := by rw [← rep y]
  rw [e, ex, aux_sym_5223, eq_of_poly_lem_122 _ _ hx, eq_of_poly_lem_122 _ _ hy, eq_of_poly_lem_122 _ _ (mul_ne_zero hx hy)]
  have hx' := RatFunc.algebraMap_ne_zero hx
  have hy' := RatFunc.algebraMap_ne_zero hy
  simp only [derivative_mul, derivative_add, map_add, map_mul, map_sub]
  field_simp
  ring

theorem aux_eq_zero_lem_1908 : aux_sym_8266.polyAlgHomDef (0 : RatFunc aux_sym_1797) = 0 := by
  simp [aux_sym_8266.polyAlgHomDef]

def auxDef_2324 : RatFunc aux_sym_1797 →+ RatFunc aux_sym_1797 where
  toFun := aux_sym_8266.polyAlgHomDef
  map_zero' := aux_eq_zero_lem_1908
  map_add' := aux_eq_lem_1956

theorem eval_eq_of_poly_ring_hom_lem_10 {L : Type} [Field L] (φ : aux_sym_1797 →+* L) (s : L) (r : RatFunc aux_sym_1797) (p q : aux_sym_1797[X])
    (hr : r * alg q = alg p) (hs : q.eval₂ φ s ≠ 0) :
    RatFunc.eval φ s r = p.eval₂ φ s / q.eval₂ φ s := by
  have hq : q ≠ 0 := by rintro rfl; simp at hs
  have hr' : r = alg p / alg q := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq)]; exact hr
  have hdvd : r.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, hr'⟩
  have hds : r.denom.eval₂ φ s ≠ 0 := fun h0 =>
    hs (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ s hdvd h0)
  have h1 : r.num * q = p * r.denom := by rw [hr']; exact of_poly_lem_77 p q hq
  unfold RatFunc.eval
  rw [div_eq_div_iff hds hs, ← eval₂_mul, ← eval₂_mul, h1]

end aux_sym_9507

section AuxNs4167

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797]

local notation "alg" => algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797)
local notation "w820176" => algebraMap aux_sym_1797 (RatFunc aux_sym_1797)

variable (l : aux_sym_1797) (C : AddSubgroup (aux_sym_8266.aux_sym_7379 l).toAffine.Point) [Finite C]

theorem aux_sym_2132 : (aux_sym_8266.auxDef_8330 l C).Finite := (Set.toFinite (C : Set (aux_sym_8266.aux_sym_7379 l).toAffine.Point)).sdiff

def AuxNs54 : Finset (aux_sym_8266.aux_sym_7379 l).toAffine.Point := (aux_sym_2132 l C).toFinset

theorem aux_iff_lem_1476 {T : (aux_sym_8266.aux_sym_7379 l).toAffine.Point} : T ∈ AuxNs54 l C ↔ T ∈ aux_sym_8266.auxDef_8330 l C := by
  simp [AuxNs54]

theorem aux_sym_496 : aux_sym_8266.aux_sym_10647 l C = ∏ T ∈ AuxNs54 l C, (X - Polynomial.C (aux_sym_8266.aux_sym_10735 T)) := by
  unfold aux_sym_8266.aux_sym_10647 AuxNs54
  exact finprod_mem_eq_finite_toFinset_prod _ (aux_sym_2132 l C)

theorem aux_ne_zero_lem_37 : aux_sym_8266.aux_sym_10647 l C ≠ 0 := by
  rw [aux_sym_496]
  exact Finset.prod_ne_zero_iff.mpr fun T _ => X_sub_C_ne_zero _

theorem eval_prod_eq_of_ring_hom_lem {L : Type} [Field L] (φ : aux_sym_1797 →+* L) (s : L) :
    (aux_sym_8266.aux_sym_10647 l C).eval₂ φ s = ∏ T ∈ AuxNs54 l C, (s - φ (aux_sym_8266.aux_sym_10735 T)) := by
  rw [aux_sym_496, eval₂_finsetProd]
  simp

def term (T : (aux_sym_8266.aux_sym_7379 l).toAffine.Point) : RatFunc aux_sym_1797 :=
  eq_zero_of_intermediate_field_lin_indep_lem_2 ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 (aux_sym_8266.aux_sym_10735 T)) +
    2 * eq_zero_of_intermediate_field_lin_indep_lem_2 ((aux_sym_8266.f l).eval (aux_sym_8266.aux_sym_10735 T)) / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 (aux_sym_8266.aux_sym_10735 T)) ^ 2

theorem aux_eq_lem_4888 : aux_sym_8266.V.aux_sym_3073 l C = RatFunc.X + ∑ T ∈ AuxNs54 l C, term l T := by
  unfold aux_sym_8266.V.aux_sym_3073 AuxNs54
  rw [finsum_mem_eq_finite_toFinset_sum _ (aux_sym_2132 l C)]
  rfl

theorem poly_eq_lem_89 (c : aux_sym_1797) : RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 c = alg (X - Polynomial.C c) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem aux_ne_zero_lem_309 (c : aux_sym_1797) : RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 c ≠ 0 := by
  rw [poly_eq_lem_89]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)

theorem aux_lem_32618 (a b c : aux_sym_1797) :
    aux_sym_8266.polyAlgHomDef (eq_zero_of_intermediate_field_lin_indep_lem_2 a / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 c) + 2 * eq_zero_of_intermediate_field_lin_indep_lem_2 b / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 c) ^ 2) =
      -(eq_zero_of_intermediate_field_lin_indep_lem_2 a / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 c) ^ 2 + 4 * eq_zero_of_intermediate_field_lin_indep_lem_2 b / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 c) ^ 3) := by
  have hq : (X - Polynomial.C c) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h0 : RatFunc.X - RatFunc.C c ≠ 0 := by
    have := aux_ne_zero_lem_309 (aux_sym_1797 := aux_sym_1797) c; simpa using this
  have e : eq_zero_of_intermediate_field_lin_indep_lem_2 a / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 c) + 2 * eq_zero_of_intermediate_field_lin_indep_lem_2 b / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 c) ^ 2 =
      alg (Polynomial.C a * (X - Polynomial.C c) + 2 * Polynomial.C b) /
        alg ((X - Polynomial.C c) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    field_simp
  rw [e, eq_of_poly_lem_122 _ _ hq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_pow, derivative_ofNat, map_zero, map_one, map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  field_simp
  ring

theorem eval_sum_eq_lem_10 : aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_3073 l C) = 1 - ∑ T ∈ AuxNs54 l C,
    (eq_zero_of_intermediate_field_lin_indep_lem_2 ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 (aux_sym_8266.aux_sym_10735 T)) ^ 2 +
      4 * eq_zero_of_intermediate_field_lin_indep_lem_2 ((aux_sym_8266.f l).eval (aux_sym_8266.aux_sym_10735 T)) / (RatFunc.X - eq_zero_of_intermediate_field_lin_indep_lem_2 (aux_sym_8266.aux_sym_10735 T)) ^ 3) := by
  have h := map_sum (auxDef_2324 (aux_sym_1797 := aux_sym_1797)) (term l) (AuxNs54 l C)
  have hX : aux_sym_8266.polyAlgHomDef (RatFunc.X : RatFunc aux_sym_1797) = 1 := by
    rw [← RatFunc.algebraMap_X, aux_sym_8266.poly_alg_hom_eq_lem_9]; simp
  rw [aux_eq_lem_4888, aux_eq_lem_1956, hX]
  change 1 + auxDef_2324 (∑ T ∈ AuxNs54 l C, term l T) = _
  rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  exact aux_lem_32618 _ _ _

theorem poly_eq_lem_138 : ∃ N : aux_sym_1797[X], aux_sym_8266.V.aux_sym_3073 l C * alg (aux_sym_8266.aux_sym_10647 l C ^ 2) = alg N := by
  rw [aux_eq_lem_4888, add_mul]
  have hsum : ∃ p : aux_sym_1797[X], (∑ T ∈ AuxNs54 l C, term l T) * alg (aux_sym_8266.aux_sym_10647 l C ^ 2) = alg p := by
    refine Finset.sum_induction _ (fun r => ∃ p : aux_sym_1797[X], r * alg (aux_sym_8266.aux_sym_10647 l C ^ 2) = alg p)
      ?_ ?_ ?_
    · rintro r1 r2 ⟨p1, h1⟩ ⟨p2, h2⟩
      exact ⟨p1 + p2, by rw [add_mul, h1, h2, map_add]⟩
    · exact ⟨0, by simp⟩
    · intro T hT
      obtain ⟨q, hq⟩ : (X - Polynomial.C (aux_sym_8266.aux_sym_10735 T)) ∣ aux_sym_8266.aux_sym_10647 l C := by
        rw [aux_sym_496]; exact Finset.dvd_prod_of_mem _ hT
      refine ⟨Polynomial.C ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) * (X - Polynomial.C (aux_sym_8266.aux_sym_10735 T)) * q ^ 2
        + 2 * Polynomial.C ((aux_sym_8266.f l).eval (aux_sym_8266.aux_sym_10735 T)) * q ^ 2, ?_⟩
      have h0 : RatFunc.X - RatFunc.C (aux_sym_8266.aux_sym_10735 T) ≠ 0 := by
        have := aux_ne_zero_lem_309 (aux_sym_1797 := aux_sym_1797) (aux_sym_8266.aux_sym_10735 T); simpa using this
      rw [hq, term]
      simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      field_simp
  obtain ⟨p, hp⟩ := hsum
  refine ⟨X * aux_sym_8266.aux_sym_10647 l C ^ 2 + p, ?_⟩
  rw [hp, map_add, map_mul, RatFunc.algebraMap_X]

def aux_sym_4644 : RatFunc aux_sym_1797 :=
  alg (aux_sym_8266.f l) * aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_3073 l C) ^ 2 - aeval (aux_sym_8266.V.aux_sym_3073 l C) (aux_sym_8266.g l C)

theorem eval_eq_of_ring_hom_lem_3 {L : Type} [Field L] (φ : aux_sym_1797 →+* L) (z : L) :
    (aux_sym_8266.g l C).eval₂ φ z = z ^ 3 + φ (aux_sym_8266.aux_decl_67 l) * z ^ 2 + φ (l - 5 * aux_sym_8266.aux_decl_162 l C) * z +
      φ (-4 * aux_sym_8266.aux_decl_67 l * aux_sym_8266.aux_decl_162 l C - 7 * aux_sym_8266.aux_decl_177 l C) := by
  simp [aux_sym_8266.g]

theorem aeval_eq_lem_89 (z : RatFunc aux_sym_1797) :
    aeval z (aux_sym_8266.g l C) = z ^ 3 + eq_zero_of_intermediate_field_lin_indep_lem_2 (aux_sym_8266.aux_decl_67 l) * z ^ 2 + eq_zero_of_intermediate_field_lin_indep_lem_2 (l - 5 * aux_sym_8266.aux_decl_162 l C) * z +
      eq_zero_of_intermediate_field_lin_indep_lem_2 (-4 * aux_sym_8266.aux_decl_67 l * aux_sym_8266.aux_decl_162 l C - 7 * aux_sym_8266.aux_decl_177 l C) := by
  simp [aux_sym_8266.g]

def polyDef_172 (N E : aux_sym_1797[X]) : aux_sym_1797[X] := derivative N * E - N * derivative E

def polyDef_68 (N E : aux_sym_1797[X]) : aux_sym_1797[X] :=
  aux_sym_8266.f l * polyDef_172 N E ^ 2 -
    (N ^ 3 + Polynomial.C (aux_sym_8266.aux_decl_67 l) * N ^ 2 * E + Polynomial.C (l - 5 * aux_sym_8266.aux_decl_162 l C) * N * E ^ 2 +
      Polynomial.C (-4 * aux_sym_8266.aux_decl_67 l * aux_sym_8266.aux_decl_162 l C - 7 * aux_sym_8266.aux_decl_177 l C) * E ^ 3) * E

theorem aux_lem_184 : ∃ N : aux_sym_1797[X],
    aux_sym_8266.V.aux_sym_3073 l C * alg (aux_sym_8266.aux_sym_10647 l C ^ 2) = alg N ∧
    aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_3073 l C) * alg ((aux_sym_8266.aux_sym_10647 l C ^ 2) ^ 2) = alg (polyDef_172 N (aux_sym_8266.aux_sym_10647 l C ^ 2)) ∧
    aux_sym_4644 l C * alg ((aux_sym_8266.aux_sym_10647 l C ^ 2) ^ 4) = alg (polyDef_68 l C N (aux_sym_8266.aux_sym_10647 l C ^ 2)) := by
  obtain ⟨N, hN⟩ := poly_eq_lem_138 l C
  have h_step_4308 : aux_sym_8266.aux_sym_10647 l C ^ 2 ≠ 0 := pow_ne_zero _ (aux_ne_zero_lem_37 l C)
  generalize aux_sym_8266.aux_sym_10647 l C ^ 2 = E at hN h_step_4308 ⊢
  have h_step_44856 : alg E ≠ 0 := RatFunc.algebraMap_ne_zero h_step_4308
  have hX : aux_sym_8266.V.aux_sym_3073 l C = alg N / alg E := by rw [eq_div_iff h_step_44856]; exact hN
  have h_step_37235 : aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_3073 l C) = alg (polyDef_172 N E) / (alg E) ^ 2 := by
    rw [hX, eq_of_poly_lem_122 _ _ h_step_4308]; rfl
  refine ⟨N, hN, ?_, ?_⟩
  · rw [h_step_37235, (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797)).map_pow]; field_simp
  · rw [aux_sym_4644, aeval_eq_lem_89, h_step_37235, hX, polyDef_68]
    simp only [RingHom.map_pow, RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
    field_simp

theorem eval_eq_of_ring_hom_lem {L : Type} [Field L] (φ : aux_sym_1797 →+* L) (s : L) (hs : (aux_sym_8266.aux_sym_10647 l C).eval₂ φ s ≠ 0) :
    RatFunc.eval φ s (aux_sym_4644 l C) = (aux_sym_8266.f l).eval₂ φ s * (RatFunc.eval φ s (aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_3073 l C))) ^ 2 -
      (aux_sym_8266.g l C).eval₂ φ (RatFunc.eval φ s (aux_sym_8266.V.aux_sym_3073 l C)) := by
  obtain ⟨N, hN, hN2, hA⟩ := aux_lem_184 l C
  have hE : (aux_sym_8266.aux_sym_10647 l C ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hs
  have aux_sym_2947 : ((aux_sym_8266.aux_sym_10647 l C ^ 2) ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  have aux_sym_4384 : ((aux_sym_8266.aux_sym_10647 l C ^ 2) ^ 4).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  rw [eval_eq_of_poly_ring_hom_lem_10 φ s _ _ _ hN hE, eval_eq_of_poly_ring_hom_lem_10 φ s _ _ _ hN2 aux_sym_2947, eval_eq_of_poly_ring_hom_lem_10 φ s _ _ _ hA aux_sym_4384, eval_eq_of_ring_hom_lem_3]
  generalize aux_sym_8266.aux_sym_10647 l C ^ 2 = E at hE aux_sym_2947 aux_sym_4384 ⊢
  simp only [polyDef_68, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C] at aux_sym_2947 aux_sym_4384 ⊢
  field_simp

end AuxNs4167


section Val

variable {aux_sym_1797 : Type} [Field aux_sym_1797] {L : Type} [Field L] [Algebra aux_sym_1797 L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap aux_sym_1797 L

theorem aux_le_lem_2094 (hw : ∀ c : aux_sym_1797, c ≠ 0 → w (am c) = 1) (c : aux_sym_1797) : w (am c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem mul_lt_one' {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem aux_sym_4440 (hw : ∀ c : aux_sym_1797, c ≠ 0 → w (am c) = 1) (p : aux_sym_1797[X]) {a : L} (ha : w a ≤ 1) :
    w (p.eval₂ am a) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (aux_le_lem_2094 w hw _) (pow_le_one' ha i)

theorem aux_sym_3635 (hw : ∀ c : aux_sym_1797, c ≠ 0 → w (am c) = 1) (p : aux_sym_1797[X]) {a b : L} (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hab : w (a - b) < 1) : w (p.eval₂ am a - p.eval₂ am b) < 1 := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_one' (aux_le_lem_2094 w hw _) (mul_lt_one' ?_ hab)
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

theorem aux_lt_lem_94 {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0) : 1 < w ε⁻¹ := by
  by_contra h
  rw [not_lt] at h
  have : w ε⁻¹ * w ε < 1 := mul_lt_one' h hε
  rw [← map_mul, inv_mul_cancel₀ hε0, map_one] at this
  exact lt_irrefl _ this

theorem aux_sym_1741 (hw : ∀ c : aux_sym_1797, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    (p : aux_sym_1797[X]) (hp : p ≠ 0) : 1 ≤ w (p.eval₂ am ε⁻¹) := by
  let _ : Invertible ε⁻¹ := invertibleOfNonzero (inv_ne_zero hε0)
  have h1 := eval₂_reverse_mul_pow am ε⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h1
  have hlc : w (am p.leadingCoeff) = 1 := hw _ (leadingCoeff_ne_zero.mpr hp)
  have h2 : w (p.reverse.eval₂ am ε) = 1 := by
    have hd := aux_sym_3635 w hw p.reverse (a := ε) (b := 0) hε.le (by simp) (by simpa using hε)
    rw [eval₂_at_zero, coeff_zero_reverse] at hd
    rw [Valuation.map_eq_of_sub_lt w (by rw [hlc]; exact hd), hlc]
  rw [← h1, map_mul, h2, one_mul, map_pow]
  exact one_le_pow₀ (aux_lt_lem_94 w hε hε0).le

theorem aux_lem_16876 {M : Type} [Field M] (ι : RatFunc aux_sym_1797 →+* M) :
    ∃ V : ValuationSubring M, (∀ c : aux_sym_1797, c ≠ 0 → V.valuation (ι (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c)) = 1) ∧
      V.valuation (ι RatFunc.X) < 1 := by
  classical
  set v0 := (Polynomial.idealX aux_sym_1797).valuation (RatFunc aux_sym_1797) with aux_sym_10642
  set aux_sym_7579 := v0.valuationSubring
  have hmem : ∀ p : aux_sym_1797[X], algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p ∈ aux_sym_7579 := fun p => by
    rw [Valuation.mem_valuationSubring_iff]
    exact (Polynomial.idealX aux_sym_1797).valuation_le_one p
  have hX : v0 RatFunc.X < 1 := by
    rw [← RatFunc.algebraMap_X, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let aux_sym_10732 : aux_sym_7579 →+* M := ι.comp aux_sym_7579.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing aux_sym_10732
  refine ⟨V, fun c hc => ?_, ?_⟩
  · have h1 : ∀ c : aux_sym_1797, V.valuation (ι (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c)) ≤ 1 := fun c => by
      rw [ValuationSubring.valuation_le_one_iff]
      have := hV ⟨_, hmem (Polynomial.C c)⟩
      simpa [aux_sym_10732, RatFunc.algebraMap_C] using this
    have h2 := h1 c⁻¹
    have h3 : V.valuation (ι (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c)) *
        V.valuation (ι (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
    by_contra aux_sym_8036
    have : V.valuation (ι (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c)) < 1 := lt_of_le_of_ne (h1 c) aux_sym_8036
    have h4 := mul_lt_one' h2 this
    rw [mul_comm, h3] at h4
    exact lt_irrefl _ h4
  · have hXm : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) Polynomial.X ∈ aux_sym_7579 := hmem _
    set x0 : aux_sym_7579 := ⟨_, hXm⟩
    have h_step_13830 : ¬ IsUnit x0 := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : (RatFunc.X : RatFunc aux_sym_1797) * (b : RatFunc aux_sym_1797) = 1 := by
        have := congrArg Subtype.val hb; simpa [x0, RatFunc.algebraMap_X] using this
      have hbv : v0 b ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp b.2
      have h5 := mul_lt_one' hbv hX
      rw [mul_comm, ← map_mul, hb', map_one] at h5
      exact lt_irrefl _ h5
    have h_step_27217 : ¬ IsUnit (aux_sym_10732.codRestrict V.toSubring hV x0) := fun h => h_step_13830 (hloc.map_nonunit _ h)
    have aux_sym_10106 := (V.valuation_lt_one_iff (aux_sym_10732.codRestrict V.toSubring hV x0)).mp h_step_27217
    simpa [aux_sym_10732, x0, RatFunc.algebraMap_X] using aux_sym_10106

end Val

section h_step_4921

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] {L : Type} [Field L] [Algebra aux_sym_1797 L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap aux_sym_1797 L

theorem aux_lem_14564 (hw : ∀ c : aux_sym_1797, c ≠ 0 → w (am c) = 1) (c : aux_sym_1797) : am c ∈ w.integer :=
  aux_le_lem_2094 w hw c

theorem aux_eq_lem_7182 {ε c : L} (hε0 : ε ≠ 0) (hc : 1 - c * ε ≠ 0) :
    (ε⁻¹ - c)⁻¹ = ε * (1 - c * ε)⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm c ε] at hc
  field_simp

theorem aux_sym_2509 {ε c : L} (hε : w ε < 1) (hc : w c ≤ 1) : w (1 - c * ε) = 1 :=
  Valuation.map_one_sub_of_lt w (by rw [map_mul]; exact mul_lt_one' hc hε)

theorem aux_lt_lem_1077 (hw : ∀ c : aux_sym_1797, c ≠ 0 → w (am c) = 1) (l : aux_sym_1797) {ε : L} (hε : w ε < 1)
    (hε0 : ε ≠ 0) {c d η aux_sym_6377 : L} (hc : w c ≤ 1) (hd : w d ≤ 1)
    (hη : η ^ 2 = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l)) (aux_sym_5488 : d ^ 2 = c * (c - 1) * (c - am l))
    (hxp : aux_sym_6377 = ((η - d) / (ε⁻¹ - c)) ^ 2 - am (aux_sym_8266.aux_decl_67 l) - ε⁻¹ - c) : w (aux_sym_6377 - c) < 1 := by
  have hu1 := aux_sym_2509 w hε hc
  have hu0 : 1 - c * ε ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set t := (ε⁻¹ - c)⁻¹ with ht
  have hs0 : ε⁻¹ - c ≠ 0 := by
    intro h; apply hu0
    have h' : c = ε⁻¹ := by linear_combination -h
    rw [h', inv_mul_cancel₀ hε0, sub_self]
  have aux_sym_1270 : (ε⁻¹ - c) * t = 1 := mul_inv_cancel₀ hs0
  have htv : w t < 1 := by
    rw [ht, aux_eq_lem_7182 hε0 hu0, map_mul, map_inv₀, hu1, inv_one, mul_one]; exact hε
  have hl : w (am l) ≤ 1 := aux_le_lem_2094 w hw l
  have aux_sym_2090 : am (aux_sym_8266.aux_decl_67 l) = -(1 + am l) := by simp [aux_sym_8266.aux_decl_67]
  set A' := 3 * c ^ 2 - 2 * (1 + am l) * c + am l
  set B' := c * (c - 1) * (c - am l)
  have hA' : w A' ≤ 1 := by
    have : A' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have hB' : w B' ≤ 1 := by
    have : B' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have key : aux_sym_6377 - c = A' * t + 2 * B' * t ^ 2 - 2 * d * (η * t ^ 2) := by
    rw [hxp, div_eq_mul_inv, ← ht, aux_sym_2090]
    linear_combination t ^ 2 * hη + t ^ 2 * aux_sym_5488 +
      ((ε⁻¹ - c) * ((ε⁻¹ - c) * t + 1) + (3 * c - (1 + am l)) * ((ε⁻¹ - c) * t + 1) + A' * t) * aux_sym_1270
  have hsq : (η * t ^ 2) ^ 2 = t + (3 * c - (1 + am l)) * t ^ 2 + A' * t ^ 3 + B' * t ^ 4 := by
    rw [mul_pow, hη]
    linear_combination (t * (((ε⁻¹ - c) * t) ^ 2 + (ε⁻¹ - c) * t + 1) +
      (3 * c - (1 + am l)) * t ^ 2 * ((ε⁻¹ - c) * t + 1) + A' * t ^ 3) * aux_sym_1270
  have aux_sym_4050 : w (t ^ 2) < 1 := by rw [pow_two, map_mul]; exact mul_lt_one' htv.le htv
  have aux_sym_393 : w (t ^ 3) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' aux_sym_4050.le htv
  have aux_sym_4785 : w (t ^ 4) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' aux_sym_393.le htv
  have h_step_24286 : w (η * t ^ 2) < 1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 1 ≤ w ((η * t ^ 2) ^ 2) := by rw [map_pow]; exact one_le_pow₀ h
    have h2 : w ((η * t ^ 2) ^ 2) < 1 := by
      rw [hsq]
      refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w htv ?_) ?_) ?_
      · rw [map_mul]; exact mul_lt_one' (by
          have : 3 * c - (1 + am l) ∈ w.integer := by
            apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.one_mem, ofNat_mem]
          exact this) aux_sym_4050
      · rw [map_mul]; exact mul_lt_one' hA' aux_sym_393
      · rw [map_mul]; exact mul_lt_one' hB' aux_sym_4785
    exact absurd h1 (not_le.mpr h2)
  have h2B : w (2 * B') ≤ 1 := by
    have : 2 * B' ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hB'
    exact this
  have h_step_38452 : w (2 * d) ≤ 1 := by
    have : 2 * d ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hd
    exact this
  rw [key]
  refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (Valuation.map_add_lt w ?_ ?_) ?_)
  · rw [map_mul]; exact mul_lt_one' hA' htv
  · rw [map_mul]; exact mul_lt_one' h2B aux_sym_4050
  · rw [map_mul]; exact mul_lt_one' h_step_38452 h_step_24286

end h_step_4921

theorem aux_eq_lem_16207 {L : Type} [Field L] (e T1 aux_sym_1183 r1 r2 lL : L) (he : e ≠ 0) :
    e⁻¹ * (e⁻¹ - 1) * (e⁻¹ - lL) * (1 - (T1 * e ^ 2 + 2 * aux_sym_1183 * e ^ 3 + e ^ 4 * r2)) ^ 2 -
      ((e⁻¹ * (1 + T1 * e ^ 2 + aux_sym_1183 * e ^ 3 + e ^ 4 * r1)) ^ 3 +
        -(1 + lL) * (e⁻¹ * (1 + T1 * e ^ 2 + aux_sym_1183 * e ^ 3 + e ^ 4 * r1)) ^ 2 +
        (lL - 5 * T1) * (e⁻¹ * (1 + T1 * e ^ 2 + aux_sym_1183 * e ^ 3 + e ^ 4 * r1)) +
        (-4 * -(1 + lL) * T1 - 7 * aux_sym_1183)) = e * (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * aux_sym_1183 + r2 * e) + 2 * (1 + lL) * (aux_sym_1183 + r1 * e) -
        2 * lL * (T1 + 2 * aux_sym_1183 * e + r2 * e ^ 2) +
        (T1 + 2 * aux_sym_1183 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + aux_sym_1183 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + aux_sym_1183 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + aux_sym_1183 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + aux_sym_1183 * e + r1 * e ^ 2)) := by
  field_simp
  ring

theorem mem_of_subring_lem_7 {L : Type} [Field L] (S : Subring L) {e T1 aux_sym_1183 r1 r2 lL : L} (he : e ∈ S) (h1 : T1 ∈ S)
    (h2 : aux_sym_1183 ∈ S) (hr1 : r1 ∈ S) (aux_sym_4352 : r2 ∈ S) (hl : lL ∈ S) : (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * aux_sym_1183 + r2 * e) + 2 * (1 + lL) * (aux_sym_1183 + r1 * e) -
        2 * lL * (T1 + 2 * aux_sym_1183 * e + r2 * e ^ 2) +
        (T1 + 2 * aux_sym_1183 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + aux_sym_1183 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + aux_sym_1183 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + aux_sym_1183 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + aux_sym_1183 * e + r1 * e ^ 2)) ∈ S := by
  have aux_sym_6544 : (2 : L) ∈ S := ofNat_mem S 2
  have aux_sym_1186 : (3 : L) ∈ S := ofNat_mem S 3
  have aux_sym_9878 : (5 : L) ∈ S := ofNat_mem S 5
  have hp : T1 + aux_sym_1183 * e + r1 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem h2 he)) (S.mul_mem hr1 (S.pow_mem he 2))
  have hq : T1 + 2 * aux_sym_1183 * e + r2 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem (S.mul_mem aux_sym_6544 h2) he)) (S.mul_mem aux_sym_4352 (S.pow_mem he 2))
  have aux_sym_2961 : 1 + lL ∈ S := S.add_mem S.one_mem hl
  generalize T1 + aux_sym_1183 * e + r1 * e ^ 2 = p at hp ⊢
  generalize T1 + 2 * aux_sym_1183 * e + r2 * e ^ 2 = q at hq ⊢
  generalize 1 + lL = m at aux_sym_2961 ⊢
  apply_rules (maxDepth := 100) [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
    Subring.one_mem, Subring.neg_mem]

section h_step_37979

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] {L : Type} [Field L] [Algebra aux_sym_1797 L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap aux_sym_1797 L

variable (l : aux_sym_1797) (C : AddSubgroup (aux_sym_8266.aux_sym_7379 l).toAffine.Point) [Finite C]

theorem eval_sum_eq_lem_13 : ∑ T ∈ AuxNs54 l C, am ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) = am (aux_sym_8266.aux_decl_162 l C) := by
  rw [aux_sym_8266.aux_decl_162, finsum_mem_eq_finite_toFinset_sum _ (aux_sym_2132 l C), map_sum]; rfl

theorem eval_sum_eq_lem_14 : ∑ T ∈ AuxNs54 l C, (am (aux_sym_8266.aux_sym_10735 T) * am ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) +
    2 * am ((aux_sym_8266.f l).eval (aux_sym_8266.aux_sym_10735 T))) = am (aux_sym_8266.aux_decl_177 l C) := by
  rw [aux_sym_8266.aux_decl_177, finsum_mem_eq_finite_toFinset_sum _ (aux_sym_2132 l C), map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem eval_lt_of_sum_lem (hw : ∀ c : aux_sym_1797, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    {h_step_52834 h_step_16650 : L}
    (hX : h_step_52834 = ε⁻¹ + ∑ T ∈ AuxNs54 l C, (am ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) / (ε⁻¹ - am (aux_sym_8266.aux_sym_10735 T)) +
      2 * am ((aux_sym_8266.f l).eval (aux_sym_8266.aux_sym_10735 T)) / (ε⁻¹ - am (aux_sym_8266.aux_sym_10735 T)) ^ 2))
    (h_step_37235 : h_step_16650 = 1 - ∑ T ∈ AuxNs54 l C, (am ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) / (ε⁻¹ - am (aux_sym_8266.aux_sym_10735 T)) ^ 2 +
      4 * am ((aux_sym_8266.f l).eval (aux_sym_8266.aux_sym_10735 T)) / (ε⁻¹ - am (aux_sym_8266.aux_sym_10735 T)) ^ 3)) :
    w ((aux_sym_8266.f l).eval₂ am ε⁻¹ * h_step_16650 ^ 2 - (aux_sym_8266.g l C).eval₂ am h_step_52834) < 1 := by
  set A : (aux_sym_8266.aux_sym_7379 l).toAffine.Point → L := fun T => am ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) with hA
  set B : (aux_sym_8266.aux_sym_7379 l).toAffine.Point → L := fun T => am ((aux_sym_8266.f l).eval (aux_sym_8266.aux_sym_10735 T)) with hB
  set c : (aux_sym_8266.aux_sym_7379 l).toAffine.Point → L := fun T => am (aux_sym_8266.aux_sym_10735 T) with hc
  set u : (aux_sym_8266.aux_sym_7379 l).toAffine.Point → L := fun T => (1 - c T * ε)⁻¹ with hu
  have h_step_51065 : ∀ T, c T ∈ w.integer := fun T => aux_lem_14564 w hw _
  have hAI : ∀ T, A T ∈ w.integer := fun T => aux_lem_14564 w hw _
  have hBI : ∀ T, B T ∈ w.integer := fun T => aux_lem_14564 w hw _
  have hu1 : ∀ T, w (1 - c T * ε) = 1 := fun T => aux_sym_2509 w hε (h_step_51065 T)
  have hu0 : ∀ T, 1 - c T * ε ≠ 0 := fun T h => by
    have := hu1 T; rw [h, map_zero] at this; exact zero_ne_one this
  have h_step_22072 : ∀ T, u T * (1 - c T * ε) = 1 := fun T => inv_mul_cancel₀ (hu0 T)
  have h_step_31596 : ∀ T, u T ∈ w.integer := fun T => by
    show w (u T) ≤ 1
    rw [hu, map_inv₀, hu1, inv_one]
  have hinv : ∀ T, (ε⁻¹ - c T)⁻¹ = ε * u T := fun T => aux_eq_lem_7182 hε0 (hu0 T)
  set r : (aux_sym_8266.aux_sym_7379 l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T + 2 * B T * c T * u T * (1 + u T) with hr
  set q : (aux_sym_8266.aux_sym_7379 l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T * (u T + 2) + 4 * B T * c T * u T * (u T ^ 2 + u T + 1) with hq
  have aux_sym_653 : ∀ T, ε * (A T / (ε⁻¹ - c T) + 2 * B T / (ε⁻¹ - c T) ^ 2) =
      A T * ε ^ 2 + (c T * A T + 2 * B T) * ε ^ 3 + ε ^ 4 * r T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (1 + c T * ε) + 2 * B T * ε ^ 3 * (u T + 1)) * h_step_22072 T
  have aux_sym_8597 : ∀ T, A T / (ε⁻¹ - c T) ^ 2 + 4 * B T / (ε⁻¹ - c T) ^ 3 =
      A T * ε ^ 2 + (2 * (c T * A T + 2 * B T)) * ε ^ 3 + ε ^ 4 * q T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (u T * (1 + c T * ε) + 1 + 2 * c T * ε) +
      4 * B T * ε ^ 3 * (u T ^ 2 + u T + 1)) * h_step_22072 T
  set h_step_16186 := ∑ T ∈ AuxNs54 l C, r T
  set aux_sym_5470 := ∑ T ∈ AuxNs54 l C, q T
  have h_step_36804 : h_step_16186 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show r T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, h_step_51065, h_step_31596]
  have h_step_18911 : aux_sym_5470 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show q T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, h_step_51065, h_step_31596]
  have e1 : ∑ T ∈ AuxNs54 l C, A T = am (aux_sym_8266.aux_decl_162 l C) := eval_sum_eq_lem_13 l C
  have e2 : ∑ T ∈ AuxNs54 l C, (c T * A T + 2 * B T) = am (aux_sym_8266.aux_decl_177 l C) := eval_sum_eq_lem_14 l C
  have h_step_5195 : h_step_52834 = ε⁻¹ * (1 + am (aux_sym_8266.aux_decl_162 l C) * ε ^ 2 + am (aux_sym_8266.aux_decl_177 l C) * ε ^ 3 + ε ^ 4 * h_step_16186) := by
    have h1 : ε * h_step_52834 = 1 + am (aux_sym_8266.aux_decl_162 l C) * ε ^ 2 + am (aux_sym_8266.aux_decl_177 l C) * ε ^ 3 + ε ^ 4 * h_step_16186 := by
      rw [hX, mul_add, mul_inv_cancel₀ hε0, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun T _ => aux_sym_653 T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, e1, e2]
      ring
    rw [← h1]; field_simp
  have h_step_10983 : h_step_16650 = 1 - (am (aux_sym_8266.aux_decl_162 l C) * ε ^ 2 + 2 * am (aux_sym_8266.aux_decl_177 l C) * ε ^ 3 + ε ^ 4 * aux_sym_5470) := by
    rw [h_step_37235, Finset.sum_congr rfl fun T _ => aux_sym_8597 T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
  have hf : (aux_sym_8266.f l).eval₂ am ε⁻¹ = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l) := by simp [aux_sym_8266.f]
  have h2 : am (aux_sym_8266.aux_decl_67 l) = -(1 + am l) := by simp [aux_sym_8266.aux_decl_67]
  have h3 : am (l - 5 * aux_sym_8266.aux_decl_162 l C) = am l - 5 * am (aux_sym_8266.aux_decl_162 l C) := by
    simp only [map_sub, map_mul, map_ofNat]
  have h4 : am (-4 * aux_sym_8266.aux_decl_67 l * aux_sym_8266.aux_decl_162 l C - 7 * aux_sym_8266.aux_decl_177 l C) =
      -4 * -(1 + am l) * am (aux_sym_8266.aux_decl_162 l C) - 7 * am (aux_sym_8266.aux_decl_177 l C) := by
    simp only [map_sub, map_mul, map_neg, map_add, map_one, map_ofNat, aux_sym_8266.aux_decl_67]
  rw [eval_eq_of_ring_hom_lem_3, hf, h2, h3, h4, h_step_5195, h_step_10983, aux_eq_lem_16207 _ _ _ _ _ _ hε0, map_mul, mul_comm]
  refine mul_lt_one' ?_ hε
  have aux_sym_9572 : am (aux_sym_8266.aux_decl_162 l C) ∈ w.integer := aux_lem_14564 w hw _
  have aux_sym_10464 : am (aux_sym_8266.aux_decl_177 l C) ∈ w.integer := aux_lem_14564 w hw _
  have h_step_40477 : am l ∈ w.integer := aux_lem_14564 w hw _
  have h_step_20299 : ε ∈ w.integer := hε.le
  generalize am (aux_sym_8266.aux_decl_162 l C) = T1 at aux_sym_9572 ⊢
  generalize am (aux_sym_8266.aux_decl_177 l C) = aux_sym_1183 at aux_sym_10464 ⊢
  generalize am l = lL at h_step_40477 ⊢
  generalize h_step_16186 = r1 at h_step_36804 ⊢
  generalize aux_sym_5470 = r2 at h_step_18911 ⊢
  generalize ε = e at h_step_20299 ⊢
  exact mem_of_subring_lem_7 w.integer h_step_20299 aux_sym_9572 aux_sym_10464 h_step_36804 h_step_18911 h_step_40477

end h_step_37979


section Main

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797]

open WeierstrassCurve WeierstrassCurve.Affine

theorem alg_hom_eq_lem_395 (l : aux_sym_1797) (L : Type) [Field L] [Algebra aux_sym_1797 L] [DecidableEq L] {x y : aux_sym_1797}
    (h : (aux_sym_8266.aux_sym_7379 l).toAffine.Nonsingular x y) :
    ∃ h', aux_sym_8266.V.aux_sym_10091 l L (Point.some x y h) = Point.some (algebraMap aux_sym_1797 L x) (algebraMap aux_sym_1797 L y) h' :=
  ⟨_, rfl⟩

theorem alg_hom_eval_iff_lem (l : aux_sym_1797) {L : Type} [Field L] [Algebra aux_sym_1797 L] (x y : L) :
    ((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).Equation x y ↔ y ^ 2 = (aux_sym_8266.f l).eval₂ (algebraMap aux_sym_1797 L) x := by
  rw [equation_iff]
  simp only [aux_sym_8266.aux_sym_7379, aux_sym_8266.aux_decl_67, aux_sym_8266.f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, map_zero, map_neg, map_add, map_one]
  constructor <;> intro h <;> linear_combination h

theorem aux_eq_zero_lem_1525 (h_step_3996 : aux_sym_8266.V.algHomEvalDef) (l : aux_sym_1797) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1)
    (C : AddSubgroup (aux_sym_8266.aux_sym_7379 l).toAffine.Point) [Finite C] : aux_sym_4644 l C = 0 := by
  classical
  let L := AlgebraicClosure (RatFunc aux_sym_1797)
  obtain ⟨V, hVc, h_step_39105⟩ := aux_lem_16876 (algebraMap (RatFunc aux_sym_1797) L)
  set w := V.valuation
  have hw : ∀ c : aux_sym_1797, c ≠ 0 → w (algebraMap aux_sym_1797 L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply aux_sym_1797 (RatFunc aux_sym_1797) L]; exact hVc c hc
  set ε : L := algebraMap (RatFunc aux_sym_1797) L RatFunc.X with h_step_14735
  have hε : w ε < 1 := h_step_39105
  have hε0 : ε ≠ 0 := by
    rw [h_step_14735]; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have h_step_34234 : 1 < w ε⁻¹ := aux_lt_lem_94 w hε hε0
  have h_step_31287 : ∀ c : aux_sym_1797, ε⁻¹ ≠ algebraMap aux_sym_1797 L c := fun c h => by
    have := aux_le_lem_2094 w hw c; rw [← h] at this; exact absurd h_step_34234 (not_lt.mpr this)
  have hinj : ∀ p : aux_sym_1797[X], p ≠ 0 → p.eval₂ (algebraMap aux_sym_1797 L) ε⁻¹ ≠ 0 := fun p hp h => by
    have := aux_sym_1741 w hw hε hε0 p hp
    rw [h, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  have hφ : nonZeroDivisors aux_sym_1797[X] ≤ (nonZeroDivisors L).comap (Polynomial.aeval ε⁻¹ : aux_sym_1797[X] →ₐ[aux_sym_1797] L) := fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, aeval_def]
    exact hinj p (nonZeroDivisors.ne_zero hp)
  set φ := RatFunc.liftAlgHom (Polynomial.aeval ε⁻¹ : aux_sym_1797[X] →ₐ[aux_sym_1797] L) hφ
  have aux_sym_398 : ∀ r, RatFunc.eval (algebraMap aux_sym_1797 L) ε⁻¹ r = φ r := fun r => by
    rw [RatFunc.liftAlgHom_apply, RatFunc.eval, aeval_def, aeval_def]
  have h_step_13949 : φ RatFunc.X = ε⁻¹ := by rw [← aux_sym_398, RatFunc.eval_X]
  have hφc : ∀ c, φ (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) = algebraMap aux_sym_1797 L c := fun c => φ.commutes c
  have h_step_53184 : RatFunc.eval (algebraMap aux_sym_1797 L) ε⁻¹ (aux_sym_8266.V.aux_sym_3073 l C) = ε⁻¹ + ∑ T ∈ AuxNs54 l C,
      (algebraMap aux_sym_1797 L ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) / (ε⁻¹ - algebraMap aux_sym_1797 L (aux_sym_8266.aux_sym_10735 T)) +
        2 * algebraMap aux_sym_1797 L ((aux_sym_8266.f l).eval (aux_sym_8266.aux_sym_10735 T)) / (ε⁻¹ - algebraMap aux_sym_1797 L (aux_sym_8266.aux_sym_10735 T)) ^ 2) := by
    rw [aux_sym_398, aux_eq_lem_4888, map_add, map_sum, h_step_13949]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [term, map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, h_step_13949, hφc]
  have h_step_37555 : RatFunc.eval (algebraMap aux_sym_1797 L) ε⁻¹ (aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_3073 l C)) = 1 - ∑ T ∈ AuxNs54 l C,
      (algebraMap aux_sym_1797 L ((derivative (aux_sym_8266.f l)).eval (aux_sym_8266.aux_sym_10735 T)) / (ε⁻¹ - algebraMap aux_sym_1797 L (aux_sym_8266.aux_sym_10735 T)) ^ 2 +
        4 * algebraMap aux_sym_1797 L ((aux_sym_8266.f l).eval (aux_sym_8266.aux_sym_10735 T)) / (ε⁻¹ - algebraMap aux_sym_1797 L (aux_sym_8266.aux_sym_10735 T)) ^ 3) := by
    rw [aux_sym_398, eval_sum_eq_lem_10, map_sub, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, h_step_13949, hφc]
  have h_step_14463 : (aux_sym_8266.aux_sym_10647 l C).eval₂ (algebraMap aux_sym_1797 L) ε⁻¹ ≠ 0 := hinj _ (aux_ne_zero_lem_37 l C)
  have hR : w (RatFunc.eval (algebraMap aux_sym_1797 L) ε⁻¹ (aux_sym_4644 l C)) < 1 := by
    rw [eval_eq_of_ring_hom_lem l C _ _ h_step_14463]; exact eval_lt_of_sum_lem w l C hw hε hε0 h_step_53184 h_step_37555
  have h_step_36067 : (2 : L) ≠ 0 := by
    have := (algebraMap aux_sym_1797 L).injective.ne (two_ne_zero (α := aux_sym_1797)); simpa using this
  have h_step_27256 : (aux_sym_8266.f l).eval₂ (algebraMap aux_sym_1797 L) ε⁻¹ =
      ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - algebraMap aux_sym_1797 L l) := by simp [aux_sym_8266.f]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((aux_sym_8266.f l).eval₂ (algebraMap aux_sym_1797 L) ε⁻¹) two_pos
  rw [h_step_27256] at hη
  have h_step_25833 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hη
    rcases mul_eq_zero.mp hη.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h_step_31287 0 (by rw [map_zero]; exact h)
      · exact h_step_31287 1 (by rw [map_one]; exact sub_eq_zero.mp h)
    · exact h_step_31287 l (sub_eq_zero.mp h)
  have hS : ((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).Nonsingular ε⁻¹ η := by
    rw [nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [alg_hom_eval_iff_lem, hη, h_step_27256]
    · simp [aux_sym_8266.aux_sym_7379]
      intro h; apply h_step_25833
      first
        | exact h
        | exact (mul_eq_zero.mp (show (2 : L) * η = 0 by linear_combination h)).resolve_left h_step_36067
  let S : ((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).Point := .some _ _ hS
  have hSC : ∀ T ∈ C, S ≠ aux_sym_8266.V.aux_sym_10091 l L T := by
    intro T _ h
    cases T with
    | zero =>
      have h0 : aux_sym_8266.V.aux_sym_10091 l L Point.zero = 0 := map_zero _
      rw [h0] at h
      have hS0 : (Point.some _ _ hS : ((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).Point) ≠ 0 := fun h' => by cases h'
      exact hS0 h
    | some x y hT =>
      obtain ⟨h', e⟩ := alg_hom_eq_lem_395 l L hT
      rw [e] at h
      simp only [S, Point.some.injEq] at h
      exact h_step_31287 x h.1
  have aux_sym_4384 : (aux_sym_8266.aux_sym_10647 l C ^ 2) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (aux_ne_zero_lem_37 l C))
  have h_step_9268 : (aux_sym_4644 l C).denom ∣ (aux_sym_8266.aux_sym_10647 l C ^ 2) ^ 4 := by
    obtain ⟨N, -, -, hA⟩ := aux_lem_184 l C
    refine (RatFunc.denom_dvd aux_sym_4384).mpr ⟨polyDef_68 l C N (aux_sym_8266.aux_sym_10647 l C ^ 2), ?_⟩
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero aux_sym_4384)]; exact hA
  have hroots : ∀ T ∈ AuxNs54 l C, (aux_sym_4644 l C).num.eval (aux_sym_8266.aux_sym_10735 T) = 0 := by
    intro T hT
    obtain ⟨h_step_45494, aux_sym_4786⟩ := (aux_iff_lem_1476 l C).mp hT
    cases T with
    | zero => exact (aux_sym_4786 rfl).elim
    | some x y h_step_30236 =>
      show (aux_sym_4644 l C).num.eval x = 0
      obtain ⟨hT'', h_step_49804⟩ := alg_hom_eq_lem_395 l L h_step_30236
      have aux_sym_8036 : ε⁻¹ ≠ algebraMap aux_sym_1797 L x := h_step_31287 x
      have aux_sym_1264 : S + aux_sym_8266.V.aux_sym_10091 l L (.some x y h_step_30236) =
          .some _ _ (nonsingular_add hS hT'' (fun h => aux_sym_8036 h.1)) := by
        rw [h_step_49804]; exact Point.add_of_X_ne aux_sym_8036
      have h_step_12235 := (alg_hom_eval_iff_lem l _ _).mp (nonsingular_add hS hT'' (fun h => aux_sym_8036 h.1)).1
      have h_step_14292 : ((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).addX ε⁻¹ (algebraMap aux_sym_1797 L x)
          (((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).slope ε⁻¹ (algebraMap aux_sym_1797 L x) η (algebraMap aux_sym_1797 L y)) =
          ((η - algebraMap aux_sym_1797 L y) / (ε⁻¹ - algebraMap aux_sym_1797 L x)) ^ 2 -
          algebraMap aux_sym_1797 L (aux_sym_8266.aux_decl_67 l) - ε⁻¹ - algebraMap aux_sym_1797 L x := by
        rw [slope_of_X_ne aux_sym_8036]
        simp [aux_sym_8266.aux_sym_7379, WeierstrassCurve.baseChange]
      have aux_sym_5488 : algebraMap aux_sym_1797 L y ^ 2 = algebraMap aux_sym_1797 L x * (algebraMap aux_sym_1797 L x - 1) *
          (algebraMap aux_sym_1797 L x - algebraMap aux_sym_1797 L l) := by
        rw [(alg_hom_eval_iff_lem l _ _).mp hT''.1]; simp [aux_sym_8266.f]
      have hxP : aux_sym_8266.aux_sym_10735 (S + aux_sym_8266.V.aux_sym_10091 l L (.some x y h_step_30236)) = ((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).addX ε⁻¹
          (algebraMap aux_sym_1797 L x)
          (((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).slope ε⁻¹ (algebraMap aux_sym_1797 L x) η (algebraMap aux_sym_1797 L y)) := by
        rw [aux_sym_1264]; rfl
      have h_step_49800 : aux_sym_8266.V.aux_sym_3429 (S + aux_sym_8266.V.aux_sym_10091 l L (.some x y h_step_30236)) = ((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).addY ε⁻¹
          (algebraMap aux_sym_1797 L x) η
          (((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).slope ε⁻¹ (algebraMap aux_sym_1797 L x) η (algebraMap aux_sym_1797 L y)) := by
        rw [aux_sym_1264]; rfl
      set aux_sym_6377 := ((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).addX ε⁻¹ (algebraMap aux_sym_1797 L x)
          (((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).slope ε⁻¹ (algebraMap aux_sym_1797 L x) η (algebraMap aux_sym_1797 L y)) with h_step_43738
      set yp := ((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).addY ε⁻¹ (algebraMap aux_sym_1797 L x) η
          (((aux_sym_8266.aux_sym_7379 l).toAffine⁄L).slope ε⁻¹ (algebraMap aux_sym_1797 L x) η (algebraMap aux_sym_1797 L y)) with h_step_53408
      have h_step_44488 := h_step_12235
      have hxp := h_step_14292
      have h_step_41736 := aux_lt_lem_1077 w hw l hε hε0 (aux_le_lem_2094 w hw x) (aux_le_lem_2094 w hw y) hη aux_sym_5488 hxp
      have h_step_51588 : w aux_sym_6377 ≤ 1 := by
        have : aux_sym_6377 = algebraMap aux_sym_1797 L x + (aux_sym_6377 - algebraMap aux_sym_1797 L x) := by ring
        rw [this]
        exact le_trans (Valuation.map_add w _ _) (max_le (aux_le_lem_2094 w hw x) h_step_41736.le)
      have h_step_39764 : (aux_sym_8266.aux_sym_10647 l C).eval₂ (algebraMap aux_sym_1797 L) aux_sym_6377 ≠ 0 := by
        rw [eval_prod_eq_of_ring_hom_lem, Finset.prod_ne_zero_iff]
        intro T' hT' h0
        obtain ⟨h_step_17780, h_step_21873⟩ := (aux_iff_lem_1476 l C).mp hT'
        cases T' with
        | zero => exact h_step_21873 rfl
        | some x' y' h' =>
          obtain ⟨h'', h_step_9601⟩ := alg_hom_eq_lem_395 l L h'
          have hx' : aux_sym_6377 = algebraMap aux_sym_1797 L x' := sub_eq_zero.mp h0
          have aux_sym_6598 := (Point.X_eq_iff (h₁ := nonsingular_add hS hT'' (fun h => aux_sym_8036 h.1)) (h₂ := h'')).mp hx'
          rw [← aux_sym_1264, ← h_step_9601] at aux_sym_6598
          rcases aux_sym_6598 with h1 | h1
          · apply hSC (Point.some x' y' h' - Point.some x y h_step_30236) (C.sub_mem h_step_17780 h_step_45494)
            rw [map_sub, ← h1]; abel
          · apply hSC (-(Point.some x' y' h') - Point.some x y h_step_30236) (C.sub_mem (C.neg_mem h_step_17780) h_step_45494)
            rw [map_sub, map_neg, ← h1]; abel
      obtain ⟨hv1, aux_sym_3543⟩ := h_step_3996 aux_sym_1797 l h_step_17229 aux_sym_2961 C L S hSC _ h_step_45494
      have hxS : aux_sym_8266.aux_sym_10735 S = ε⁻¹ := rfl
      have hyS : aux_sym_8266.V.aux_sym_3429 S = η := rfl
      rw [hxP, hxS] at hv1
      rw [hxP, h_step_49800, hxS, hyS] at aux_sym_3543
      have hf2 : (aux_sym_8266.f l).eval₂ (algebraMap aux_sym_1797 L) aux_sym_6377 *
          (RatFunc.eval (algebraMap aux_sym_1797 L) aux_sym_6377 (aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_3073 l C))) ^ 2 =
          (aux_sym_8266.f l).eval₂ (algebraMap aux_sym_1797 L) ε⁻¹ *
          (RatFunc.eval (algebraMap aux_sym_1797 L) ε⁻¹ (aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_3073 l C))) ^ 2 := by
        rw [← h_step_44488, h_step_27256, ← hη, ← mul_pow, ← mul_pow, aux_sym_3543]
      have h_step_25895 : RatFunc.eval (algebraMap aux_sym_1797 L) aux_sym_6377 (aux_sym_4644 l C) =
          RatFunc.eval (algebraMap aux_sym_1797 L) ε⁻¹ (aux_sym_4644 l C) := by
        rw [eval_eq_of_ring_hom_lem l C _ _ h_step_39764, eval_eq_of_ring_hom_lem l C _ _ h_step_14463, hv1, hf2]
      have h_step_44868 : (aux_sym_4644 l C).denom.eval₂ (algebraMap aux_sym_1797 L) aux_sym_6377 ≠ 0 := by
        intro h
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ h_step_9268 h
        rw [eval₂_pow, eval₂_pow] at this
        exact h_step_39764 (pow_eq_zero_iff (by norm_num) |>.mp (pow_eq_zero_iff (by norm_num) |>.mp this))
      have h_step_14733 : (aux_sym_4644 l C).num.eval₂ (algebraMap aux_sym_1797 L) aux_sym_6377 =
          RatFunc.eval (algebraMap aux_sym_1797 L) aux_sym_6377 (aux_sym_4644 l C) * (aux_sym_4644 l C).denom.eval₂ (algebraMap aux_sym_1797 L) aux_sym_6377 := by
        unfold RatFunc.eval; rw [div_mul_cancel₀ _ h_step_44868]
      have h_step_3140 : w ((aux_sym_4644 l C).num.eval₂ (algebraMap aux_sym_1797 L) aux_sym_6377) < 1 := by
        rw [h_step_14733, map_mul, h_step_25895, mul_comm]
        exact mul_lt_one' (aux_sym_4440 w hw _ h_step_51588) hR
      have hdiff := aux_sym_3635 w hw (aux_sym_4644 l C).num h_step_51588 (aux_le_lem_2094 w hw x) h_step_41736
      have hwc : w ((aux_sym_4644 l C).num.eval₂ (algebraMap aux_sym_1797 L) (algebraMap aux_sym_1797 L x)) < 1 := by
        have e : (aux_sym_4644 l C).num.eval₂ (algebraMap aux_sym_1797 L) (algebraMap aux_sym_1797 L x) =
            (aux_sym_4644 l C).num.eval₂ (algebraMap aux_sym_1797 L) aux_sym_6377 -
              ((aux_sym_4644 l C).num.eval₂ (algebraMap aux_sym_1797 L) aux_sym_6377 -
                (aux_sym_4644 l C).num.eval₂ (algebraMap aux_sym_1797 L) (algebraMap aux_sym_1797 L x)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h_step_3140 hdiff)
      rw [eval₂_at_apply] at hwc
      by_contra h_step_10306
      rw [hw _ h_step_10306] at hwc
      exact lt_irrefl _ hwc
  have hB0 : (aux_sym_4644 l C).denom = 1 := by
    by_contra aux_sym_8036
    have h_step_16576 := RatFunc.monic_denom (aux_sym_4644 l C)
    have h_step_13830 : ¬ IsUnit (aux_sym_4644 l C).denom := fun hu => aux_sym_8036 (h_step_16576.isUnit_iff.mp hu)
    obtain ⟨q, h_step_42409, h_step_8192⟩ := WfDvdMonoid.exists_irreducible_factor h_step_13830 (RatFunc.denom_ne_zero _)
    have h_step_18534 : q ∣ ∏ T ∈ AuxNs54 l C, (X - Polynomial.C (aux_sym_8266.aux_sym_10735 T)) := by
      have h1 := h_step_8192.trans h_step_9268
      rw [← pow_mul] at h1
      have h2 := h_step_42409.prime.dvd_of_dvd_pow h1
      rwa [aux_sym_496] at h2
    obtain ⟨T, hT, h_step_38262⟩ := (h_step_42409.prime.dvd_finsetProd_iff _).mp h_step_18534
    have h_step_45794 := h_step_42409.associated_of_dvd (irreducible_X_sub_C _) h_step_38262
    have aux_sym_1417 : (X - Polynomial.C (aux_sym_8266.aux_sym_10735 T)) ∣ (aux_sym_4644 l C).denom := h_step_45794.symm.dvd.trans h_step_8192
    rw [dvd_iff_isRoot] at aux_sym_1417
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (aux_sym_4644 l C)
    have h3 := congrArg (Polynomial.eval (aux_sym_8266.aux_sym_10735 T)) huv
    have h_step_52797 : ((aux_sym_4644 l C).denom).eval (aux_sym_8266.aux_sym_10735 T) = 0 := aux_sym_1417
    rw [eval_add, eval_mul, eval_mul, hroots T hT, h_step_52797, eval_one] at h3
    simp at h3
  have h_step_51115 : aux_sym_4644 l C = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (aux_sym_4644 l C).num := by
    conv_lhs => rw [← RatFunc.num_div_denom (aux_sym_4644 l C)]
    rw [hB0, map_one, div_one]
  rw [h_step_51115] at hR ⊢
  rw [RatFunc.eval_algebraMap] at hR
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hR
  by_contra aux_sym_8036
  have := aux_sym_1741 w hw hε hε0 (aux_sym_4644 l C).num (fun h => aux_sym_8036 (by rw [h, map_zero]))
  exact absurd hR (not_lt.mpr this)

end Main

end

end aux_sym_8266.V.WeierstrassValuationNs2

namespace aux_sym_8266.V

open Polynomial aux_sym_8266.V.WeierstrassValuationNs2

theorem aux_lem_24238 : aux_sym_8266.V.polyAlgHomAevalDef_12 := by
  intro aux_sym_1797 _ _ _ l h_step_17229 aux_sym_2961 C _
  exact sub_eq_zero.mp (aux_eq_zero_lem_1525 aux_sym_8266.V.aux_lem_2136 l h_step_17229 aux_sym_2961 C)

theorem aux_lem_986 : aux_sym_8266.V.polyAlgHomAevalDef_6 := by
  intro aux_sym_1797 _ _ _ l h_step_17229 aux_sym_2961 C _
  have hcard : 0 < aux_sym_8266.aux_sym_61 l C := Nat.card_pos
  have hn : (aux_sym_8266.aux_sym_61 l C : aux_sym_1797) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hnR : (aux_sym_8266.aux_sym_61 l C : RatFunc aux_sym_1797) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have h_step_30231 := aux_lem_24238 aux_sym_1797 l h_step_17229 aux_sym_2961 C
  obtain ⟨N, hN⟩ := poly_eq_lem_138 l C
  have h_step_4308 : aux_sym_8266.aux_sym_10647 l C ^ 2 ≠ 0 := pow_ne_zero _ (aux_ne_zero_lem_37 l C)
  generalize aux_sym_8266.aux_sym_10647 l C ^ 2 = E at hN h_step_4308
  have h_step_44856 : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) E ≠ 0 := RatFunc.algebraMap_ne_zero h_step_4308
  have hX : aux_sym_8266.V.aux_sym_3073 l C = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) N / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) E := by
    rw [eq_div_iff h_step_44856]; exact hN
  have hCE : Polynomial.C (aux_sym_8266.aux_sym_61 l C : aux_sym_1797) * E ≠ 0 := mul_ne_zero (C_ne_zero.mpr hn) h_step_4308
  have h_step_22194 : aux_sym_8266.V.aux_sym_1849 l C = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (N + Polynomial.C (aux_sym_8266.aux_decl_67 l / 3) * E) /
      algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (Polynomial.C (aux_sym_8266.aux_sym_61 l C : aux_sym_1797) * E) := by
    rw [aux_sym_8266.V.aux_sym_1849, hX]
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, map_natCast]
    field_simp
  have hd : aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_1849 l C) = aux_sym_8266.polyAlgHomDef (aux_sym_8266.V.aux_sym_3073 l C) / (aux_sym_8266.aux_sym_61 l C : RatFunc aux_sym_1797) := by
    rw [h_step_22194, eq_of_poly_lem_122 _ _ hCE, hX, eq_of_poly_lem_122 _ _ h_step_4308]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_natCast, zero_mul, zero_add,
      mul_zero, add_zero, map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      map_natCast, map_zero]
    field_simp
    ring
  have hgh : aeval (aux_sym_8266.V.aux_sym_1849 l C) (aux_sym_8266.aux_sym_6347 l C) = aeval (aux_sym_8266.V.aux_sym_3073 l C) (aux_sym_8266.g l C) /
      (aux_sym_8266.aux_sym_61 l C : RatFunc aux_sym_1797) ^ 3 := by
    have aux_sym_8385 : (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_8266.aux_sym_61 l C : aux_sym_1797)) * aux_sym_8266.V.aux_sym_1849 l C -
        algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_8266.aux_decl_67 l / 3) = aux_sym_8266.V.aux_sym_3073 l C := by
      rw [aux_sym_8266.V.aux_sym_1849, map_natCast]; field_simp; ring
    rw [aux_sym_8266.aux_sym_6347, aeval_mul, aeval_comp, aeval_C]
    simp only [map_sub, map_mul, aeval_C, aeval_X]
    rw [aux_sym_8385]
    simp only [one_div, map_inv₀, map_pow, map_natCast]
    field_simp
  rw [hd, hgh, div_pow, mul_div_assoc', ← h_step_30231]
  field_simp

end aux_sym_8266.V
