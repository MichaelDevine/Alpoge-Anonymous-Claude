import Mathlib
import Proofs.AbelianHeights.VAbs186
import Proofs.AbelianHeights.AbelianHeightsLogDerivNsLogDerivInjNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.V.AbelianHeightsValNs2

open Polynomial

noncomputable section

section WittSubspaceNs1056

variable {towerBound : Type} [Field towerBound]

local notation "alg" => algebraMap towerBound[X] (RatFunc towerBound)

theorem abelian_heights_eq_lem_708 (p q : towerBound[X]) (hq : q ≠ 0) :
    (alg p / alg q).num * q = p * (alg p / alg q).denom := by
  have h := RatFunc.num_div_denom (alg p / alg q)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    (RatFunc.algebraMap_ne_zero hq)] at h
  rw [← map_mul, ← map_mul] at h
  exact IsFractionRing.injective towerBound[X] (RatFunc towerBound) h

theorem deriv_eq_lem_394 (p q : towerBound[X]) (hq : q ≠ 0) :
    AbelianHeightsNs446.derivDef_24 (alg p / alg q) = alg (derivative p * q - p * derivative q) / (alg q) ^ 2 := by
  set z := alg p / alg q
  have h1 := abelian_heights_eq_lem_708 p q hq
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero _
  unfold AbelianHeightsNs446.derivDef_24
  rw [div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq))]
  simp only [← map_pow, ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h2 - (derivative z.denom * q + z.denom * derivative q) * h1

theorem rep (z : RatFunc towerBound) : z = alg z.num / alg z.denom := (RatFunc.num_div_denom z).symm

theorem abelian_heights_eq_lem_332 (x y : RatFunc towerBound) :
    AbelianHeightsNs446.derivDef_24 (x + y) = AbelianHeightsNs446.derivDef_24 x + AbelianHeightsNs446.derivDef_24 y := by
  have hx := RatFunc.denom_ne_zero x
  have hy := RatFunc.denom_ne_zero y
  have e : x + y = alg (x.num * y.denom + y.num * x.denom) / alg (x.denom * y.denom) := by
    conv_lhs => rw [rep x, rep y]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hx) (RatFunc.algebraMap_ne_zero hy)]
    simp only [map_add, map_mul]
    ring
  have ex : AbelianHeightsNs446.derivDef_24 x = AbelianHeightsNs446.derivDef_24 (alg x.num / alg x.denom) := by rw [← rep x]
  have mvpolyPolyMvpolyDef_202 : AbelianHeightsNs446.derivDef_24 y = AbelianHeightsNs446.derivDef_24 (alg y.num / alg y.denom) := by rw [← rep y]
  rw [e, ex, mvpolyPolyMvpolyDef_202, deriv_eq_lem_394 _ _ hx, deriv_eq_lem_394 _ _ hy, deriv_eq_lem_394 _ _ (mul_ne_zero hx hy)]
  have hx' := RatFunc.algebraMap_ne_zero hx
  have hy' := RatFunc.algebraMap_ne_zero hy
  simp only [derivative_mul, derivative_add, map_add, map_mul, map_sub]
  field_simp
  ring

theorem abelian_heights_eq_zero_lem_218 : AbelianHeightsNs446.derivDef_24 (0 : RatFunc towerBound) = 0 := by
  simp [AbelianHeightsNs446.derivDef_24]

def abelianHeightsDef_162 : RatFunc towerBound →+ RatFunc towerBound where
  toFun := AbelianHeightsNs446.derivDef_24
  map_zero' := abelian_heights_eq_zero_lem_218
  map_add' := abelian_heights_eq_lem_332

theorem abelian_heights_eq_lem_3192 {L : Type} [Field L] (φ : towerBound →+* L) (s : L) (r : RatFunc towerBound) (p q : towerBound[X])
    (hr : r * alg q = alg p) (hs : q.eval₂ φ s ≠ 0) :
    RatFunc.eval φ s r = p.eval₂ φ s / q.eval₂ φ s := by
  have hq : q ≠ 0 := by rintro rfl; simp at hs
  have hr' : r = alg p / alg q := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq)]; exact hr
  have hdvd : r.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, hr'⟩
  have hds : r.denom.eval₂ φ s ≠ 0 := fun h0 =>
    hs (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ s hdvd h0)
  have h1 : r.num * q = p * r.denom := by rw [hr']; exact abelian_heights_eq_lem_708 p q hq
  unfold RatFunc.eval
  rw [div_eq_div_iff hds hs, ← eval₂_mul, ← eval₂_mul, h1]

end WittSubspaceNs1056

section CoreArithmeticNs2436

variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound]

local notation "alg" => algebraMap towerBound[X] (RatFunc towerBound)
local notation "AlgClosureLoc8" => algebraMap towerBound (RatFunc towerBound)

variable (l : towerBound) (C : AddSubgroup (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point) [Finite C]

theorem abelian_heights_eq_lem_562 : (AbelianHeightsNs446.abelianHeightsDef_522 l C).Finite := (Set.toFinite (C : Set (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point)).sdiff

def MatrixLinearNs20 : Finset (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point := (abelian_heights_eq_lem_562 l C).toFinset

theorem poly_prod_iff_lem_4 {T : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point} : T ∈ MatrixLinearNs20 l C ↔ T ∈ AbelianHeightsNs446.abelianHeightsDef_522 l C := by
  simp [MatrixLinearNs20]

theorem poly_prod_ne_zero_lem : AbelianHeightsNs446.CoreArithmeticNs3878 l C = ∏ T ∈ MatrixLinearNs20 l C, (X - Polynomial.C (AbelianHeightsNs446.wittSubspaceDef_1026 T)) := by
  unfold AbelianHeightsNs446.CoreArithmeticNs3878 MatrixLinearNs20
  exact finprod_mem_eq_finite_toFinset_prod _ (abelian_heights_eq_lem_562 l C)

theorem prod_ne_zero_lem : AbelianHeightsNs446.CoreArithmeticNs3878 l C ≠ 0 := by
  rw [poly_prod_ne_zero_lem]
  exact Finset.prod_ne_zero_iff.mpr fun T _ => X_sub_C_ne_zero _

theorem prod_mem_lem_328 {L : Type} [Field L] (φ : towerBound →+* L) (s : L) :
    (AbelianHeightsNs446.CoreArithmeticNs3878 l C).eval₂ φ s = ∏ T ∈ MatrixLinearNs20 l C, (s - φ (AbelianHeightsNs446.wittSubspaceDef_1026 T)) := by
  rw [poly_prod_ne_zero_lem, eval₂_finsetProd]
  simp

def term (T : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point) : RatFunc towerBound :=
  AlgClosureLoc8 ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (RatFunc.X - AlgClosureLoc8 (AbelianHeightsNs446.wittSubspaceDef_1026 T)) +
    2 * AlgClosureLoc8 ((AbelianHeightsNs446.f l).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (RatFunc.X - AlgClosureLoc8 (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ^ 2

theorem poly_sum_mem_lem_2 : AbelianHeightsNs446.V.zmodDef_102 l C = RatFunc.X + ∑ T ∈ MatrixLinearNs20 l C, term l T := by
  unfold AbelianHeightsNs446.V.zmodDef_102 MatrixLinearNs20
  rw [finsum_mem_eq_finite_toFinset_sum _ (abelian_heights_eq_lem_562 l C)]
  rfl

theorem poly_ne_zero_lem_18 (c : towerBound) : RatFunc.X - AlgClosureLoc8 c = alg (X - Polynomial.C c) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem abelian_heights_ne_zero_lem_82 (c : towerBound) : RatFunc.X - AlgClosureLoc8 c ≠ 0 := by
  rw [poly_ne_zero_lem_18]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)

theorem abelian_heights_eq_lem_3168 (a b c : towerBound) :
    AbelianHeightsNs446.derivDef_24 (AlgClosureLoc8 a / (RatFunc.X - AlgClosureLoc8 c) + 2 * AlgClosureLoc8 b / (RatFunc.X - AlgClosureLoc8 c) ^ 2) =
      -(AlgClosureLoc8 a / (RatFunc.X - AlgClosureLoc8 c) ^ 2 + 4 * AlgClosureLoc8 b / (RatFunc.X - AlgClosureLoc8 c) ^ 3) := by
  have hq : (X - Polynomial.C c) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h0 : RatFunc.X - RatFunc.C c ≠ 0 := by
    have := abelian_heights_ne_zero_lem_82 (towerBound := towerBound) c; simpa using this
  have e : AlgClosureLoc8 a / (RatFunc.X - AlgClosureLoc8 c) + 2 * AlgClosureLoc8 b / (RatFunc.X - AlgClosureLoc8 c) ^ 2 =
      alg (Polynomial.C a * (X - Polynomial.C c) + 2 * Polynomial.C b) /
        alg ((X - Polynomial.C c) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    field_simp
  rw [e, deriv_eq_lem_394 _ _ hq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_pow, derivative_ofNat, map_zero, map_one, map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  field_simp
  ring

theorem deriv_sum_mem_lem_12 : AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.zmodDef_102 l C) = 1 - ∑ T ∈ MatrixLinearNs20 l C,
    (AlgClosureLoc8 ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (RatFunc.X - AlgClosureLoc8 (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ^ 2 +
      4 * AlgClosureLoc8 ((AbelianHeightsNs446.f l).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (RatFunc.X - AlgClosureLoc8 (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ^ 3) := by
  have h := map_sum (abelianHeightsDef_162 (towerBound := towerBound)) (term l) (MatrixLinearNs20 l C)
  have hX : AbelianHeightsNs446.derivDef_24 (RatFunc.X : RatFunc towerBound) = 1 := by
    rw [← RatFunc.algebraMap_X, AbelianHeightsNs446.deriv_eq_lem_84]; simp
  rw [poly_sum_mem_lem_2, abelian_heights_eq_lem_332, hX]
  change 1 + abelianHeightsDef_162 (∑ T ∈ MatrixLinearNs20 l C, term l T) = _
  rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  exact abelian_heights_eq_lem_3168 _ _ _

theorem sum_exists_lem_236 : ∃ N : towerBound[X], AbelianHeightsNs446.V.zmodDef_102 l C * alg (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) = alg N := by
  rw [poly_sum_mem_lem_2, add_mul]
  have hsum : ∃ p : towerBound[X], (∑ T ∈ MatrixLinearNs20 l C, term l T) * alg (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) = alg p := by
    refine Finset.sum_induction _ (fun r => ∃ p : towerBound[X], r * alg (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) = alg p)
      ?_ ?_ ?_
    · rintro r1 r2 ⟨p1, h1⟩ ⟨p2, h2⟩
      exact ⟨p1 + p2, by rw [add_mul, h1, h2, map_add]⟩
    · exact ⟨0, by simp⟩
    · intro T hT
      obtain ⟨q, hq⟩ : (X - Polynomial.C (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ∣ AbelianHeightsNs446.CoreArithmeticNs3878 l C := by
        rw [poly_prod_ne_zero_lem]; exact Finset.dvd_prod_of_mem _ hT
      refine ⟨Polynomial.C ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) * (X - Polynomial.C (AbelianHeightsNs446.wittSubspaceDef_1026 T)) * q ^ 2
        + 2 * Polynomial.C ((AbelianHeightsNs446.f l).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) * q ^ 2, ?_⟩
      have h0 : RatFunc.X - RatFunc.C (AbelianHeightsNs446.wittSubspaceDef_1026 T) ≠ 0 := by
        have := abelian_heights_ne_zero_lem_82 (towerBound := towerBound) (AbelianHeightsNs446.wittSubspaceDef_1026 T); simpa using this
      rw [hq, term]
      simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      field_simp
  obtain ⟨p, hp⟩ := hsum
  refine ⟨X * AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2 + p, ?_⟩
  rw [hp, map_add, map_mul, RatFunc.algebraMap_X]

def CombinatoricsGraphNs470 : RatFunc towerBound :=
  alg (AbelianHeightsNs446.f l) * AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.zmodDef_102 l C) ^ 2 - aeval (AbelianHeightsNs446.V.zmodDef_102 l C) (AbelianHeightsNs446.g l C)

theorem abelian_heights_eq_lem_1426 {L : Type} [Field L] (φ : towerBound →+* L) (z : L) :
    (AbelianHeightsNs446.g l C).eval₂ φ z = z ^ 3 + φ (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) * z ^ 2 + φ (l - 5 * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) * z +
      φ (-4 * AbelianHeightsNs446.polynomial_rings_le_lem_2 l * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C - 7 * AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) := by
  simp [AbelianHeightsNs446.g]

theorem abelian_heights_eq_lem_1730 (z : RatFunc towerBound) :
    aeval z (AbelianHeightsNs446.g l C) = z ^ 3 + AlgClosureLoc8 (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) * z ^ 2 + AlgClosureLoc8 (l - 5 * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) * z +
      AlgClosureLoc8 (-4 * AbelianHeightsNs446.polynomial_rings_le_lem_2 l * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C - 7 * AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) := by
  simp [AbelianHeightsNs446.g]

def derivDef_108 (N E : towerBound[X]) : towerBound[X] := derivative N * E - N * derivative E

def IsPolyExistsPred14 (N E : towerBound[X]) : towerBound[X] :=
  AbelianHeightsNs446.f l * derivDef_108 N E ^ 2 -
    (N ^ 3 + Polynomial.C (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) * N ^ 2 * E + Polynomial.C (l - 5 * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) * N * E ^ 2 +
      Polynomial.C (-4 * AbelianHeightsNs446.polynomial_rings_le_lem_2 l * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C - 7 * AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) * E ^ 3) * E

theorem abelian_heights_eq_lem_8 : ∃ N : towerBound[X],
    AbelianHeightsNs446.V.zmodDef_102 l C * alg (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) = alg N ∧
    AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.zmodDef_102 l C) * alg ((AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) ^ 2) = alg (derivDef_108 N (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2)) ∧
    CombinatoricsGraphNs470 l C * alg ((AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) ^ 4) = alg (IsPolyExistsPred14 l C N (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2)) := by
  obtain ⟨N, hN⟩ := sum_exists_lem_236 l C
  have h_step_hyp_4904 : AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2 ≠ 0 := pow_ne_zero _ (prod_ne_zero_lem l C)
  generalize AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2 = E at hN h_step_hyp_4904 ⊢
  have h_ne_zero_hyp_1642 : alg E ≠ 0 := RatFunc.algebraMap_ne_zero h_step_hyp_4904
  have hX : AbelianHeightsNs446.V.zmodDef_102 l C = alg N / alg E := by rw [eq_div_iff h_ne_zero_hyp_1642]; exact hN
  have h_mem_hyp_2866 : AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.zmodDef_102 l C) = alg (derivDef_108 N E) / (alg E) ^ 2 := by
    rw [hX, deriv_eq_lem_394 _ _ h_step_hyp_4904]; rfl
  refine ⟨N, hN, ?_, ?_⟩
  · rw [h_mem_hyp_2866, (algebraMap towerBound[X] (RatFunc towerBound)).map_pow]; field_simp
  · rw [CombinatoricsGraphNs470, abelian_heights_eq_lem_1730, h_mem_hyp_2866, hX, IsPolyExistsPred14]
    simp only [RingHom.map_pow, RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
    field_simp

theorem abelian_heights_eq_lem_612 {L : Type} [Field L] (φ : towerBound →+* L) (s : L) (hs : (AbelianHeightsNs446.CoreArithmeticNs3878 l C).eval₂ φ s ≠ 0) :
    RatFunc.eval φ s (CombinatoricsGraphNs470 l C) = (AbelianHeightsNs446.f l).eval₂ φ s * (RatFunc.eval φ s (AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.zmodDef_102 l C))) ^ 2 -
      (AbelianHeightsNs446.g l C).eval₂ φ (RatFunc.eval φ s (AbelianHeightsNs446.V.zmodDef_102 l C)) := by
  obtain ⟨N, hN, hN2, hA⟩ := abelian_heights_eq_lem_8 l C
  have hE : (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hs
  have val_fld_1674 : ((AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  have val_fld_2596 : ((AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) ^ 4).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  rw [abelian_heights_eq_lem_3192 φ s _ _ _ hN hE, abelian_heights_eq_lem_3192 φ s _ _ _ hN2 val_fld_1674, abelian_heights_eq_lem_3192 φ s _ _ _ hA val_fld_2596, abelian_heights_eq_lem_1426]
  generalize AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2 = E at hE val_fld_1674 val_fld_2596 ⊢
  simp only [IsPolyExistsPred14, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C] at val_fld_1674 val_fld_2596 ⊢
  field_simp

end CoreArithmeticNs2436


section Val

variable {towerBound : Type} [Field towerBound] {L : Type} [Field L] [Algebra towerBound L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap towerBound L

theorem abelian_heights_eq_zero_lem_56 (hw : ∀ c : towerBound, c ≠ 0 → w (am c) = 1) (c : towerBound) : w (am c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem mul_lt_one' {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem core_arithmetic_lt_lem_330 (hw : ∀ c : towerBound, c ≠ 0 → w (am c) = 1) (p : towerBound[X]) {a : L} (ha : w a ≤ 1) :
    w (p.eval₂ am a) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (abelian_heights_eq_zero_lem_56 w hw _) (pow_le_one' ha i)

theorem abelian_heights_lt_lem_46 (hw : ∀ c : towerBound, c ≠ 0 → w (am c) = 1) (p : towerBound[X]) {a b : L} (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hab : w (a - b) < 1) : w (p.eval₂ am a - p.eval₂ am b) < 1 := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_one' (abelian_heights_eq_zero_lem_56 w hw _) (mul_lt_one' ?_ hab)
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

theorem abelian_heights_lt_lem_8 {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0) : 1 < w ε⁻¹ := by
  by_contra h
  rw [not_lt] at h
  have : w ε⁻¹ * w ε < 1 := mul_lt_one' h hε
  rw [← map_mul, inv_mul_cancel₀ hε0, map_one] at this
  exact lt_irrefl _ this

theorem abelian_heights_le_lem_190 (hw : ∀ c : towerBound, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    (p : towerBound[X]) (hp : p ≠ 0) : 1 ≤ w (p.eval₂ am ε⁻¹) := by
  let _ : Invertible ε⁻¹ := invertibleOfNonzero (inv_ne_zero hε0)
  have h1 := eval₂_reverse_mul_pow am ε⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h1
  have hlc : w (am p.leadingCoeff) = 1 := hw _ (leadingCoeff_ne_zero.mpr hp)
  have h2 : w (p.reverse.eval₂ am ε) = 1 := by
    have hd := abelian_heights_lt_lem_46 w hw p.reverse (a := ε) (b := 0) hε.le (by simp) (by simpa using hε)
    rw [eval₂_at_zero, coeff_zero_reverse] at hd
    rw [Valuation.map_eq_of_sub_lt w (by rw [hlc]; exact hd), hlc]
  rw [← h1, map_mul, h2, one_mul, map_pow]
  exact one_le_pow₀ (abelian_heights_lt_lem_8 w hε hε0).le

theorem core_arithmetic_exists_lem_704 {M : Type} [Field M] (ι : RatFunc towerBound →+* M) :
    ∃ V : ValuationSubring M, (∀ c : towerBound, c ≠ 0 → V.valuation (ι (algebraMap towerBound (RatFunc towerBound) c)) = 1) ∧
      V.valuation (ι RatFunc.X) < 1 := by
  classical
  set v0 := (Polynomial.idealX towerBound).valuation (RatFunc towerBound) with abs_sum_le_lem_246
  set MatrixLinearNs1918 := v0.valuationSubring
  have hmem : ∀ p : towerBound[X], algebraMap towerBound[X] (RatFunc towerBound) p ∈ MatrixLinearNs1918 := fun p => by
    rw [Valuation.mem_valuationSubring_iff]
    exact (Polynomial.idealX towerBound).valuation_le_one p
  have hX : v0 RatFunc.X < 1 := by
    rw [← RatFunc.algebraMap_X, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let artinGaloisDef_1580 : MatrixLinearNs1918 →+* M := ι.comp MatrixLinearNs1918.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing artinGaloisDef_1580
  refine ⟨V, fun c hc => ?_, ?_⟩
  · have h1 : ∀ c : towerBound, V.valuation (ι (algebraMap towerBound (RatFunc towerBound) c)) ≤ 1 := fun c => by
      rw [ValuationSubring.valuation_le_one_iff]
      have := hV ⟨_, hmem (Polynomial.C c)⟩
      simpa [artinGaloisDef_1580, RatFunc.algebraMap_C] using this
    have h2 := h1 c⁻¹
    have h3 : V.valuation (ι (algebraMap towerBound (RatFunc towerBound) c)) *
        V.valuation (ι (algebraMap towerBound (RatFunc towerBound) c⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
    by_contra coeff_ne_zero_of_val_lem
    have : V.valuation (ι (algebraMap towerBound (RatFunc towerBound) c)) < 1 := lt_of_le_of_ne (h1 c) coeff_ne_zero_of_val_lem
    have h4 := mul_lt_one' h2 this
    rw [mul_comm, h3] at h4
    exact lt_irrefl _ h4
  · have hXm : algebraMap towerBound[X] (RatFunc towerBound) Polynomial.X ∈ MatrixLinearNs1918 := hmem _
    set x0 : MatrixLinearNs1918 := ⟨_, hXm⟩
    have h_eq_hyp_2426 : ¬ IsUnit x0 := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : (RatFunc.X : RatFunc towerBound) * (b : RatFunc towerBound) = 1 := by
        have := congrArg Subtype.val hb; simpa [x0, RatFunc.algebraMap_X] using this
      have hbv : v0 b ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp b.2
      have h5 := mul_lt_one' hbv hX
      rw [mul_comm, ← map_mul, hb', map_one] at h5
      exact lt_irrefl _ h5
    have h_step_hyp_30832 : ¬ IsUnit (artinGaloisDef_1580.codRestrict V.toSubring hV x0) := fun h => h_eq_hyp_2426 (hloc.map_nonunit _ h)
    have core_arithmetic_eq_lem_23628 := (V.valuation_lt_one_iff (artinGaloisDef_1580.codRestrict V.toSubring hV x0)).mp h_step_hyp_30832
    simpa [artinGaloisDef_1580, x0, RatFunc.algebraMap_X] using core_arithmetic_eq_lem_23628

end Val

section h_step_hyp_5620

variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] {L : Type} [Field L] [Algebra towerBound L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap towerBound L

theorem abelian_heights_ne_zero_lem_178 (hw : ∀ c : towerBound, c ≠ 0 → w (am c) = 1) (c : towerBound) : am c ∈ w.integer :=
  abelian_heights_eq_zero_lem_56 w hw c

theorem abelian_heights_eq_lem_1432 {ε c : L} (hε0 : ε ≠ 0) (hc : 1 - c * ε ≠ 0) :
    (ε⁻¹ - c)⁻¹ = ε * (1 - c * ε)⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm c ε] at hc
  field_simp

theorem abelian_heights_ne_zero_lem_56 {ε c : L} (hε : w ε < 1) (hc : w c ≤ 1) : w (1 - c * ε) = 1 :=
  Valuation.map_one_sub_of_lt w (by rw [map_mul]; exact mul_lt_one' hc hε)

theorem abelian_heights_lt_lem_132 (hw : ∀ c : towerBound, c ≠ 0 → w (am c) = 1) (l : towerBound) {ε : L} (hε : w ε < 1)
    (hε0 : ε ≠ 0) {c d η tensorLiouvilleDef_130 : L} (hc : w c ≤ 1) (hd : w d ≤ 1)
    (hη : η ^ 2 = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l)) (has_deriv_eq_lem_62 : d ^ 2 = c * (c - 1) * (c - am l))
    (hxp : tensorLiouvilleDef_130 = ((η - d) / (ε⁻¹ - c)) ^ 2 - am (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) - ε⁻¹ - c) : w (tensorLiouvilleDef_130 - c) < 1 := by
  have hu1 := abelian_heights_ne_zero_lem_56 w hε hc
  have hu0 : 1 - c * ε ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set t := (ε⁻¹ - c)⁻¹ with ht
  have hs0 : ε⁻¹ - c ≠ 0 := by
    intro h; apply hu0
    have h' : c = ε⁻¹ := by linear_combination -h
    rw [h', inv_mul_cancel₀ hε0, sub_self]
  have primeSpectrumIdealPrimeDef : (ε⁻¹ - c) * t = 1 := mul_inv_cancel₀ hs0
  have htv : w t < 1 := by
    rw [ht, abelian_heights_eq_lem_1432 hε0 hu0, map_mul, map_inv₀, hu1, inv_one, mul_one]; exact hε
  have hl : w (am l) ≤ 1 := abelian_heights_eq_zero_lem_56 w hw l
  have matrix_linear_eq_lem_2406 : am (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = -(1 + am l) := by simp [AbelianHeightsNs446.polynomial_rings_le_lem_2]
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
  have key : tensorLiouvilleDef_130 - c = A' * t + 2 * B' * t ^ 2 - 2 * d * (η * t ^ 2) := by
    rw [hxp, div_eq_mul_inv, ← ht, matrix_linear_eq_lem_2406]
    linear_combination t ^ 2 * hη + t ^ 2 * has_deriv_eq_lem_62 +
      ((ε⁻¹ - c) * ((ε⁻¹ - c) * t + 1) + (3 * c - (1 + am l)) * ((ε⁻¹ - c) * t + 1) + A' * t) * primeSpectrumIdealPrimeDef
  have hsq : (η * t ^ 2) ^ 2 = t + (3 * c - (1 + am l)) * t ^ 2 + A' * t ^ 3 + B' * t ^ 4 := by
    rw [mul_pow, hη]
    linear_combination (t * (((ε⁻¹ - c) * t) ^ 2 + (ε⁻¹ - c) * t + 1) +
      (3 * c - (1 + am l)) * t ^ 2 * ((ε⁻¹ - c) * t + 1) + A' * t ^ 3) * primeSpectrumIdealPrimeDef
  have polynomial_rings_eq_lem_2624 : w (t ^ 2) < 1 := by rw [pow_two, map_mul]; exact mul_lt_one' htv.le htv
  have polynomial_rings_le_lem_24 : w (t ^ 3) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' polynomial_rings_eq_lem_2624.le htv
  have matrix_linear_prop_lem_1010 : w (t ^ 4) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' polynomial_rings_le_lem_24.le htv
  have h_step_hyp_27462 : w (η * t ^ 2) < 1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 1 ≤ w ((η * t ^ 2) ^ 2) := by rw [map_pow]; exact one_le_pow₀ h
    have h2 : w ((η * t ^ 2) ^ 2) < 1 := by
      rw [hsq]
      refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w htv ?_) ?_) ?_
      · rw [map_mul]; exact mul_lt_one' (by
          have : 3 * c - (1 + am l) ∈ w.integer := by
            apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.one_mem, ofNat_mem]
          exact this) polynomial_rings_eq_lem_2624
      · rw [map_mul]; exact mul_lt_one' hA' polynomial_rings_le_lem_24
      · rw [map_mul]; exact mul_lt_one' hB' matrix_linear_prop_lem_1010
    exact absurd h1 (not_le.mpr h2)
  have h2B : w (2 * B') ≤ 1 := by
    have : 2 * B' ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hB'
    exact this
  have h_step_hyp_43548 : w (2 * d) ≤ 1 := by
    have : 2 * d ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hd
    exact this
  rw [key]
  refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (Valuation.map_add_lt w ?_ ?_) ?_)
  · rw [map_mul]; exact mul_lt_one' hA' htv
  · rw [map_mul]; exact mul_lt_one' h2B polynomial_rings_eq_lem_2624
  · rw [map_mul]; exact mul_lt_one' h_step_hyp_43548 h_step_hyp_27462

end h_step_hyp_5620

theorem abelian_heights_eq_lem_3162 {L : Type} [Field L] (e T1 MatrixLinearNs352 r1 r2 lL : L) (he : e ≠ 0) :
    e⁻¹ * (e⁻¹ - 1) * (e⁻¹ - lL) * (1 - (T1 * e ^ 2 + 2 * MatrixLinearNs352 * e ^ 3 + e ^ 4 * r2)) ^ 2 -
      ((e⁻¹ * (1 + T1 * e ^ 2 + MatrixLinearNs352 * e ^ 3 + e ^ 4 * r1)) ^ 3 +
        -(1 + lL) * (e⁻¹ * (1 + T1 * e ^ 2 + MatrixLinearNs352 * e ^ 3 + e ^ 4 * r1)) ^ 2 +
        (lL - 5 * T1) * (e⁻¹ * (1 + T1 * e ^ 2 + MatrixLinearNs352 * e ^ 3 + e ^ 4 * r1)) +
        (-4 * -(1 + lL) * T1 - 7 * MatrixLinearNs352)) = e * (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * MatrixLinearNs352 + r2 * e) + 2 * (1 + lL) * (MatrixLinearNs352 + r1 * e) -
        2 * lL * (T1 + 2 * MatrixLinearNs352 * e + r2 * e ^ 2) +
        (T1 + 2 * MatrixLinearNs352 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + MatrixLinearNs352 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + MatrixLinearNs352 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + MatrixLinearNs352 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + MatrixLinearNs352 * e + r1 * e ^ 2)) := by
  field_simp
  ring

theorem abelian_heights_prop_lem_100 {L : Type} [Field L] (S : Subring L) {e T1 MatrixLinearNs352 r1 r2 lL : L} (he : e ∈ S) (h1 : T1 ∈ S)
    (h2 : MatrixLinearNs352 ∈ S) (hr1 : r1 ∈ S) (norm_le_lem_480 : r2 ∈ S) (hl : lL ∈ S) : (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * MatrixLinearNs352 + r2 * e) + 2 * (1 + lL) * (MatrixLinearNs352 + r1 * e) -
        2 * lL * (T1 + 2 * MatrixLinearNs352 * e + r2 * e ^ 2) +
        (T1 + 2 * MatrixLinearNs352 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + MatrixLinearNs352 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + MatrixLinearNs352 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + MatrixLinearNs352 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + MatrixLinearNs352 * e + r1 * e ^ 2)) ∈ S := by
  have polynomial_rings_not_lem_24 : (2 : L) ∈ S := ofNat_mem S 2
  have convexMeasureDef_106 : (3 : L) ∈ S := ofNat_mem S 3
  have polynomial_rings_le_lem_1756 : (5 : L) ∈ S := ofNat_mem S 5
  have hp : T1 + MatrixLinearNs352 * e + r1 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem h2 he)) (S.mul_mem hr1 (S.pow_mem he 2))
  have hq : T1 + 2 * MatrixLinearNs352 * e + r2 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem (S.mul_mem polynomial_rings_not_lem_24 h2) he)) (S.mul_mem norm_le_lem_480 (S.pow_mem he 2))
  have val_fld_1682 : 1 + lL ∈ S := S.add_mem S.one_mem hl
  generalize T1 + MatrixLinearNs352 * e + r1 * e ^ 2 = p at hp ⊢
  generalize T1 + 2 * MatrixLinearNs352 * e + r2 * e ^ 2 = q at hq ⊢
  generalize 1 + lL = m at val_fld_1682 ⊢
  apply_rules (maxDepth := 100) [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
    Subring.one_mem, Subring.neg_mem]

section h_step_hyp_43000

variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] {L : Type} [Field L] [Algebra towerBound L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap towerBound L

variable (l : towerBound) (C : AddSubgroup (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point) [Finite C]

theorem deriv_sum_mem_lem_14 : ∑ T ∈ MatrixLinearNs20 l C, am ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) = am (AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) := by
  rw [AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem, finsum_mem_eq_finite_toFinset_sum _ (abelian_heights_eq_lem_562 l C), map_sum]; rfl

theorem deriv_sum_mem_lem_16 : ∑ T ∈ MatrixLinearNs20 l C, (am (AbelianHeightsNs446.wittSubspaceDef_1026 T) * am ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) +
    2 * am ((AbelianHeightsNs446.f l).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T))) = am (AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) := by
  rw [AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2, finsum_mem_eq_finite_toFinset_sum _ (abelian_heights_eq_lem_562 l C), map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem abelian_heights_prop_of_deriv_sum_lem (hw : ∀ c : towerBound, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    {h_step_hyp_59704 h_step_hyp_18848 : L}
    (hX : h_step_hyp_59704 = ε⁻¹ + ∑ T ∈ MatrixLinearNs20 l C, (am ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (ε⁻¹ - am (AbelianHeightsNs446.wittSubspaceDef_1026 T)) +
      2 * am ((AbelianHeightsNs446.f l).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (ε⁻¹ - am (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ^ 2))
    (h_mem_hyp_2866 : h_step_hyp_18848 = 1 - ∑ T ∈ MatrixLinearNs20 l C, (am ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (ε⁻¹ - am (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ^ 2 +
      4 * am ((AbelianHeightsNs446.f l).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (ε⁻¹ - am (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ^ 3)) :
    w ((AbelianHeightsNs446.f l).eval₂ am ε⁻¹ * h_step_hyp_18848 ^ 2 - (AbelianHeightsNs446.g l C).eval₂ am h_step_hyp_59704) < 1 := by
  set A : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point → L := fun T => am ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) with hA
  set B : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point → L := fun T => am ((AbelianHeightsNs446.f l).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) with hB
  set c : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point → L := fun T => am (AbelianHeightsNs446.wittSubspaceDef_1026 T) with hc
  set u : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point → L := fun T => (1 - c T * ε)⁻¹ with hu
  have h_mem_hyp_3966 : ∀ T, c T ∈ w.integer := fun T => abelian_heights_ne_zero_lem_178 w hw _
  have hAI : ∀ T, A T ∈ w.integer := fun T => abelian_heights_ne_zero_lem_178 w hw _
  have hBI : ∀ T, B T ∈ w.integer := fun T => abelian_heights_ne_zero_lem_178 w hw _
  have hu1 : ∀ T, w (1 - c T * ε) = 1 := fun T => abelian_heights_ne_zero_lem_56 w hε (h_mem_hyp_3966 T)
  have hu0 : ∀ T, 1 - c T * ε ≠ 0 := fun T h => by
    have := hu1 T; rw [h, map_zero] at this; exact zero_ne_one this
  have h_step_hyp_24928 : ∀ T, u T * (1 - c T * ε) = 1 := fun T => inv_mul_cancel₀ (hu0 T)
  have h_mem_hyp_2442 : ∀ T, u T ∈ w.integer := fun T => by
    show w (u T) ≤ 1
    rw [hu, map_inv₀, hu1, inv_one]
  have hinv : ∀ T, (ε⁻¹ - c T)⁻¹ = ε * u T := fun T => abelian_heights_eq_lem_1432 hε0 (hu0 T)
  set r : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T + 2 * B T * c T * u T * (1 + u T) with hr
  set q : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T * (u T + 2) + 4 * B T * c T * u T * (u T ^ 2 + u T + 1) with hq
  have polynomial_rings_nonempty_lem : ∀ T, ε * (A T / (ε⁻¹ - c T) + 2 * B T / (ε⁻¹ - c T) ^ 2) =
      A T * ε ^ 2 + (c T * A T + 2 * B T) * ε ^ 3 + ε ^ 4 * r T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (1 + c T * ε) + 2 * B T * ε ^ 3 * (u T + 1)) * h_step_hyp_24928 T
  have artin_galois_prop_lem_2418 : ∀ T, A T / (ε⁻¹ - c T) ^ 2 + 4 * B T / (ε⁻¹ - c T) ^ 3 =
      A T * ε ^ 2 + (2 * (c T * A T + 2 * B T)) * ε ^ 3 + ε ^ 4 * q T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (u T * (1 + c T * ε) + 1 + 2 * c T * ε) +
      4 * B T * ε ^ 3 * (u T ^ 2 + u T + 1)) * h_step_hyp_24928 T
  set h_step_hyp_18308 := ∑ T ∈ MatrixLinearNs20 l C, r T
  set matrix_linear_eq_zero_lem_828 := ∑ T ∈ MatrixLinearNs20 l C, q T
  have h_le_hyp_10326 : h_step_hyp_18308 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show r T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, h_mem_hyp_3966, h_mem_hyp_2442]
  have h_le_hyp_5268 : matrix_linear_eq_zero_lem_828 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show q T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, h_mem_hyp_3966, h_mem_hyp_2442]
  have e1 : ∑ T ∈ MatrixLinearNs20 l C, A T = am (AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) := deriv_sum_mem_lem_14 l C
  have e2 : ∑ T ∈ MatrixLinearNs20 l C, (c T * A T + 2 * B T) = am (AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) := deriv_sum_mem_lem_16 l C
  have h_step_hyp_5936 : h_step_hyp_59704 = ε⁻¹ * (1 + am (AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) * ε ^ 2 + am (AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) * ε ^ 3 + ε ^ 4 * h_step_hyp_18308) := by
    have h1 : ε * h_step_hyp_59704 = 1 + am (AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) * ε ^ 2 + am (AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) * ε ^ 3 + ε ^ 4 * h_step_hyp_18308 := by
      rw [hX, mul_add, mul_inv_cancel₀ hε0, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun T _ => polynomial_rings_nonempty_lem T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, e1, e2]
      ring
    rw [← h1]; field_simp
  have h_step_hyp_12448 : h_step_hyp_18848 = 1 - (am (AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) * ε ^ 2 + 2 * am (AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) * ε ^ 3 + ε ^ 4 * matrix_linear_eq_zero_lem_828) := by
    rw [h_mem_hyp_2866, Finset.sum_congr rfl fun T _ => artin_galois_prop_lem_2418 T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
  have hf : (AbelianHeightsNs446.f l).eval₂ am ε⁻¹ = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l) := by simp [AbelianHeightsNs446.f]
  have h2 : am (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = -(1 + am l) := by simp [AbelianHeightsNs446.polynomial_rings_le_lem_2]
  have h3 : am (l - 5 * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) = am l - 5 * am (AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) := by
    simp only [map_sub, map_mul, map_ofNat]
  have h4 : am (-4 * AbelianHeightsNs446.polynomial_rings_le_lem_2 l * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C - 7 * AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) =
      -4 * -(1 + am l) * am (AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) - 7 * am (AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) := by
    simp only [map_sub, map_mul, map_neg, map_add, map_one, map_ofNat, AbelianHeightsNs446.polynomial_rings_le_lem_2]
  rw [abelian_heights_eq_lem_1426, hf, h2, h3, h4, h_step_hyp_5936, h_step_hyp_12448, abelian_heights_eq_lem_3162 _ _ _ _ _ _ hε0, map_mul, mul_comm]
  refine mul_lt_one' ?_ hε
  have val_fld_5822 : am (AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) ∈ w.integer := abelian_heights_ne_zero_lem_178 w hw _
  have val_fld_6406 : am (AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) ∈ w.integer := abelian_heights_ne_zero_lem_178 w hw _
  have h_step_hyp_45838 : am l ∈ w.integer := abelian_heights_ne_zero_lem_178 w hw _
  have h_mem_hyp_1632 : ε ∈ w.integer := hε.le
  generalize am (AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C) = T1 at val_fld_5822 ⊢
  generalize am (AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C) = MatrixLinearNs352 at val_fld_6406 ⊢
  generalize am l = lL at h_step_hyp_45838 ⊢
  generalize h_step_hyp_18308 = r1 at h_le_hyp_10326 ⊢
  generalize matrix_linear_eq_zero_lem_828 = r2 at h_le_hyp_5268 ⊢
  generalize ε = e at h_mem_hyp_1632 ⊢
  exact abelian_heights_prop_lem_100 w.integer h_mem_hyp_1632 val_fld_5822 val_fld_6406 h_le_hyp_10326 h_le_hyp_5268 h_step_hyp_45838

end h_step_hyp_43000


section Main

variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound]

open WeierstrassCurve WeierstrassCurve.Affine

theorem abelian_heights_exists_lem_176 (l : towerBound) (L : Type) [Field L] [Algebra towerBound L] [DecidableEq L] {x y : towerBound}
    (h : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Nonsingular x y) :
    ∃ h', AbelianHeightsNs446.V.complexAnalyticDef_134 l L (Point.some x y h) = Point.some (algebraMap towerBound L x) (algebraMap towerBound L y) h' :=
  ⟨_, rfl⟩

theorem abelian_heights_iff_lem_194 (l : towerBound) {L : Type} [Field L] [Algebra towerBound L] (x y : L) :
    ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).Equation x y ↔ y ^ 2 = (AbelianHeightsNs446.f l).eval₂ (algebraMap towerBound L) x := by
  rw [equation_iff]
  simp only [AbelianHeightsNs446.CoreArithmeticNs2748, AbelianHeightsNs446.polynomial_rings_le_lem_2, AbelianHeightsNs446.f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, map_zero, map_neg, map_add, map_one]
  constructor <;> intro h <;> linear_combination h

theorem abelian_heights_eq_zero_lem_178 (h_step_hyp_4548 : AbelianHeightsNs446.V.IsAbelianHeightsNeZeroPred14) (l : towerBound) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1)
    (C : AddSubgroup (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point) [Finite C] : CombinatoricsGraphNs470 l C = 0 := by
  classical
  let L := AlgebraicClosure (RatFunc towerBound)
  obtain ⟨V, hVc, h_le_hyp_10942⟩ := core_arithmetic_exists_lem_704 (algebraMap (RatFunc towerBound) L)
  set w := V.valuation
  have hw : ∀ c : towerBound, c ≠ 0 → w (algebraMap towerBound L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply towerBound (RatFunc towerBound) L]; exact hVc c hc
  set ε : L := algebraMap (RatFunc towerBound) L RatFunc.X with h_step_hyp_16728
  have hε : w ε < 1 := h_le_hyp_10942
  have hε0 : ε ≠ 0 := by
    rw [h_step_hyp_16728]; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have h_lt_hyp_1402 : 1 < w ε⁻¹ := abelian_heights_lt_lem_8 w hε hε0
  have h_step_hyp_35494 : ∀ c : towerBound, ε⁻¹ ≠ algebraMap towerBound L c := fun c h => by
    have := abelian_heights_eq_zero_lem_56 w hw c; rw [← h] at this; exact absurd h_lt_hyp_1402 (not_lt.mpr this)
  have hinj : ∀ p : towerBound[X], p ≠ 0 → p.eval₂ (algebraMap towerBound L) ε⁻¹ ≠ 0 := fun p hp h => by
    have := abelian_heights_le_lem_190 w hw hε hε0 p hp
    rw [h, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  have hφ : nonZeroDivisors towerBound[X] ≤ (nonZeroDivisors L).comap (Polynomial.aeval ε⁻¹ : towerBound[X] →ₐ[towerBound] L) := fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, aeval_def]
    exact hinj p (nonZeroDivisors.ne_zero hp)
  set φ := RatFunc.liftAlgHom (Polynomial.aeval ε⁻¹ : towerBound[X] →ₐ[towerBound] L) hφ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r, RatFunc.eval (algebraMap towerBound L) ε⁻¹ r = φ r := fun r => by
    rw [RatFunc.liftAlgHom_apply, RatFunc.eval, aeval_def, aeval_def]
  have h_step_hyp_15812 : φ RatFunc.X = ε⁻¹ := by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, RatFunc.eval_X]
  have hφc : ∀ c, φ (algebraMap towerBound (RatFunc towerBound) c) = algebraMap towerBound L c := fun c => φ.commutes c
  have h_step_hyp_60080 : RatFunc.eval (algebraMap towerBound L) ε⁻¹ (AbelianHeightsNs446.V.zmodDef_102 l C) = ε⁻¹ + ∑ T ∈ MatrixLinearNs20 l C,
      (algebraMap towerBound L ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (ε⁻¹ - algebraMap towerBound L (AbelianHeightsNs446.wittSubspaceDef_1026 T)) +
        2 * algebraMap towerBound L ((AbelianHeightsNs446.f l).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (ε⁻¹ - algebraMap towerBound L (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ^ 2) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, poly_sum_mem_lem_2, map_add, map_sum, h_step_hyp_15812]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [term, map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, h_step_hyp_15812, hφc]
  have h_step_hyp_42542 : RatFunc.eval (algebraMap towerBound L) ε⁻¹ (AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.zmodDef_102 l C)) = 1 - ∑ T ∈ MatrixLinearNs20 l C,
      (algebraMap towerBound L ((derivative (AbelianHeightsNs446.f l)).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (ε⁻¹ - algebraMap towerBound L (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ^ 2 +
        4 * algebraMap towerBound L ((AbelianHeightsNs446.f l).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) / (ε⁻¹ - algebraMap towerBound L (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ^ 3) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, deriv_sum_mem_lem_12, map_sub, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, h_step_hyp_15812, hφc]
  have h_ne_zero_hyp_490 : (AbelianHeightsNs446.CoreArithmeticNs3878 l C).eval₂ (algebraMap towerBound L) ε⁻¹ ≠ 0 := hinj _ (prod_ne_zero_lem l C)
  have hR : w (RatFunc.eval (algebraMap towerBound L) ε⁻¹ (CombinatoricsGraphNs470 l C)) < 1 := by
    rw [abelian_heights_eq_lem_612 l C _ _ h_ne_zero_hyp_490]; exact abelian_heights_prop_of_deriv_sum_lem w l C hw hε hε0 h_step_hyp_60080 h_step_hyp_42542
  have h_ne_zero_hyp_1294 : (2 : L) ≠ 0 := by
    have := (algebraMap towerBound L).injective.ne (two_ne_zero (α := towerBound)); simpa using this
  have h_mem_hyp_2098 : (AbelianHeightsNs446.f l).eval₂ (algebraMap towerBound L) ε⁻¹ =
      ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - algebraMap towerBound L l) := by simp [AbelianHeightsNs446.f]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((AbelianHeightsNs446.f l).eval₂ (algebraMap towerBound L) ε⁻¹) two_pos
  rw [h_mem_hyp_2098] at hη
  have h_lt_hyp_1032 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hη
    rcases mul_eq_zero.mp hη.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h_step_hyp_35494 0 (by rw [map_zero]; exact h)
      · exact h_step_hyp_35494 1 (by rw [map_one]; exact sub_eq_zero.mp h)
    · exact h_step_hyp_35494 l (sub_eq_zero.mp h)
  have hS : ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).Nonsingular ε⁻¹ η := by
    rw [nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [abelian_heights_iff_lem_194, hη, h_mem_hyp_2098]
    · simp [AbelianHeightsNs446.CoreArithmeticNs2748]
      intro h; apply h_lt_hyp_1032
      first
        | exact h
        | exact (mul_eq_zero.mp (show (2 : L) * η = 0 by linear_combination h)).resolve_left h_ne_zero_hyp_1294
  let S : ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).Point := .some _ _ hS
  have hSC : ∀ T ∈ C, S ≠ AbelianHeightsNs446.V.complexAnalyticDef_134 l L T := by
    intro T _ h
    cases T with
    | zero =>
      have h0 : AbelianHeightsNs446.V.complexAnalyticDef_134 l L Point.zero = 0 := map_zero _
      rw [h0] at h
      have hS0 : (Point.some _ _ hS : ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).Point) ≠ 0 := fun h' => by cases h'
      exact hS0 h
    | some x y hT =>
      obtain ⟨h', e⟩ := abelian_heights_exists_lem_176 l L hT
      rw [e] at h
      simp only [S, Point.some.injEq] at h
      exact h_step_hyp_35494 x h.1
  have val_fld_2596 : (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (prod_ne_zero_lem l C))
  have h_dvd_hyp_40 : (CombinatoricsGraphNs470 l C).denom ∣ (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2) ^ 4 := by
    obtain ⟨N, -, -, hA⟩ := abelian_heights_eq_lem_8 l C
    refine (RatFunc.denom_dvd val_fld_2596).mpr ⟨IsPolyExistsPred14 l C N (AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2), ?_⟩
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero val_fld_2596)]; exact hA
  have hroots : ∀ T ∈ MatrixLinearNs20 l C, (CombinatoricsGraphNs470 l C).num.eval (AbelianHeightsNs446.wittSubspaceDef_1026 T) = 0 := by
    intro T hT
    obtain ⟨h_lt_hyp_1882, val_fld_2864⟩ := (poly_prod_iff_lem_4 l C).mp hT
    cases T with
    | zero => exact (val_fld_2864 rfl).elim
    | some x y h_eq_hyp_5220 =>
      show (CombinatoricsGraphNs470 l C).num.eval x = 0
      obtain ⟨hT'', h_eq_hyp_8716⟩ := abelian_heights_exists_lem_176 l L h_eq_hyp_5220
      have coeff_ne_zero_of_val_lem : ε⁻¹ ≠ algebraMap towerBound L x := h_step_hyp_35494 x
      have matrix_linear_le_lem_250 : S + AbelianHeightsNs446.V.complexAnalyticDef_134 l L (.some x y h_eq_hyp_5220) =
          .some _ _ (nonsingular_add hS hT'' (fun h => coeff_ne_zero_of_val_lem h.1)) := by
        rw [h_eq_hyp_8716]; exact Point.add_of_X_ne coeff_ne_zero_of_val_lem
      have h_eq_hyp_2146 := (abelian_heights_iff_lem_194 l _ _).mp (nonsingular_add hS hT'' (fun h => coeff_ne_zero_of_val_lem h.1)).1
      have h_step_hyp_16220 : ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).addX ε⁻¹ (algebraMap towerBound L x)
          (((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).slope ε⁻¹ (algebraMap towerBound L x) η (algebraMap towerBound L y)) =
          ((η - algebraMap towerBound L y) / (ε⁻¹ - algebraMap towerBound L x)) ^ 2 -
          algebraMap towerBound L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) - ε⁻¹ - algebraMap towerBound L x := by
        rw [slope_of_X_ne coeff_ne_zero_of_val_lem]
        simp [AbelianHeightsNs446.CoreArithmeticNs2748, WeierstrassCurve.baseChange]
      have has_deriv_eq_lem_62 : algebraMap towerBound L y ^ 2 = algebraMap towerBound L x * (algebraMap towerBound L x - 1) *
          (algebraMap towerBound L x - algebraMap towerBound L l) := by
        rw [(abelian_heights_iff_lem_194 l _ _).mp hT''.1]; simp [AbelianHeightsNs446.f]
      have hxP : AbelianHeightsNs446.wittSubspaceDef_1026 (S + AbelianHeightsNs446.V.complexAnalyticDef_134 l L (.some x y h_eq_hyp_5220)) = ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).addX ε⁻¹
          (algebraMap towerBound L x)
          (((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).slope ε⁻¹ (algebraMap towerBound L x) η (algebraMap towerBound L y)) := by
        rw [matrix_linear_le_lem_250]; rfl
      have h_step_hyp_56252 : AbelianHeightsNs446.V.absDef_186 (S + AbelianHeightsNs446.V.complexAnalyticDef_134 l L (.some x y h_eq_hyp_5220)) = ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).addY ε⁻¹
          (algebraMap towerBound L x) η
          (((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).slope ε⁻¹ (algebraMap towerBound L x) η (algebraMap towerBound L y)) := by
        rw [matrix_linear_le_lem_250]; rfl
      set tensorLiouvilleDef_130 := ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).addX ε⁻¹ (algebraMap towerBound L x)
          (((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).slope ε⁻¹ (algebraMap towerBound L x) η (algebraMap towerBound L y)) with h_step_hyp_49406
      set yp := ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).addY ε⁻¹ (algebraMap towerBound L x) η
          (((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄L).slope ε⁻¹ (algebraMap towerBound L x) η (algebraMap towerBound L y)) with h_step_hyp_60348
      have h_eq_hyp_7744 := h_eq_hyp_2146
      have hxp := h_step_hyp_16220
      have h_step_hyp_47216 := abelian_heights_lt_lem_132 w hw l hε hε0 (abelian_heights_eq_zero_lem_56 w hw x) (abelian_heights_eq_zero_lem_56 w hw y) hη has_deriv_eq_lem_62 hxp
      have h_le_hyp_14264 : w tensorLiouvilleDef_130 ≤ 1 := by
        have : tensorLiouvilleDef_130 = algebraMap towerBound L x + (tensorLiouvilleDef_130 - algebraMap towerBound L x) := by ring
        rw [this]
        exact le_trans (Valuation.map_add w _ _) (max_le (abelian_heights_eq_zero_lem_56 w hw x) h_step_hyp_47216.le)
      have h_ne_zero_hyp_1432 : (AbelianHeightsNs446.CoreArithmeticNs3878 l C).eval₂ (algebraMap towerBound L) tensorLiouvilleDef_130 ≠ 0 := by
        rw [prod_mem_lem_328, Finset.prod_ne_zero_iff]
        intro T' hT' h0
        obtain ⟨h_step_hyp_20096, h_step_hyp_24714⟩ := (poly_prod_iff_lem_4 l C).mp hT'
        cases T' with
        | zero => exact h_step_hyp_24714 rfl
        | some x' y' h' =>
          obtain ⟨h'', h_step_hyp_10932⟩ := abelian_heights_exists_lem_176 l L h'
          have hx' : tensorLiouvilleDef_130 = algebraMap towerBound L x' := sub_eq_zero.mp h0
          have matrix_eq_of_mvpoly_poly_lem_14 := (Point.X_eq_iff (h₁ := nonsingular_add hS hT'' (fun h => coeff_ne_zero_of_val_lem h.1)) (h₂ := h'')).mp hx'
          rw [← matrix_linear_le_lem_250, ← h_step_hyp_10932] at matrix_eq_of_mvpoly_poly_lem_14
          rcases matrix_eq_of_mvpoly_poly_lem_14 with h1 | h1
          · apply hSC (Point.some x' y' h' - Point.some x y h_eq_hyp_5220) (C.sub_mem h_step_hyp_20096 h_lt_hyp_1882)
            rw [map_sub, ← h1]; abel
          · apply hSC (-(Point.some x' y' h') - Point.some x y h_eq_hyp_5220) (C.sub_mem (C.neg_mem h_step_hyp_20096) h_lt_hyp_1882)
            rw [map_sub, map_neg, ← h1]; abel
      obtain ⟨hv1, matrix_linear_eq_lem_4296⟩ := h_step_hyp_4548 towerBound l h_ne_zero_hyp_608 val_fld_1682 C L S hSC _ h_lt_hyp_1882
      have hxS : AbelianHeightsNs446.wittSubspaceDef_1026 S = ε⁻¹ := rfl
      have hyS : AbelianHeightsNs446.V.absDef_186 S = η := rfl
      rw [hxP, hxS] at hv1
      rw [hxP, h_step_hyp_56252, hxS, hyS] at matrix_linear_eq_lem_4296
      have hf2 : (AbelianHeightsNs446.f l).eval₂ (algebraMap towerBound L) tensorLiouvilleDef_130 *
          (RatFunc.eval (algebraMap towerBound L) tensorLiouvilleDef_130 (AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.zmodDef_102 l C))) ^ 2 =
          (AbelianHeightsNs446.f l).eval₂ (algebraMap towerBound L) ε⁻¹ *
          (RatFunc.eval (algebraMap towerBound L) ε⁻¹ (AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.zmodDef_102 l C))) ^ 2 := by
        rw [← h_eq_hyp_7744, h_mem_hyp_2098, ← hη, ← mul_pow, ← mul_pow, matrix_linear_eq_lem_4296]
      have h_step_hyp_29320 : RatFunc.eval (algebraMap towerBound L) tensorLiouvilleDef_130 (CombinatoricsGraphNs470 l C) =
          RatFunc.eval (algebraMap towerBound L) ε⁻¹ (CombinatoricsGraphNs470 l C) := by
        rw [abelian_heights_eq_lem_612 l C _ _ h_ne_zero_hyp_1432, abelian_heights_eq_lem_612 l C _ _ h_ne_zero_hyp_490, hv1, hf2]
      have h_ne_zero_hyp_1644 : (CombinatoricsGraphNs470 l C).denom.eval₂ (algebraMap towerBound L) tensorLiouvilleDef_130 ≠ 0 := by
        intro h
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ h_dvd_hyp_40 h
        rw [eval₂_pow, eval₂_pow] at this
        exact h_ne_zero_hyp_1432 (pow_eq_zero_iff (by norm_num) |>.mp (pow_eq_zero_iff (by norm_num) |>.mp this))
      have h_eq_hyp_2558 : (CombinatoricsGraphNs470 l C).num.eval₂ (algebraMap towerBound L) tensorLiouvilleDef_130 =
          RatFunc.eval (algebraMap towerBound L) tensorLiouvilleDef_130 (CombinatoricsGraphNs470 l C) * (CombinatoricsGraphNs470 l C).denom.eval₂ (algebraMap towerBound L) tensorLiouvilleDef_130 := by
        unfold RatFunc.eval; rw [div_mul_cancel₀ _ h_ne_zero_hyp_1644]
      have h_step_hyp_3576 : w ((CombinatoricsGraphNs470 l C).num.eval₂ (algebraMap towerBound L) tensorLiouvilleDef_130) < 1 := by
        rw [h_eq_hyp_2558, map_mul, h_step_hyp_29320, mul_comm]
        exact mul_lt_one' (core_arithmetic_lt_lem_330 w hw _ h_le_hyp_14264) hR
      have hdiff := abelian_heights_lt_lem_46 w hw (CombinatoricsGraphNs470 l C).num h_le_hyp_14264 (abelian_heights_eq_zero_lem_56 w hw x) h_step_hyp_47216
      have hwc : w ((CombinatoricsGraphNs470 l C).num.eval₂ (algebraMap towerBound L) (algebraMap towerBound L x)) < 1 := by
        have e : (CombinatoricsGraphNs470 l C).num.eval₂ (algebraMap towerBound L) (algebraMap towerBound L x) =
            (CombinatoricsGraphNs470 l C).num.eval₂ (algebraMap towerBound L) tensorLiouvilleDef_130 -
              ((CombinatoricsGraphNs470 l C).num.eval₂ (algebraMap towerBound L) tensorLiouvilleDef_130 -
                (CombinatoricsGraphNs470 l C).num.eval₂ (algebraMap towerBound L) (algebraMap towerBound L x)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h_step_hyp_3576 hdiff)
      rw [eval₂_at_apply] at hwc
      by_contra h_step_hyp_11710
      rw [hw _ h_step_hyp_11710] at hwc
      exact lt_irrefl _ hwc
  have hB0 : (CombinatoricsGraphNs470 l C).denom = 1 := by
    by_contra coeff_ne_zero_of_val_lem
    have h_step_hyp_18768 := RatFunc.monic_denom (CombinatoricsGraphNs470 l C)
    have h_eq_hyp_2426 : ¬ IsUnit (CombinatoricsGraphNs470 l C).denom := fun hu => coeff_ne_zero_of_val_lem (h_step_hyp_18768.isUnit_iff.mp hu)
    obtain ⟨q, h_ideal_mem_hyp_54, h_step_hyp_9328⟩ := WfDvdMonoid.exists_irreducible_factor h_eq_hyp_2426 (RatFunc.denom_ne_zero _)
    have h_prod_mem_hyp_12 : q ∣ ∏ T ∈ MatrixLinearNs20 l C, (X - Polynomial.C (AbelianHeightsNs446.wittSubspaceDef_1026 T)) := by
      have h1 := h_step_hyp_9328.trans h_dvd_hyp_40
      rw [← pow_mul] at h1
      have h2 := h_ideal_mem_hyp_54.prime.dvd_of_dvd_pow h1
      rwa [poly_prod_ne_zero_lem] at h2
    obtain ⟨T, hT, h_step_hyp_43328⟩ := (h_ideal_mem_hyp_54.prime.dvd_finsetProd_iff _).mp h_prod_mem_hyp_12
    have h_eq_hyp_7968 := h_ideal_mem_hyp_54.associated_of_dvd (irreducible_X_sub_C _) h_step_hyp_43328
    have log_height_finrank_eq_zero_of_mvpoly_poly_lem : (X - Polynomial.C (AbelianHeightsNs446.wittSubspaceDef_1026 T)) ∣ (CombinatoricsGraphNs470 l C).denom := h_eq_hyp_7968.symm.dvd.trans h_step_hyp_9328
    rw [dvd_iff_isRoot] at log_height_finrank_eq_zero_of_mvpoly_poly_lem
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (CombinatoricsGraphNs470 l C)
    have h3 := congrArg (Polynomial.eval (AbelianHeightsNs446.wittSubspaceDef_1026 T)) huv
    have h_eq_zero_hyp_152 : ((CombinatoricsGraphNs470 l C).denom).eval (AbelianHeightsNs446.wittSubspaceDef_1026 T) = 0 := log_height_finrank_eq_zero_of_mvpoly_poly_lem
    rw [eval_add, eval_mul, eval_mul, hroots T hT, h_eq_zero_hyp_152, eval_one] at h3
    simp at h3
  have h_le_hyp_14146 : CombinatoricsGraphNs470 l C = algebraMap towerBound[X] (RatFunc towerBound) (CombinatoricsGraphNs470 l C).num := by
    conv_lhs => rw [← RatFunc.num_div_denom (CombinatoricsGraphNs470 l C)]
    rw [hB0, map_one, div_one]
  rw [h_le_hyp_14146] at hR ⊢
  rw [RatFunc.eval_algebraMap] at hR
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hR
  by_contra coeff_ne_zero_of_val_lem
  have := abelian_heights_le_lem_190 w hw hε hε0 (CombinatoricsGraphNs470 l C).num (fun h => coeff_ne_zero_of_val_lem (by rw [h, map_zero]))
  exact absurd hR (not_lt.mpr this)

end Main

end

end AbelianHeightsNs446.V.AbelianHeightsValNs2

namespace AbelianHeightsNs446.V

open Polynomial AbelianHeightsNs446.V.AbelianHeightsValNs2

theorem abelian_heights_eq_lem_2340 : AbelianHeightsNs446.V.IsAbelianHeightsNeZeroPred58 := by
  intro towerBound _ _ _ l h_ne_zero_hyp_608 val_fld_1682 C _
  exact sub_eq_zero.mp (abelian_heights_eq_zero_lem_178 AbelianHeightsNs446.V.abelian_heights_eq_lem_178 l h_ne_zero_hyp_608 val_fld_1682 C)

theorem abelian_heights_lt_lem_6 : AbelianHeightsNs446.V.IsAbelianHeightsNeZeroPred18 := by
  intro towerBound _ _ _ l h_ne_zero_hyp_608 val_fld_1682 C _
  have hcard : 0 < AbelianHeightsNs446.nat_deg_exists_lem l C := Nat.card_pos
  have hn : (AbelianHeightsNs446.nat_deg_exists_lem l C : towerBound) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hnR : (AbelianHeightsNs446.nat_deg_exists_lem l C : RatFunc towerBound) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have h_step_hyp_34306 := abelian_heights_eq_lem_2340 towerBound l h_ne_zero_hyp_608 val_fld_1682 C
  obtain ⟨N, hN⟩ := sum_exists_lem_236 l C
  have h_step_hyp_4904 : AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2 ≠ 0 := pow_ne_zero _ (prod_ne_zero_lem l C)
  generalize AbelianHeightsNs446.CoreArithmeticNs3878 l C ^ 2 = E at hN h_step_hyp_4904
  have h_ne_zero_hyp_1642 : algebraMap towerBound[X] (RatFunc towerBound) E ≠ 0 := RatFunc.algebraMap_ne_zero h_step_hyp_4904
  have hX : AbelianHeightsNs446.V.zmodDef_102 l C = algebraMap towerBound[X] (RatFunc towerBound) N / algebraMap towerBound[X] (RatFunc towerBound) E := by
    rw [eq_div_iff h_ne_zero_hyp_1642]; exact hN
  have hCE : Polynomial.C (AbelianHeightsNs446.nat_deg_exists_lem l C : towerBound) * E ≠ 0 := mul_ne_zero (C_ne_zero.mpr hn) h_step_hyp_4904
  have h_step_hyp_25070 : AbelianHeightsNs446.V.abelianHeightsDef_156 l C = algebraMap towerBound[X] (RatFunc towerBound) (N + Polynomial.C (AbelianHeightsNs446.polynomial_rings_le_lem_2 l / 3) * E) /
      algebraMap towerBound[X] (RatFunc towerBound) (Polynomial.C (AbelianHeightsNs446.nat_deg_exists_lem l C : towerBound) * E) := by
    rw [AbelianHeightsNs446.V.abelianHeightsDef_156, hX]
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, map_natCast]
    field_simp
  have hd : AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.abelianHeightsDef_156 l C) = AbelianHeightsNs446.derivDef_24 (AbelianHeightsNs446.V.zmodDef_102 l C) / (AbelianHeightsNs446.nat_deg_exists_lem l C : RatFunc towerBound) := by
    rw [h_step_hyp_25070, deriv_eq_lem_394 _ _ hCE, hX, deriv_eq_lem_394 _ _ h_step_hyp_4904]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_natCast, zero_mul, zero_add,
      mul_zero, add_zero, map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      map_natCast, map_zero]
    field_simp
    ring
  have hgh : aeval (AbelianHeightsNs446.V.abelianHeightsDef_156 l C) (AbelianHeightsNs446.polyDef_88 l C) = aeval (AbelianHeightsNs446.V.zmodDef_102 l C) (AbelianHeightsNs446.g l C) /
      (AbelianHeightsNs446.nat_deg_exists_lem l C : RatFunc towerBound) ^ 3 := by
    have matrixLinearDef_1242 : (algebraMap towerBound (RatFunc towerBound) (AbelianHeightsNs446.nat_deg_exists_lem l C : towerBound)) * AbelianHeightsNs446.V.abelianHeightsDef_156 l C -
        algebraMap towerBound (RatFunc towerBound) (AbelianHeightsNs446.polynomial_rings_le_lem_2 l / 3) = AbelianHeightsNs446.V.zmodDef_102 l C := by
      rw [AbelianHeightsNs446.V.abelianHeightsDef_156, map_natCast]; field_simp; ring
    rw [AbelianHeightsNs446.polyDef_88, aeval_mul, aeval_comp, aeval_C]
    simp only [map_sub, map_mul, aeval_C, aeval_X]
    rw [matrixLinearDef_1242]
    simp only [one_div, map_inv₀, map_pow, map_natCast]
    field_simp
  rw [hd, hgh, div_pow, mul_div_assoc', ← h_step_hyp_34306]
  field_simp

end AbelianHeightsNs446.V
