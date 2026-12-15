import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.VAbs186
import Proofs.AbelianHeights.AbelianHeightsLogDerivNsLogDerivInjNeZero
import Proofs.AbelianHeights.CInjExistsPred34
import Proofs.AbelianHeights.AbelianHeightsNs160CoeffTotDeg
import Proofs.AbelianHeights.AbelianHeightsNs78ProdMem284

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.C.AbelianHeightsNs78

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

noncomputable section

variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound]

def convexMeasureDef_34 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (T : (CoreArithmeticNs2748 l).toAffine.Point) :
    towerBound[X] :=
  ∏ T' ∈ (abelian_heights_finite_lem_8 l C).toFinset.erase T, (X - Polynomial.C (wittSubspaceDef_1026 T'))

def deriv_eq_lem_18 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (T : (CoreArithmeticNs2748 l).toAffine.Point) :
    towerBound[X] :=
  ∏ T' ∈ ((abelian_heights_finite_lem_8 l C).toFinset.erase T).erase (-T), (X - Polynomial.C (wittSubspaceDef_1026 T'))

def polynomial_rings_eq_lem_2610 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (a : towerBound) : towerBound :=
  a + ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
    ((derivative (f l)).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) + 2 * (f l).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) ^ 2)

def IsConvexMeasureLtPred (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (a : towerBound) : towerBound :=
  1 + ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
    (-((derivative (f l)).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) ^ 2) - 4 * (f l).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) ^ 3)

def suppCoeffSumDef_2 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] : towerBound[X] :=
  (X - Polynomial.C (polynomial_rings_eq_lem_2610 l C 0)) * CoreArithmeticNs3878 l C +
    ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (wittSubspaceDef_1026 T)) * convexMeasureDef_34 l C T +
        Polynomial.C (2 * (f l).eval (wittSubspaceDef_1026 T)) * deriv_eq_lem_18 l C T)

theorem abs_eq_zero_lem_286 (l : towerBound) (T : (CoreArithmeticNs2748 l).toAffine.Point) (h : -T = T) : (f l).eval (wittSubspaceDef_1026 T) = 0 := by
  rcases T with _ | ⟨x, y, hxy⟩
  · simp [wittSubspaceDef_1026, deriv_eq_lem_446]
  · rw [Point.neg_some, Point.some.injEq, AbelianHeightsNs160.abelian_heights_eq_lem_2186] at h
    have hy : y = 0 := by linear_combination -h.2 / 2
    have he := AbelianHeightsNs160.coeff_tot_deg_le_of_abs_lem l hxy
    rw [hy] at he
    simp only [wittSubspaceDef_1026, deriv_eq_lem_446, polynomial_rings_le_lem_2] at he ⊢
    linear_combination -he

theorem poly_eq_lem_18 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (T : (CoreArithmeticNs2748 l).toAffine.Point) (hT : T ∈ (abelian_heights_finite_lem_8 l C).toFinset) :
    (X - Polynomial.C (wittSubspaceDef_1026 T)) * convexMeasureDef_34 l C T = CoreArithmeticNs3878 l C := by
  rw [convexMeasureDef_34, Finset.mul_prod_erase _ (fun T' => X - Polynomial.C (wittSubspaceDef_1026 T')) hT, AbelianHeightsNs78.poly_prod_mem_lem_4]

theorem poly_eq_lem_356 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (T : (CoreArithmeticNs2748 l).toAffine.Point) (hT : T ∈ (abelian_heights_finite_lem_8 l C).toFinset) (hn : -T ≠ T) :
    (X - Polynomial.C (wittSubspaceDef_1026 T)) ^ 2 * deriv_eq_lem_18 l C T = CoreArithmeticNs3878 l C := by
  have hm : -T ∈ (abelian_heights_finite_lem_8 l C).toFinset.erase T := by
    rw [Finset.mem_erase]
    refine ⟨hn, ?_⟩
    rw [abelian_heights_iff_lem_188] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  have e := Finset.mul_prod_erase _ (fun T' => (X - Polynomial.C (wittSubspaceDef_1026 T'))) hm
  rw [← poly_eq_lem_18 l C T hT, convexMeasureDef_34, ← e, deriv_eq_lem_18, abs_eq_zero_lem_80]
  ring

theorem combinatorics_graph_eq_lem_2084 (D D' u p1 witt_subspace_eq_lem_336 p2 core_arithmetic_exists_lem_182 d e : towerBound) (hu : u ≠ 0) (h1 : u * p1 = D) (h2 : p1 + u * witt_subspace_eq_lem_336 = D')
    (complex_analytic_lt_lem_12 : (u ^ 2 * p2 = D ∧ 2 * u * p2 + u ^ 2 * core_arithmetic_exists_lem_182 = D') ∨ e = 0) :
    d * p1 + 2 * e * p2 = D * (d / u + 2 * e / u ^ 2) ∧
      d * witt_subspace_eq_lem_336 + 2 * e * core_arithmetic_exists_lem_182 = D' * (d / u + 2 * e / u ^ 2) + D * (-(d / u ^ 2) - 4 * e / u ^ 3) := by
  subst h1 h2
  have polynomial_rings_eq_lem_774 : witt_subspace_eq_lem_336 * u = u * witt_subspace_eq_lem_336 := by ring
  rcases complex_analytic_lt_lem_12 with ⟨h3, h4⟩ | rfl
  · have hp2 : p2 * u = p1 := by
      apply mul_left_cancel₀ hu
      linear_combination h3
    have norm_le_lem_540 : core_arithmetic_exists_lem_182 * u ^ 2 = u * witt_subspace_eq_lem_336 - p1 := by linear_combination h4 - 2 * hp2
    have matrix_linear_eq_lem_10350 : p2 = p1 / u := by rw [eq_div_iff hu]; exact hp2
    have matrixLinearDef_1088 : core_arithmetic_exists_lem_182 = (u * witt_subspace_eq_lem_336 - p1) / u ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hu)]; exact norm_le_lem_540
    rw [matrix_linear_eq_lem_10350, matrixLinearDef_1088]
    constructor <;> (field_simp; try ring)
  · constructor <;> (field_simp; try ring)

theorem abelian_heights_iff_lem_56 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    (CoreArithmeticNs3878 l C).Monic ∧ (CoreArithmeticNs3878 l C).natDegree = (abelian_heights_finite_lem_8 l C).toFinset.card := by
  rw [AbelianHeightsNs78.poly_prod_mem_lem_4]
  refine ⟨monic_prod_of_monic _ _ fun T _ => monic_X_sub_C _, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
  simp

theorem card_nat_deg_le_lem_12 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (T : (CoreArithmeticNs2748 l).toAffine.Point) :
    (convexMeasureDef_34 l C T).natDegree ≤ (abelian_heights_finite_lem_8 l C).toFinset.card ∧
      (deriv_eq_lem_18 l C T).natDegree ≤ (abelian_heights_finite_lem_8 l C).toFinset.card := by
  constructor
  · rw [convexMeasureDef_34, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  · rw [deriv_eq_lem_18, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_erase_le).trans Finset.card_erase_le

theorem card_nat_deg_eq_lem_4 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    (suppCoeffSumDef_2 l C).Monic ∧ (suppCoeffSumDef_2 l C).natDegree = (abelian_heights_finite_lem_8 l C).toFinset.card + 1 := by
  obtain ⟨hm, hd⟩ := abelian_heights_iff_lem_56 l C
  have hlead : ((X - Polynomial.C (polynomial_rings_eq_lem_2610 l C 0)) * CoreArithmeticNs3878 l C).Monic := (monic_X_sub_C _).mul hm
  have h_diff_hyp_84 : ((X - Polynomial.C (polynomial_rings_eq_lem_2610 l C 0)) * CoreArithmeticNs3878 l C).natDegree =
      (abelian_heights_finite_lem_8 l C).toFinset.card + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul hm, natDegree_X_sub_C, hd, add_comm]
  have hs : (∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (wittSubspaceDef_1026 T)) * convexMeasureDef_34 l C T +
        Polynomial.C (2 * (f l).eval (wittSubspaceDef_1026 T)) * deriv_eq_lem_18 l C T)).natDegree ≤
        (abelian_heights_finite_lem_8 l C).toFinset.card := by
    apply natDegree_sum_le_of_forall_le
    intro T _
    obtain ⟨h1, h2⟩ := card_nat_deg_le_lem_12 l C T
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h1)
      ((natDegree_C_mul_le _ _).trans h2)
  have hlt : (∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (wittSubspaceDef_1026 T)) * convexMeasureDef_34 l C T +
        Polynomial.C (2 * (f l).eval (wittSubspaceDef_1026 T)) * deriv_eq_lem_18 l C T)).degree <
        ((X - Polynomial.C (polynomial_rings_eq_lem_2610 l C 0)) * CoreArithmeticNs3878 l C).degree := by
    apply degree_lt_degree
    rw [h_diff_hyp_84]; omega
  refine ⟨hlead.add_of_left hlt, ?_⟩
  rw [suppCoeffSumDef_2, natDegree_add_eq_left_of_degree_lt hlt, h_diff_hyp_84]

theorem abelian_heights_iff_lem (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (a : towerBound) :
    (CoreArithmeticNs3878 l C).eval a = ∏ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, (a - wittSubspaceDef_1026 T) := by
  rw [AbelianHeightsNs78.poly_prod_mem_lem_4, eval_prod]
  simp

theorem poly_deriv_eq_lem_62 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (a : towerBound)
    (T : (CoreArithmeticNs2748 l).toAffine.Point) (hT : T ∈ (abelian_heights_finite_lem_8 l C).toFinset) (hu : a - wittSubspaceDef_1026 T ≠ 0) :
    (Polynomial.C ((derivative (f l)).eval (wittSubspaceDef_1026 T)) * convexMeasureDef_34 l C T +
        Polynomial.C (2 * (f l).eval (wittSubspaceDef_1026 T)) * deriv_eq_lem_18 l C T).eval a =
      (CoreArithmeticNs3878 l C).eval a * ((derivative (f l)).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) +
        2 * (f l).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) ^ 2) ∧
    (derivative (Polynomial.C ((derivative (f l)).eval (wittSubspaceDef_1026 T)) * convexMeasureDef_34 l C T +
        Polynomial.C (2 * (f l).eval (wittSubspaceDef_1026 T)) * deriv_eq_lem_18 l C T)).eval a =
      (derivative (CoreArithmeticNs3878 l C)).eval a * ((derivative (f l)).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) +
        2 * (f l).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) ^ 2) +
      (CoreArithmeticNs3878 l C).eval a * (-((derivative (f l)).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) ^ 2) -
        4 * (f l).eval (wittSubspaceDef_1026 T) / (a - wittSubspaceDef_1026 T) ^ 3) := by
  have e1 := poly_eq_lem_18 l C T hT
  have h1 := congrArg (eval a) e1
  have h2 := congrArg (fun p => (derivative p).eval a) e1
  simp only [eval_mul, eval_sub, eval_X, eval_C, derivative_mul, derivative_sub, derivative_X,
    derivative_C, eval_add, sub_zero, one_mul] at h1 h2
  have complex_analytic_lt_lem_12 : ((a - wittSubspaceDef_1026 T) ^ 2 * (deriv_eq_lem_18 l C T).eval a = (CoreArithmeticNs3878 l C).eval a ∧
      2 * (a - wittSubspaceDef_1026 T) * (deriv_eq_lem_18 l C T).eval a + (a - wittSubspaceDef_1026 T) ^ 2 * (derivative (deriv_eq_lem_18 l C T)).eval a =
        (derivative (CoreArithmeticNs3878 l C)).eval a) ∨ (f l).eval (wittSubspaceDef_1026 T) = 0 := by
    by_cases hn : -T = T
    · exact Or.inr (abs_eq_zero_lem_286 l T hn)
    · left
      have e2 := poly_eq_lem_356 l C T hT hn
      have h3 := congrArg (eval a) e2
      have h4 := congrArg (fun p => (derivative p).eval a) e2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h3
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, mul_one,
        Nat.cast_ofNat] at h4
      refine ⟨h3, ?_⟩
      linear_combination h4
  obtain ⟨r1, r2⟩ := combinatorics_graph_eq_lem_2084 _ _ _ _ _ _ _ ((derivative (f l)).eval (wittSubspaceDef_1026 T)) ((f l).eval (wittSubspaceDef_1026 T)) hu
    h1 h2 complex_analytic_lt_lem_12
  refine ⟨?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C]
    linear_combination r1
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C]
    linear_combination r2

theorem deriv_eq_lem_182 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (a : towerBound)
    (ha : ∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, a - wittSubspaceDef_1026 T ≠ 0) :
    (suppCoeffSumDef_2 l C).eval a = (CoreArithmeticNs3878 l C).eval a * (polynomial_rings_eq_lem_2610 l C a - polynomial_rings_eq_lem_2610 l C 0) ∧
      (derivative (suppCoeffSumDef_2 l C)).eval a =
        (derivative (CoreArithmeticNs3878 l C)).eval a * (polynomial_rings_eq_lem_2610 l C a - polynomial_rings_eq_lem_2610 l C 0) + (CoreArithmeticNs3878 l C).eval a * IsConvexMeasureLtPred l C a := by
  have key := fun T hT => poly_deriv_eq_lem_62 l C a T hT (ha T hT)
  constructor
  · rw [suppCoeffSumDef_2, eval_add, eval_finsetSum, Finset.sum_congr rfl (fun T hT => (key T hT).1),
      ← Finset.mul_sum]
    simp only [eval_mul, eval_sub, eval_X, eval_C, polynomial_rings_eq_lem_2610]
    ring
  · rw [suppCoeffSumDef_2, derivative_add, derivative_sum, eval_add, eval_finsetSum,
      Finset.sum_congr rfl (fun T hT => (key T hT).2), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, polynomial_rings_eq_lem_2610, IsConvexMeasureLtPred, sub_zero, one_mul]
    ring

theorem combinatorics_graph_ne_zero_lem_322 (l : towerBound) (hl : l ≠ 0) : -absDef_32 l hl = absDef_32 l hl := by
  rw [absDef_32, Point.neg_some, Point.some.injEq, AbelianHeightsNs160.abelian_heights_eq_lem_2186]
  simp

theorem abs_eq_zero_lem_148 (l : towerBound) (P : (CoreArithmeticNs2748 l).toAffine.Point) : V.absDef_186 (-P) = -V.absDef_186 P := by
  rcases P with _ | ⟨x, y, h⟩
  · show V.absDef_186 (-(0 : (CoreArithmeticNs2748 l).toAffine.Point)) = -V.absDef_186 (0 : (CoreArithmeticNs2748 l).toAffine.Point)
    rw [neg_zero]
    show (0 : towerBound) = -0
    simp
  · rw [Point.neg_some]
    simp [V.absDef_186, CoreArithmeticNs2748]

theorem abs_ne_zero_lem_212 (l : towerBound) (P : (CoreArithmeticNs2748 l).toAffine.Point) (h : V.absDef_186 P = 0) : -P = P := by
  rcases P with _ | ⟨x, y, hh⟩
  · rfl
  · simp only [V.absDef_186] at h
    subst h
    rw [Point.neg_some, Point.some.injEq, AbelianHeightsNs160.abelian_heights_eq_lem_2186]
    simp

theorem combinatorics_graph_eq_lem_2646 (l : towerBound) (P Q : (CoreArithmeticNs2748 l).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : wittSubspaceDef_1026 P = wittSubspaceDef_1026 Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x1, core_arithmetic_le_lem_1694, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨core_arithmetic_le_lem_5742, y2, h2⟩
  · exact absurd rfl hQ
  simp only [wittSubspaceDef_1026] at h
  subst h
  rcases Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | rfl
  · left; rfl
  · right; rw [Point.neg_some]

theorem witt_subspace_eq_lem_1064 (l : towerBound) (P : (CoreArithmeticNs2748 l).toAffine.Point) : wittSubspaceDef_1026 (V.complexAnalyticDef_134 l towerBound P) = wittSubspaceDef_1026 P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem inj_abs_lt_lem_8 (l : towerBound) (P : (CoreArithmeticNs2748 l).toAffine.Point) : V.absDef_186 (V.complexAnalyticDef_134 l towerBound P) = V.absDef_186 P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem inj_sum_ne_zero_lem (l : towerBound) : Function.Injective (V.complexAnalyticDef_134 l towerBound) := Point.map_injective _

theorem sum_eq_zero_lem_90 (l : towerBound) (hl : l ≠ 0) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), V.absDef_186 (absDef_32 l hl + T) = 0 := by
  have hb : Set.BijOn (fun T : (CoreArithmeticNs2748 l).toAffine.Point => -T) (C : Set _) (C : Set _) :=
    ⟨fun T hT => C.neg_mem hT, fun a _ b _ h => neg_injective h,
      fun T hT => ⟨-T, C.neg_mem hT, neg_neg T⟩⟩
  have e := finsum_mem_eq_of_bijOn (f := fun T => V.absDef_186 (absDef_32 l hl + -T))
    (g := fun T => V.absDef_186 (absDef_32 l hl + T)) _ hb (fun T _ => rfl)
  have h2 : ∀ T, V.absDef_186 (absDef_32 l hl + -T) = -V.absDef_186 (absDef_32 l hl + T) := fun T => by
    rw [← abs_eq_zero_lem_148, neg_add, combinatorics_graph_ne_zero_lem_322]
  simp only [h2] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_neg_distrib] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have e' : (2 : towerBound) * ∑ T ∈ (Set.toFinite (C : Set (CoreArithmeticNs2748 l).toAffine.Point)).toFinset,
      V.absDef_186 (absDef_32 l hl + T) = 0 := by linear_combination -e
  exact (mul_eq_zero.mp e').resolve_left two_ne_zero

theorem sum_ne_zero_lem_28 (x : towerBound) : algebraMap towerBound towerBound x = x := rfl

theorem sum_ne_zero_lem_20 (l : towerBound) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (he : absDef_32 l hl ∉ C) (U : (CoreArithmeticNs2748 l).toAffine.Point) (hU : U ∈ C) :
    (∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, wittSubspaceDef_1026 (absDef_32 l hl + U) - wittSubspaceDef_1026 T ≠ 0) ∧
      polynomial_rings_eq_lem_2610 l C (wittSubspaceDef_1026 (absDef_32 l hl + U)) =
        ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), wittSubspaceDef_1026 (absDef_32 l hl + T) -
          ∑ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, wittSubspaceDef_1026 T ∧
      (-U ≠ U → IsConvexMeasureLtPred l C (wittSubspaceDef_1026 (absDef_32 l hl + U)) = 0) := by
  have hSC : ∀ T ∈ C, V.complexAnalyticDef_134 l towerBound (absDef_32 l hl + U) ≠ V.complexAnalyticDef_134 l towerBound T := by
    intro T hT h
    apply he
    have h' := inj_sum_ne_zero_lem l h
    have : absDef_32 l hl = T - U := by rw [← h']; abel
    rw [this]
    exact C.sub_mem hT hU
  obtain ⟨-, key⟩ := matrixLinearDef_604 l C _ hSC
  have ha : ∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, wittSubspaceDef_1026 (absDef_32 l hl + U) - wittSubspaceDef_1026 T ≠ 0 := by
    intro T hT
    have := (key T hT).1
    simpa only [witt_subspace_eq_lem_1064, sum_ne_zero_lem_28] using this
  have hrep := deriv_sum_mem_lem_10 l C (wittSubspaceDef_1026 (V.complexAnalyticDef_134 l towerBound (absDef_32 l hl + U))) (fun T hT => (key T hT).1)
  have ev := hrep.abelian_heights_eq_lem_30
  have hx := sum_mem_lem_1054 l hl h1 C _ hSC
  have hy := V.abelian_heights_eq_lem_654 towerBound l hl h1 C towerBound _ hSC
  have tr : ∀ {M : Type} [AddCommMonoid M] (g : (CoreArithmeticNs2748 l).toAffine.Point → M),
      ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), g (absDef_32 l hl + U + T) =
        ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), g (absDef_32 l hl + T) := by
    intro M _ g
    have := sum_mem_lem_1234 l C U hU (fun P => g (absDef_32 l hl + P))
    simpa [add_assoc] using this
  have h_nat_deg_hyp_62 : ∀ T, V.complexAnalyticDef_134 l towerBound (absDef_32 l hl + U) + V.complexAnalyticDef_134 l towerBound T = V.complexAnalyticDef_134 l towerBound (absDef_32 l hl + U + T) :=
    fun T => (map_add _ _ _).symm
  simp only [h_nat_deg_hyp_62, witt_subspace_eq_lem_1064, inj_abs_lt_lem_8, sum_ne_zero_lem_28] at ev hx hy
  rw [tr (fun P => wittSubspaceDef_1026 P)] at hx
  rw [tr (fun P => V.absDef_186 P), sum_eq_zero_lem_90] at hy
  refine ⟨ha, ?_, ?_⟩
  · rw [← hx, ev.1, polynomial_rings_eq_lem_2610]
  · intro hn
    have hy0 : V.absDef_186 (absDef_32 l hl + U) ≠ 0 := by
      intro h0
      apply hn
      have := abs_ne_zero_lem_212 l _ h0
      rw [neg_add, combinatorics_graph_ne_zero_lem_322] at this
      exact add_left_cancel this
    rw [ev.2] at hy
    have := (mul_eq_zero.mp hy).resolve_left hy0
    rw [← this, IsConvexMeasureLtPred]

theorem prod_ne_zero_lem_54 (l : towerBound) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point)
    [Finite C] (he : absDef_32 l hl ∉ C) :
    (∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, 0 - wittSubspaceDef_1026 T ≠ 0) ∧
    IsConvexMeasureLtPred l C 0 * ∏ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, (0 - wittSubspaceDef_1026 T) =
      ∏ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, (0 - wittSubspaceDef_1026 (absDef_32 l hl + T)) := by
  set MatrixLinearNs730 := (Set.toFinite (C : Set (CoreArithmeticNs2748 l).toAffine.Point)).toFinset with h_step_hyp_2768
  have hCf : ∀ U, U ∈ MatrixLinearNs730 ↔ U ∈ C := by simp [MatrixLinearNs730]
  have hCs : MatrixLinearNs730.erase 0 = (abelian_heights_finite_lem_8 l C).toFinset := by
    ext T
    rw [Finset.mem_erase, hCf, abelian_heights_iff_lem_188, and_comm]
  have hx0 : wittSubspaceDef_1026 (absDef_32 l hl + 0) = 0 := by rw [add_zero]; rfl
  obtain ⟨ha0, abs_sum_le_lem_246, -⟩ := sum_ne_zero_lem_20 l hl h1 C he 0 C.zero_mem
  rw [hx0] at ha0 abs_sum_le_lem_246
  obtain ⟨h_step_hyp_18768, IsPolyCoeffNatDegLePred6⟩ := card_nat_deg_eq_lem_4 l C
  have hpn0 : suppCoeffSumDef_2 l C ≠ 0 := h_step_hyp_18768.ne_zero
  set g : (CoreArithmeticNs2748 l).toAffine.Point → towerBound := fun U => wittSubspaceDef_1026 (absDef_32 l hl + U) with hg
  have h_step_hyp_11710 : ∀ U ∈ C, absDef_32 l hl + U ≠ 0 := by
    intro U hU h
    apply he
    rw [eq_neg_of_add_eq_zero_left h]
    exact C.neg_mem hU
  have hle : MatrixLinearNs730.val.map g ≤ (suppCoeffSumDef_2 l C).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots, Multiset.count_map]
    by_cases hex : ∃ IsArtinGaloisEqPred1428 ∈ C, a = g IsArtinGaloisEqPred1428
    · obtain ⟨IsArtinGaloisEqPred1428, h_le_hyp_6554, rfl⟩ := hex
      obtain ⟨haU, hvU, h_mem_hyp_2694⟩ := sum_ne_zero_lem_20 l hl h1 C he IsArtinGaloisEqPred1428 h_le_hyp_6554
      have hpe := deriv_eq_lem_182 l C (g IsArtinGaloisEqPred1428) haU
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : (suppCoeffSumDef_2 l C).IsRoot (g IsArtinGaloisEqPred1428) := by
        rw [IsRoot, hpe.1, hg]
        simp only
        rw [hvU, ← abs_sum_le_lem_246, sub_self, mul_zero]
      have hsub : MatrixLinearNs730.filter (fun U => g IsArtinGaloisEqPred1428 = g U) ⊆ {IsArtinGaloisEqPred1428, -IsArtinGaloisEqPred1428} := by
        intro U hU
        rw [Finset.mem_filter, hCf] at hU
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases combinatorics_graph_eq_lem_2646 l _ _ (h_step_hyp_11710 U hU.1) (h_step_hyp_11710 IsArtinGaloisEqPred1428 h_le_hyp_6554) hU.2.symm with h | h
        · exact Or.inl (add_left_cancel h)
        · rw [neg_add, combinatorics_graph_ne_zero_lem_322] at h
          exact Or.inr (add_left_cancel h)
      have hc : (Multiset.filter (fun U => g IsArtinGaloisEqPred1428 = g U) MatrixLinearNs730.val).card ≤ ({IsArtinGaloisEqPred1428, -IsArtinGaloisEqPred1428} : Finset _).card :=
        Finset.card_le_card hsub
      by_cases hn : -IsArtinGaloisEqPred1428 = IsArtinGaloisEqPred1428
      · rw [hn, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hc
        exact hc.trans ((rootMultiplicity_pos hpn0).mpr witt_subspace_prop_of_mvpoly_poly_lem_138)
      · rw [Finset.card_pair (fun h => hn h.symm)] at hc
        have diff_deriv_eq_lem_12 : (derivative (suppCoeffSumDef_2 l C)).IsRoot (g IsArtinGaloisEqPred1428) := by
          rw [IsRoot, hpe.2, hg]
          simp only
          rw [hvU, ← abs_sum_le_lem_246, sub_self, mul_zero, h_mem_hyp_2694 hn, mul_zero, add_zero]
        exact hc.trans ((one_lt_rootMultiplicity_iff_isRoot hpn0).mpr ⟨witt_subspace_prop_of_mvpoly_poly_lem_138, diff_deriv_eq_lem_12⟩)
    · have : Multiset.filter (fun U => a = g U) MatrixLinearNs730.val = 0 := by
        rw [Multiset.filter_eq_nil]
        intro U hU h
        exact hex ⟨U, (hCf U).mp hU, h⟩
      rw [this]
      exact Nat.zero_le _
  have h_mem_hyp_1478 : (0 : (CoreArithmeticNs2748 l).toAffine.Point) ∈ MatrixLinearNs730 := (hCf 0).mpr C.zero_mem
  have h_card_hyp_182 : MatrixLinearNs730.card = (abelian_heights_finite_lem_8 l C).toFinset.card + 1 := by
    rw [← hCs, Finset.card_erase_of_mem h_mem_hyp_1478]
    have := Finset.card_pos.mpr ⟨0, h_mem_hyp_1478⟩
    omega
  have hroots : MatrixLinearNs730.val.map g = (suppCoeffSumDef_2 l C).roots :=
    Multiset.eq_of_le_of_card_le hle
      (by rw [Multiset.card_map, Finset.card_val, h_card_hyp_182, ← IsPolyCoeffNatDegLePred6]; exact card_roots' _)
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_hyp_18768
    (by rw [← hroots, Multiset.card_map, Finset.card_val, h_card_hyp_182, IsPolyCoeffNatDegLePred6])
  rw [← hroots, Multiset.map_map] at hfac
  have mvpoly_poly_tot_deg_le_lem_206 : (Multiset.map ((fun a => X - Polynomial.C a) ∘ g) MatrixLinearNs730.val).prod =
      X * ∏ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, (X - Polynomial.C (g T)) := by
    change ∏ U ∈ MatrixLinearNs730, (X - Polynomial.C (g U)) = _
    rw [← Finset.mul_prod_erase MatrixLinearNs730 (fun U => X - Polynomial.C (g U)) h_mem_hyp_1478, hCs]
    simp only [hg, hx0, map_zero, sub_zero]
  refine ⟨ha0, ?_⟩
  have hd := (deriv_eq_lem_182 l C 0 ha0).2
  rw [← hfac, mvpoly_poly_tot_deg_le_lem_206, sub_self, mul_zero, zero_add, abelian_heights_iff_lem] at hd
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
    eval_prod, eval_sub, eval_C] at hd
  rw [mul_comm, ← hd]

end

end AbelianHeightsNs446.C.AbelianHeightsNs78

namespace AbelianHeightsNs446.C

open Polynomial AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2 AbelianHeightsNs446.C.AbelianHeightsNs78

theorem combinatorics_graph_eq_lem_4370 : IsSumNeZeroPred6 := by
  intro towerBound _ _ _ l hl h1 C _ he
  obtain ⟨ha0, hm⟩ := prod_ne_zero_lem_54 l hl h1 C he
  have coeff_ne_zero_of_val_lem : ∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, wittSubspaceDef_1026 T ≠ 0 := fun T hT h =>
    ha0 T hT (by rw [h, sub_zero])
  have h_eq_hyp_2502 : ∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, wittSubspaceDef_1026 (T + absDef_32 l hl) = l / wittSubspaceDef_1026 T := by
    intro T hT
    rw [abelian_heights_iff_lem_188] at hT
    exact abelian_heights_eq_lem_2082 towerBound l hl h1 T hT.2 (fun h => he (h ▸ hT.1))
  have hD : ∏ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, (0 - wittSubspaceDef_1026 T) ≠ 0 := Finset.prod_ne_zero_iff.mpr ha0
  have hw : IsConvexMeasureLtPred l C 0 = ∏ T ∈ (abelian_heights_finite_lem_8 l C).toFinset, (l / wittSubspaceDef_1026 T ^ 2) := by
    rw [eq_div_of_mul_eq hD hm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [add_comm, h_eq_hyp_2502 T hT]
    have := coeff_ne_zero_of_val_lem T hT
    field_simp
    ring
  rw [AbelianHeightsNs78.prod_mem_lem_284, ← hw, IsConvexMeasureLtPred, finsum_mem_eq_finite_toFinset_sum _ (abelian_heights_finite_lem_8 l C), card_eq_lem_2]
  have key : ∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
      l * (-((derivative (f l)).eval (wittSubspaceDef_1026 T) / (0 - wittSubspaceDef_1026 T) ^ 2) - 4 * (f l).eval (wittSubspaceDef_1026 T) / (0 - wittSubspaceDef_1026 T) ^ 3) =
        l + (2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 (T + absDef_32 l hl) + 3 * wittSubspaceDef_1026 (T + absDef_32 l hl) ^ 2) := by
    intro T hT
    rw [h_eq_hyp_2502 T hT, deriv_eq_lem_446, deriv_eq_lem_626, polynomial_rings_le_lem_2]
    have := coeff_ne_zero_of_val_lem T hT
    field_simp
    ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

end AbelianHeightsNs446.C
