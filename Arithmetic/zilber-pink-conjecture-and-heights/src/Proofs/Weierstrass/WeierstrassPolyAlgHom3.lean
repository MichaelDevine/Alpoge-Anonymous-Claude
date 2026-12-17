import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.Weierstrass.WeierstrassPolyRingHomInjective
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.Weierstrass.WeierstrassPolyEvalEq
import Proofs.Weierstrass.WeierstrassPolyFinsetEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_8266.C.AuxNs975

open Polynomial WeierstrassCurve.Affine aux_sym_8266.V.WeierstrassPolyNs4

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797]

def aux_decl_247 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (T : (aux_sym_7379 l).toAffine.Point) :
    aux_sym_1797[X] :=
  ∏ T' ∈ (aux_lem_24202 l C).toFinset.erase T, (X - Polynomial.C (aux_sym_10735 T'))

def aux_decl_328 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (T : (aux_sym_7379 l).toAffine.Point) :
    aux_sym_1797[X] :=
  ∏ T' ∈ ((aux_lem_24202 l C).toFinset.erase T).erase (-T), (X - Polynomial.C (aux_sym_10735 T'))

def aux_sym_4028 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (a : aux_sym_1797) : aux_sym_1797 :=
  a + ∑ T ∈ (aux_lem_24202 l C).toFinset,
    ((derivative (f l)).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) + 2 * (f l).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) ^ 2)

def aux_sym_237 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (a : aux_sym_1797) : aux_sym_1797 :=
  1 + ∑ T ∈ (aux_lem_24202 l C).toFinset,
    (-((derivative (f l)).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) ^ 2) - 4 * (f l).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) ^ 3)

def aux_sym_2030 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] : aux_sym_1797[X] :=
  (X - Polynomial.C (aux_sym_4028 l C 0)) * aux_sym_10647 l C +
    ∑ T ∈ (aux_lem_24202 l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (aux_sym_10735 T)) * aux_decl_247 l C T +
        Polynomial.C (2 * (f l).eval (aux_sym_10735 T)) * aux_decl_328 l C T)

theorem eval_eq_zero_lem_10 (l : aux_sym_1797) (T : (aux_sym_7379 l).toAffine.Point) (h : -T = T) : (f l).eval (aux_sym_10735 T) = 0 := by
  rcases T with _ | ⟨x, y, hxy⟩
  · simp [aux_sym_10735, eval_eq_lem_71]
  · rw [Point.neg_some, Point.some.injEq, WeierstrassPolyNs3.aux_eq_lem_11318] at h
    have hy : y = 0 := by linear_combination -h.2 / 2
    have he := WeierstrassPolyNs3.aux_decl_124 l hxy
    rw [hy] at he
    simp only [aux_sym_10735, eval_eq_lem_71, aux_decl_67] at he ⊢
    linear_combination -he

theorem poly_eq_lem_19 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (T : (aux_sym_7379 l).toAffine.Point) (hT : T ∈ (aux_lem_24202 l C).toFinset) :
    (X - Polynomial.C (aux_sym_10735 T)) * aux_decl_247 l C T = aux_sym_10647 l C := by
  rw [aux_decl_247, Finset.mul_prod_erase _ (fun T' => X - Polynomial.C (aux_sym_10735 T')) hT, AuxNs975.aux_eq_lem_9345]

theorem poly_eq_lem_194 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (T : (aux_sym_7379 l).toAffine.Point) (hT : T ∈ (aux_lem_24202 l C).toFinset) (hn : -T ≠ T) :
    (X - Polynomial.C (aux_sym_10735 T)) ^ 2 * aux_decl_328 l C T = aux_sym_10647 l C := by
  have hm : -T ∈ (aux_lem_24202 l C).toFinset.erase T := by
    rw [Finset.mem_erase]
    refine ⟨hn, ?_⟩
    rw [aux_iff_lem_1988] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  have e := Finset.mul_prod_erase _ (fun T' => (X - Polynomial.C (aux_sym_10735 T'))) hm
  rw [← poly_eq_lem_19 l C T hT, aux_decl_247, ← e, aux_decl_328, aux_sym_2613]
  ring

theorem aux_eq_lem_5683 (D D' u p1 aux_sym_1323 p2 aux_sym_1492 d e : aux_sym_1797) (hu : u ≠ 0) (h1 : u * p1 = D) (h2 : p1 + u * aux_sym_1323 = D')
    (aux_sym_4030 : (u ^ 2 * p2 = D ∧ 2 * u * p2 + u ^ 2 * aux_sym_1492 = D') ∨ e = 0) :
    d * p1 + 2 * e * p2 = D * (d / u + 2 * e / u ^ 2) ∧
      d * aux_sym_1323 + 2 * e * aux_sym_1492 = D' * (d / u + 2 * e / u ^ 2) + D * (-(d / u ^ 2) - 4 * e / u ^ 3) := by
  subst h1 h2
  have aux_sym_1386 : aux_sym_1323 * u = u * aux_sym_1323 := by ring
  rcases aux_sym_4030 with ⟨h3, h4⟩ | rfl
  · have hp2 : p2 * u = p1 := by
      apply mul_left_cancel₀ hu
      linear_combination h3
    have aux_sym_5010 : aux_sym_1492 * u ^ 2 = u * aux_sym_1323 - p1 := by linear_combination h4 - 2 * hp2
    have aux_sym_8116 : p2 = p1 / u := by rw [eq_div_iff hu]; exact hp2
    have aux_sym_7377 : aux_sym_1492 = (u * aux_sym_1323 - p1) / u ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hu)]; exact aux_sym_5010
    rw [aux_sym_8116, aux_sym_7377]
    constructor <;> (field_simp; try ring)
  · constructor <;> (field_simp; try ring)

theorem poly_lem_50 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    (aux_sym_10647 l C).Monic ∧ (aux_sym_10647 l C).natDegree = (aux_lem_24202 l C).toFinset.card := by
  rw [AuxNs975.aux_eq_lem_9345]
  refine ⟨monic_prod_of_monic _ _ fun T _ => monic_X_sub_C _, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
  simp

theorem poly_card_le_lem_13 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (T : (aux_sym_7379 l).toAffine.Point) :
    (aux_decl_247 l C T).natDegree ≤ (aux_lem_24202 l C).toFinset.card ∧
      (aux_decl_328 l C T).natDegree ≤ (aux_lem_24202 l C).toFinset.card := by
  constructor
  · rw [aux_decl_247, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  · rw [aux_decl_328, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_erase_le).trans Finset.card_erase_le

theorem poly_card_eq_lem (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    (aux_sym_2030 l C).Monic ∧ (aux_sym_2030 l C).natDegree = (aux_lem_24202 l C).toFinset.card + 1 := by
  obtain ⟨hm, hd⟩ := poly_lem_50 l C
  have hlead : ((X - Polynomial.C (aux_sym_4028 l C 0)) * aux_sym_10647 l C).Monic := (monic_X_sub_C _).mul hm
  have h_step_42921 : ((X - Polynomial.C (aux_sym_4028 l C 0)) * aux_sym_10647 l C).natDegree =
      (aux_lem_24202 l C).toFinset.card + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul hm, natDegree_X_sub_C, hd, add_comm]
  have hs : (∑ T ∈ (aux_lem_24202 l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (aux_sym_10735 T)) * aux_decl_247 l C T +
        Polynomial.C (2 * (f l).eval (aux_sym_10735 T)) * aux_decl_328 l C T)).natDegree ≤
        (aux_lem_24202 l C).toFinset.card := by
    apply natDegree_sum_le_of_forall_le
    intro T _
    obtain ⟨h1, h2⟩ := poly_card_le_lem_13 l C T
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h1)
      ((natDegree_C_mul_le _ _).trans h2)
  have hlt : (∑ T ∈ (aux_lem_24202 l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (aux_sym_10735 T)) * aux_decl_247 l C T +
        Polynomial.C (2 * (f l).eval (aux_sym_10735 T)) * aux_decl_328 l C T)).degree <
        ((X - Polynomial.C (aux_sym_4028 l C 0)) * aux_sym_10647 l C).degree := by
    apply degree_lt_degree
    rw [h_step_42921]; omega
  refine ⟨hlead.add_of_left hlt, ?_⟩
  rw [aux_sym_2030, natDegree_add_eq_left_of_degree_lt hlt, h_step_42921]

theorem eval_lem_3 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (a : aux_sym_1797) :
    (aux_sym_10647 l C).eval a = ∏ T ∈ (aux_lem_24202 l C).toFinset, (a - aux_sym_10735 T) := by
  rw [AuxNs975.aux_eq_lem_9345, eval_prod]
  simp

theorem poly_eval_lem_3 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (a : aux_sym_1797)
    (T : (aux_sym_7379 l).toAffine.Point) (hT : T ∈ (aux_lem_24202 l C).toFinset) (hu : a - aux_sym_10735 T ≠ 0) :
    (Polynomial.C ((derivative (f l)).eval (aux_sym_10735 T)) * aux_decl_247 l C T +
        Polynomial.C (2 * (f l).eval (aux_sym_10735 T)) * aux_decl_328 l C T).eval a =
      (aux_sym_10647 l C).eval a * ((derivative (f l)).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) +
        2 * (f l).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) ^ 2) ∧
    (derivative (Polynomial.C ((derivative (f l)).eval (aux_sym_10735 T)) * aux_decl_247 l C T +
        Polynomial.C (2 * (f l).eval (aux_sym_10735 T)) * aux_decl_328 l C T)).eval a =
      (derivative (aux_sym_10647 l C)).eval a * ((derivative (f l)).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) +
        2 * (f l).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) ^ 2) +
      (aux_sym_10647 l C).eval a * (-((derivative (f l)).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) ^ 2) -
        4 * (f l).eval (aux_sym_10735 T) / (a - aux_sym_10735 T) ^ 3) := by
  have e1 := poly_eq_lem_19 l C T hT
  have h1 := congrArg (eval a) e1
  have h2 := congrArg (fun p => (derivative p).eval a) e1
  simp only [eval_mul, eval_sub, eval_X, eval_C, derivative_mul, derivative_sub, derivative_X,
    derivative_C, eval_add, sub_zero, one_mul] at h1 h2
  have aux_sym_4030 : ((a - aux_sym_10735 T) ^ 2 * (aux_decl_328 l C T).eval a = (aux_sym_10647 l C).eval a ∧
      2 * (a - aux_sym_10735 T) * (aux_decl_328 l C T).eval a + (a - aux_sym_10735 T) ^ 2 * (derivative (aux_decl_328 l C T)).eval a =
        (derivative (aux_sym_10647 l C)).eval a) ∨ (f l).eval (aux_sym_10735 T) = 0 := by
    by_cases hn : -T = T
    · exact Or.inr (eval_eq_zero_lem_10 l T hn)
    · left
      have e2 := poly_eq_lem_194 l C T hT hn
      have h3 := congrArg (eval a) e2
      have h4 := congrArg (fun p => (derivative p).eval a) e2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h3
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, mul_one,
        Nat.cast_ofNat] at h4
      refine ⟨h3, ?_⟩
      linear_combination h4
  obtain ⟨r1, r2⟩ := aux_eq_lem_5683 _ _ _ _ _ _ _ ((derivative (f l)).eval (aux_sym_10735 T)) ((f l).eval (aux_sym_10735 T)) hu
    h1 h2 aux_sym_4030
  refine ⟨?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C]
    linear_combination r1
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C]
    linear_combination r2

theorem eval_eq_lem_22 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (a : aux_sym_1797)
    (ha : ∀ T ∈ (aux_lem_24202 l C).toFinset, a - aux_sym_10735 T ≠ 0) :
    (aux_sym_2030 l C).eval a = (aux_sym_10647 l C).eval a * (aux_sym_4028 l C a - aux_sym_4028 l C 0) ∧
      (derivative (aux_sym_2030 l C)).eval a =
        (derivative (aux_sym_10647 l C)).eval a * (aux_sym_4028 l C a - aux_sym_4028 l C 0) + (aux_sym_10647 l C).eval a * aux_sym_237 l C a := by
  have key := fun T hT => poly_eval_lem_3 l C a T hT (ha T hT)
  constructor
  · rw [aux_sym_2030, eval_add, eval_finsetSum, Finset.sum_congr rfl (fun T hT => (key T hT).1),
      ← Finset.mul_sum]
    simp only [eval_mul, eval_sub, eval_X, eval_C, aux_sym_4028]
    ring
  · rw [aux_sym_2030, derivative_add, derivative_sum, eval_add, eval_finsetSum,
      Finset.sum_congr rfl (fun T hT => (key T hT).2), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, aux_sym_4028, aux_sym_237, sub_zero, one_mul]
    ring

theorem aux_sym_7025 (l : aux_sym_1797) (hl : l ≠ 0) : -aux_sym_390 l hl = aux_sym_390 l hl := by
  rw [aux_sym_390, Point.neg_some, Point.some.injEq, WeierstrassPolyNs3.aux_eq_lem_11318]
  simp

theorem aux_eq_lem_5590 (l : aux_sym_1797) (P : (aux_sym_7379 l).toAffine.Point) : V.aux_sym_3429 (-P) = -V.aux_sym_3429 P := by
  rcases P with _ | ⟨x, y, h⟩
  · show V.aux_sym_3429 (-(0 : (aux_sym_7379 l).toAffine.Point)) = -V.aux_sym_3429 (0 : (aux_sym_7379 l).toAffine.Point)
    rw [neg_zero]
    show (0 : aux_sym_1797) = -0
    simp
  · rw [Point.neg_some]
    simp [V.aux_sym_3429, aux_sym_7379]

theorem aux_eq_lem_10273 (l : aux_sym_1797) (P : (aux_sym_7379 l).toAffine.Point) (h : V.aux_sym_3429 P = 0) : -P = P := by
  rcases P with _ | ⟨x, y, hh⟩
  · rfl
  · simp only [V.aux_sym_3429] at h
    subst h
    rw [Point.neg_some, Point.some.injEq, WeierstrassPolyNs3.aux_eq_lem_11318]
    simp

theorem aux_sym_4988 (l : aux_sym_1797) (P Q : (aux_sym_7379 l).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : aux_sym_10735 P = aux_sym_10735 Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x1, aux_sym_2778, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨aux_sym_9368, y2, h2⟩
  · exact absurd rfl hQ
  simp only [aux_sym_10735] at h
  subst h
  rcases Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | rfl
  · left; rfl
  · right; rw [Point.neg_some]

theorem aux_eq_lem_5140 (l : aux_sym_1797) (P : (aux_sym_7379 l).toAffine.Point) : aux_sym_10735 (V.aux_sym_10091 l aux_sym_1797 P) = aux_sym_10735 P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem aux_eq_lem_6654 (l : aux_sym_1797) (P : (aux_sym_7379 l).toAffine.Point) : V.aux_sym_3429 (V.aux_sym_10091 l aux_sym_1797 P) = V.aux_sym_3429 P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem aux_injective_lem_22 (l : aux_sym_1797) : Function.Injective (V.aux_sym_10091 l aux_sym_1797) := Point.map_injective _

theorem sum_eq_zero_lem_20 (l : aux_sym_1797) (hl : l ≠ 0) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), V.aux_sym_3429 (aux_sym_390 l hl + T) = 0 := by
  have hb : Set.BijOn (fun T : (aux_sym_7379 l).toAffine.Point => -T) (C : Set _) (C : Set _) :=
    ⟨fun T hT => C.neg_mem hT, fun a _ b _ h => neg_injective h,
      fun T hT => ⟨-T, C.neg_mem hT, neg_neg T⟩⟩
  have e := finsum_mem_eq_of_bijOn (f := fun T => V.aux_sym_3429 (aux_sym_390 l hl + -T))
    (g := fun T => V.aux_sym_3429 (aux_sym_390 l hl + T)) _ hb (fun T _ => rfl)
  have h2 : ∀ T, V.aux_sym_3429 (aux_sym_390 l hl + -T) = -V.aux_sym_3429 (aux_sym_390 l hl + T) := fun T => by
    rw [← aux_eq_lem_5590, neg_add, aux_sym_7025]
  simp only [h2] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_neg_distrib] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have e' : (2 : aux_sym_1797) * ∑ T ∈ (Set.toFinite (C : Set (aux_sym_7379 l).toAffine.Point)).toFinset,
      V.aux_sym_3429 (aux_sym_390 l hl + T) = 0 := by linear_combination -e
  exact (mul_eq_zero.mp e').resolve_left two_ne_zero

theorem alg_hom_eq_lem_93 (x : aux_sym_1797) : algebraMap aux_sym_1797 aux_sym_1797 x = x := rfl

theorem sum_ne_zero_lem_6 (l : aux_sym_1797) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (he : aux_sym_390 l hl ∉ C) (U : (aux_sym_7379 l).toAffine.Point) (hU : U ∈ C) :
    (∀ T ∈ (aux_lem_24202 l C).toFinset, aux_sym_10735 (aux_sym_390 l hl + U) - aux_sym_10735 T ≠ 0) ∧
      aux_sym_4028 l C (aux_sym_10735 (aux_sym_390 l hl + U)) =
        ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), aux_sym_10735 (aux_sym_390 l hl + T) -
          ∑ T ∈ (aux_lem_24202 l C).toFinset, aux_sym_10735 T ∧
      (-U ≠ U → aux_sym_237 l C (aux_sym_10735 (aux_sym_390 l hl + U)) = 0) := by
  have hSC : ∀ T ∈ C, V.aux_sym_10091 l aux_sym_1797 (aux_sym_390 l hl + U) ≠ V.aux_sym_10091 l aux_sym_1797 T := by
    intro T hT h
    apply he
    have h' := aux_injective_lem_22 l h
    have : aux_sym_390 l hl = T - U := by rw [← h']; abel
    rw [this]
    exact C.sub_mem hT hU
  obtain ⟨-, key⟩ := aux_sym_4228 l C _ hSC
  have ha : ∀ T ∈ (aux_lem_24202 l C).toFinset, aux_sym_10735 (aux_sym_390 l hl + U) - aux_sym_10735 T ≠ 0 := by
    intro T hT
    have := (key T hT).1
    simpa only [aux_eq_lem_5140, alg_hom_eq_lem_93] using this
  have hrep := alg_hom_eval_mem_lem l C (aux_sym_10735 (V.aux_sym_10091 l aux_sym_1797 (aux_sym_390 l hl + U))) (fun T hT => (key T hT).1)
  have ev := hrep.eval_lem_2
  have hx := alg_hom_eval_mem_lem_2 l hl h1 C _ hSC
  have hy := V.aux_lem_6843 aux_sym_1797 l hl h1 C aux_sym_1797 _ hSC
  have tr : ∀ {M : Type} [AddCommMonoid M] (g : (aux_sym_7379 l).toAffine.Point → M),
      ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), g (aux_sym_390 l hl + U + T) =
        ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), g (aux_sym_390 l hl + T) := by
    intro M _ g
    have := sum_mem_lem_27 l C U hU (fun P => g (aux_sym_390 l hl + P))
    simpa [add_assoc] using this
  have h_step_43592 : ∀ T, V.aux_sym_10091 l aux_sym_1797 (aux_sym_390 l hl + U) + V.aux_sym_10091 l aux_sym_1797 T = V.aux_sym_10091 l aux_sym_1797 (aux_sym_390 l hl + U + T) :=
    fun T => (map_add _ _ _).symm
  simp only [h_step_43592, aux_eq_lem_5140, aux_eq_lem_6654, alg_hom_eq_lem_93] at ev hx hy
  rw [tr (fun P => aux_sym_10735 P)] at hx
  rw [tr (fun P => V.aux_sym_3429 P), sum_eq_zero_lem_20] at hy
  refine ⟨ha, ?_, ?_⟩
  · rw [← hx, ev.1, aux_sym_4028]
  · intro hn
    have hy0 : V.aux_sym_3429 (aux_sym_390 l hl + U) ≠ 0 := by
      intro h0
      apply hn
      have := aux_eq_lem_10273 l _ h0
      rw [neg_add, aux_sym_7025] at this
      exact add_left_cancel this
    rw [ev.2] at hy
    have := (mul_eq_zero.mp hy).resolve_left hy0
    rw [← this, aux_sym_237]

theorem prod_ne_zero_lem_10 (l : aux_sym_1797) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point)
    [Finite C] (he : aux_sym_390 l hl ∉ C) :
    (∀ T ∈ (aux_lem_24202 l C).toFinset, 0 - aux_sym_10735 T ≠ 0) ∧
    aux_sym_237 l C 0 * ∏ T ∈ (aux_lem_24202 l C).toFinset, (0 - aux_sym_10735 T) =
      ∏ T ∈ (aux_lem_24202 l C).toFinset, (0 - aux_sym_10735 (aux_sym_390 l hl + T)) := by
  set aux_sym_2554 := (Set.toFinite (C : Set (aux_sym_7379 l).toAffine.Point)).toFinset with h_step_2377
  have hCf : ∀ U, U ∈ aux_sym_2554 ↔ U ∈ C := by simp [aux_sym_2554]
  have hCs : aux_sym_2554.erase 0 = (aux_lem_24202 l C).toFinset := by
    ext T
    rw [Finset.mem_erase, hCf, aux_iff_lem_1988, and_comm]
  have hx0 : aux_sym_10735 (aux_sym_390 l hl + 0) = 0 := by rw [add_zero]; rfl
  obtain ⟨ha0, aux_sym_10642, -⟩ := sum_ne_zero_lem_6 l hl h1 C he 0 C.zero_mem
  rw [hx0] at ha0 aux_sym_10642
  obtain ⟨h_step_16576, aux_sym_8921⟩ := poly_card_eq_lem l C
  have hpn0 : aux_sym_2030 l C ≠ 0 := h_step_16576.ne_zero
  set g : (aux_sym_7379 l).toAffine.Point → aux_sym_1797 := fun U => aux_sym_10735 (aux_sym_390 l hl + U) with hg
  have h_step_10306 : ∀ U ∈ C, aux_sym_390 l hl + U ≠ 0 := by
    intro U hU h
    apply he
    rw [eq_neg_of_add_eq_zero_left h]
    exact C.neg_mem hU
  have hle : aux_sym_2554.val.map g ≤ (aux_sym_2030 l C).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots, Multiset.count_map]
    by_cases hex : ∃ aux_sym_7338 ∈ C, a = g aux_sym_7338
    · obtain ⟨aux_sym_7338, h_step_23455, rfl⟩ := hex
      obtain ⟨haU, hvU, h_step_34755⟩ := sum_ne_zero_lem_6 l hl h1 C he aux_sym_7338 h_step_23455
      have hpe := eval_eq_lem_22 l C (g aux_sym_7338) haU
      have aux_sym_5102 : (aux_sym_2030 l C).IsRoot (g aux_sym_7338) := by
        rw [IsRoot, hpe.1, hg]
        simp only
        rw [hvU, ← aux_sym_10642, sub_self, mul_zero]
      have hsub : aux_sym_2554.filter (fun U => g aux_sym_7338 = g U) ⊆ {aux_sym_7338, -aux_sym_7338} := by
        intro U hU
        rw [Finset.mem_filter, hCf] at hU
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases aux_sym_4988 l _ _ (h_step_10306 U hU.1) (h_step_10306 aux_sym_7338 h_step_23455) hU.2.symm with h | h
        · exact Or.inl (add_left_cancel h)
        · rw [neg_add, aux_sym_7025] at h
          exact Or.inr (add_left_cancel h)
      have hc : (Multiset.filter (fun U => g aux_sym_7338 = g U) aux_sym_2554.val).card ≤ ({aux_sym_7338, -aux_sym_7338} : Finset _).card :=
        Finset.card_le_card hsub
      by_cases hn : -aux_sym_7338 = aux_sym_7338
      · rw [hn, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hc
        exact hc.trans ((rootMultiplicity_pos hpn0).mpr aux_sym_5102)
      · rw [Finset.card_pair (fun h => hn h.symm)] at hc
        have aux_sym_2511 : (derivative (aux_sym_2030 l C)).IsRoot (g aux_sym_7338) := by
          rw [IsRoot, hpe.2, hg]
          simp only
          rw [hvU, ← aux_sym_10642, sub_self, mul_zero, h_step_34755 hn, mul_zero, add_zero]
        exact hc.trans ((one_lt_rootMultiplicity_iff_isRoot hpn0).mpr ⟨aux_sym_5102, aux_sym_2511⟩)
    · have : Multiset.filter (fun U => a = g U) aux_sym_2554.val = 0 := by
        rw [Multiset.filter_eq_nil]
        intro U hU h
        exact hex ⟨U, (hCf U).mp hU, h⟩
      rw [this]
      exact Nat.zero_le _
  have h_step_18268 : (0 : (aux_sym_7379 l).toAffine.Point) ∈ aux_sym_2554 := (hCf 0).mpr C.zero_mem
  have h_step_54796 : aux_sym_2554.card = (aux_lem_24202 l C).toFinset.card + 1 := by
    rw [← hCs, Finset.card_erase_of_mem h_step_18268]
    have := Finset.card_pos.mpr ⟨0, h_step_18268⟩
    omega
  have hroots : aux_sym_2554.val.map g = (aux_sym_2030 l C).roots :=
    Multiset.eq_of_le_of_card_le hle
      (by rw [Multiset.card_map, Finset.card_val, h_step_54796, ← aux_sym_8921]; exact card_roots' _)
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_16576
    (by rw [← hroots, Multiset.card_map, Finset.card_val, h_step_54796, aux_sym_8921])
  rw [← hroots, Multiset.map_map] at hfac
  have aux_sym_8200 : (Multiset.map ((fun a => X - Polynomial.C a) ∘ g) aux_sym_2554.val).prod =
      X * ∏ T ∈ (aux_lem_24202 l C).toFinset, (X - Polynomial.C (g T)) := by
    change ∏ U ∈ aux_sym_2554, (X - Polynomial.C (g U)) = _
    rw [← Finset.mul_prod_erase aux_sym_2554 (fun U => X - Polynomial.C (g U)) h_step_18268, hCs]
    simp only [hg, hx0, map_zero, sub_zero]
  refine ⟨ha0, ?_⟩
  have hd := (eval_eq_lem_22 l C 0 ha0).2
  rw [← hfac, aux_sym_8200, sub_self, mul_zero, zero_add, eval_lem_3] at hd
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
    eval_prod, eval_sub, eval_C] at hd
  rw [mul_comm, ← hd]

end

end aux_sym_8266.C.AuxNs975

namespace aux_sym_8266.C

open Polynomial aux_sym_8266.V.WeierstrassPolyNs4 aux_sym_8266.C.AuxNs975

theorem aux_lem_23291 : sumDef_61 := by
  intro aux_sym_1797 _ _ _ l hl h1 C _ he
  obtain ⟨ha0, hm⟩ := prod_ne_zero_lem_10 l hl h1 C he
  have aux_sym_8036 : ∀ T ∈ (aux_lem_24202 l C).toFinset, aux_sym_10735 T ≠ 0 := fun T hT h =>
    ha0 T hT (by rw [h, sub_zero])
  have h_step_14244 : ∀ T ∈ (aux_lem_24202 l C).toFinset, aux_sym_10735 (T + aux_sym_390 l hl) = l / aux_sym_10735 T := by
    intro T hT
    rw [aux_iff_lem_1988] at hT
    exact aux_lem_21575 aux_sym_1797 l hl h1 T hT.2 (fun h => he (h ▸ hT.1))
  have hD : ∏ T ∈ (aux_lem_24202 l C).toFinset, (0 - aux_sym_10735 T) ≠ 0 := Finset.prod_ne_zero_iff.mpr ha0
  have hw : aux_sym_237 l C 0 = ∏ T ∈ (aux_lem_24202 l C).toFinset, (l / aux_sym_10735 T ^ 2) := by
    rw [eq_div_of_mul_eq hD hm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [add_comm, h_step_14244 T hT]
    have := aux_sym_8036 T hT
    field_simp
    ring
  rw [AuxNs975.aux_eq_lem_12113, ← hw, aux_sym_237, finsum_mem_eq_finite_toFinset_sum _ (aux_lem_24202 l C), aux_lem_198]
  have key : ∀ T ∈ (aux_lem_24202 l C).toFinset,
      l * (-((derivative (f l)).eval (aux_sym_10735 T) / (0 - aux_sym_10735 T) ^ 2) - 4 * (f l).eval (aux_sym_10735 T) / (0 - aux_sym_10735 T) ^ 3) =
        l + (2 * aux_decl_67 l * aux_sym_10735 (T + aux_sym_390 l hl) + 3 * aux_sym_10735 (T + aux_sym_390 l hl) ^ 2) := by
    intro T hT
    rw [h_step_14244 T hT, eval_eq_lem_71, eval_eq_lem_97, aux_decl_67]
    have := aux_sym_8036 T hT
    field_simp
    ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

end aux_sym_8266.C
