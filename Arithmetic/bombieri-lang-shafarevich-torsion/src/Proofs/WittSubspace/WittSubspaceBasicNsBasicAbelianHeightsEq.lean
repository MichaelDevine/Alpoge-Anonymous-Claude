import Mathlib
import Proofs.AbelianHeights.VAbs186
import Proofs.WittSubspace.WittSubspaceNs956InfPlaceFin
import Proofs.WittSubspace.GInfPlaceProd

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.V.WittSubspaceBasicNs

open Polynomial WeierstrassCurve.Affine NumberField Height

noncomputable section

section Basic

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma abelian_heights_eq_lem_416 (l x : F) : (f l).eval x = x * (x - 1) * (x - l) := by
  simp [f]

lemma deriv_ncard_le_lem (l x : F) : (derivative (f l)).eval x = 3 * x ^ 2 + 2 * polynomial_rings_le_lem_2 l * x + l := by
  simp [f, polynomial_rings_le_lem_2, derivative_mul]
  ring

lemma ncard_le_lem_116 (l : F) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    (abelianHeightsDef_522 l C).ncard ≤ nat_deg_exists_lem l C := by
  unfold nat_deg_exists_lem
  calc (abelianHeightsDef_522 l C).ncard ≤ (C : Set (CoreArithmeticNs2748 l).toAffine.Point).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    _ = Nat.card C := (Nat.card_coe_set_eq _).symm

lemma abelian_heights_finite_lem_8 (l : F) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    (abelianHeightsDef_522 l C).Finite :=
  (Set.toFinite (C : Set (CoreArithmeticNs2748 l).toAffine.Point)).sdiff

lemma val_lt_lem_2 (l : F) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] : 0 < nat_deg_exists_lem l C :=
  Nat.card_pos

lemma witt_subspace_eq_zero_lem_122 (l : F) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    {T : (CoreArithmeticNs2748 l).toAffine.Point} (hT : T ∈ C) : nat_deg_exists_lem l C • T = 0 := by
  have h := congrArg Subtype.val (card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩))
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  exact h

end Basic

section Sums

variable {F : Type} [Field F]

lemma ncard_sum_le_lem_2 (w : AbsoluteValue F ℝ) {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F)
    (B : ℝ) (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ s.ncard * B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs, Set.ncard_eq_toFinset_card s hs]
  calc w (∑ i ∈ hs.toFinset, g i) ≤ ∑ i ∈ hs.toFinset, w (g i) := w.sum_le _ _
    _ ≤ ∑ i ∈ hs.toFinset, B := Finset.sum_le_sum (fun i hi => hB i (hs.mem_toFinset.mp hi))
    _ = hs.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma sum_le_lem_330 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_induction _ (fun z => w z ≤ B)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) (by simpa using hB0)
    (fun i hi => hB i (hs.mem_toFinset.mp hi))

lemma witt_subspace_le_lem_1334 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a + b) ≤ B :=
  (hna a b).trans (max_le ha hb)

lemma witt_subspace_le_lem_360 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact witt_subspace_le_lem_1334 w hna ha (by rwa [AbsoluteValue.map_neg])

lemma witt_subspace_le_lem_964 (w : AbsoluteValue F ℝ) {a b : F} {A B : ℝ} (ha : w a ≤ A) (hb : w b ≤ B)
    (hA : 0 ≤ A) : w (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (w.nonneg _) hA

lemma abelian_heights_le_lem_990 (w : AbsoluteValue F ℝ) {a : F} {A : ℝ} (ha : w a ≤ A) (k : ℕ) :
    w (a ^ k) ≤ A ^ k := by
  rw [map_pow]
  exact pow_le_pow_left₀ (w.nonneg _) ha k

lemma witt_subspace_le_lem_818 (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) [k.AtLeastTwo]
    {a : F} {B : ℝ} (ha : w a ≤ B) : w ((OfNat.ofNat k : F) * a) ≤ B := by
  have h : w ((k : F) * a) ≤ B := by
    rw [map_mul]
    calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
      _ = B := one_mul B
  exact h

lemma witt_subspace_le_lem_1014 (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) {a : F} {B : ℝ}
    (ha : w a ≤ B) : w ((k : F) * a) ≤ B := by
  rw [map_mul]
  calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
    _ = B := one_mul B

end Sums

def IsWittSubspaceNeZeroPred4 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation towerBound Γ₀) (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (T : (CoreArithmeticNs2748 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (wittSubspaceDef_1026 T) * v (n : towerBound) ^ 2 ≤ max 1 (v l)

def IsFinPlaceNormNeZeroPred : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (CoreArithmeticNs2748 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖wittSubspaceDef_1026 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

section WittSubspaceNs360

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

def polynomialRingsDef_4 (w : FinitePlace F) : Valuation F NNReal where
  toFun x := ⟨w x, w.val.nonneg x⟩
  map_zero' := NNReal.eq (map_zero w)
  map_one' := NNReal.eq (map_one w)
  map_mul' x y := NNReal.eq (map_mul w x y)
  map_add_le_max' x y := by
    have h : w (x + y) ≤ max (w x) (w y) := w.add_le x y
    rcases le_total (w x) (w y) with hxy | hxy
    · have h2 : w (x + y) ≤ w y := h.trans (max_eq_right hxy).le
      exact le_max_of_le_right (NNReal.coe_le_coe.mp h2)
    · have h2 : w (x + y) ≤ w x := h.trans (max_eq_left hxy).le
      exact le_max_of_le_left (NNReal.coe_le_coe.mp h2)

lemma fin_place_ne_zero_lem_10 (w : FinitePlace F) (x : F) : ((polynomialRingsDef_4 w x : NNReal) : ℝ) = w x := rfl

lemma witt_subspace_le_of_fin_place_lem (hC : IsWittSubspaceNeZeroPred4) (w : FinitePlace F) {l : F} (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1)
    {T : (CoreArithmeticNs2748 l).toAffine.Point} {n : ℕ} (hn : 0 < n) (h_le_hyp_8126 : n • T = 0) (hT : T ≠ 0) :
    w (wittSubspaceDef_1026 T) * w (n : F) ^ 2 ≤ max 1 (w l) := by
  have h := NNReal.coe_le_coe.mpr (hC F NNReal (polynomialRingsDef_4 w) l h_ne_zero_hyp_608 val_fld_1682 T n hn h_le_hyp_8126 hT)
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_max, NNReal.coe_one, fin_place_ne_zero_lem_10] at h
  exact h

lemma convex_measure_le_lem_14 {K : Type} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (T : W₁.toAffine.Point) (n : ℕ) :
    ∃ T' : W₂.toAffine.Point, wittSubspaceDef_1026 T' = wittSubspaceDef_1026 T ∧ (n • T = 0 → n • T' = 0) ∧ (T ≠ 0 → T' ≠ 0) := by
  subst h
  exact ⟨T, rfl, id, id⟩

lemma witt_subspace_eq_lem_1064 (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    (T : (CoreArithmeticNs2748 l).toAffine.Point) : wittSubspaceDef_1026 (complexAnalyticDef_134 l L T) = algebraMap F L (wittSubspaceDef_1026 T) := by
  cases T with
  | zero => simp [wittSubspaceDef_1026, complexAnalyticDef_134]; rfl
  | some x y h => rfl

lemma witt_subspace_ne_zero_lem_240 (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    {T : (CoreArithmeticNs2748 l).toAffine.Point} (hT : T ≠ 0) : complexAnalyticDef_134 l L T ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h => exact Point.some_ne_zero _

lemma witt_subspace_le_of_inf_place_lem (hC : IsFinPlaceNormNeZeroPred) (w : InfinitePlace F) {l : F} (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1)
    {T : (CoreArithmeticNs2748 l).toAffine.Point} {n : ℕ} (hn : 0 < n) (h_le_hyp_8126 : n • T = 0) (hT : T ≠ 0) :
    w (wittSubspaceDef_1026 T) ≤ 15 * (n : ℝ) ^ 2 * max 1 (w l) := by
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  have hE : (CoreArithmeticNs2748 l).baseChange ℂ = CoreArithmeticNs2748 (w.embedding l) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, CoreArithmeticNs2748, polynomial_rings_le_lem_2,
      RingHom.algebraMap_toAlgebra, map_zero, map_neg, map_add, map_one]
  obtain ⟨T', hx', hn', hT'⟩ := convex_measure_le_lem_14 hE (complexAnalyticDef_134 l ℂ T) n
  have h0 : w.embedding l ≠ 0 := (_root_.map_ne_zero _).mpr h_ne_zero_hyp_608
  have h1 : w.embedding l ≠ 1 := by
    intro h
    apply val_fld_1682
    apply w.embedding.injective
    rw [h, map_one]
  have hnb : n • complexAnalyticDef_134 l ℂ T = 0 := by rw [← map_nsmul, h_le_hyp_8126, map_zero]
  have hc := hC (w.embedding l) h0 h1 T' n hn (hn' hnb) (hT' (witt_subspace_ne_zero_lem_240 l ℂ hT))
  rw [hx', witt_subspace_eq_lem_1064, RingHom.algebraMap_toAlgebra, w.norm_embedding_eq, w.norm_embedding_eq] at hc
  exact hc

end WittSubspaceNs360

section ConvexMeasureNs240

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
  (l : F) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point)

lemma matrix_linear_eq_lem_6592 (hn : (nat_deg_exists_lem l C : F) ≠ 0) :
    P l C = (polynomial_rings_le_lem_2 l - 3 * matrixLinearDef_1608 l C) * (3 * (nat_deg_exists_lem l C : F))⁻¹ + l := by
  unfold P p
  field_simp

lemma witt_subspace_eq_lem_1006 (hn : (nat_deg_exists_lem l C : F) ≠ 0) :
    Q l C = (polynomial_rings_le_lem_2 l ^ 2 - 3 * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C)) * ((3 * (nat_deg_exists_lem l C : F))⁻¹) ^ 2 := by
  unfold Q
  field_simp
  ring

lemma witt_subspace_eq_lem_1032 (hn : (nat_deg_exists_lem l C : F) ≠ 0) :
    R l C = (2 * polynomial_rings_le_lem_2 l ^ 3 - 9 * (polynomial_rings_le_lem_2 l * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C)) -
        27 * (4 * (polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C) + 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C)) * (6 * (nat_deg_exists_lem l C : F))⁻¹ *
        ((3 * (nat_deg_exists_lem l C : F))⁻¹) ^ 2 := by
  unfold R
  field_simp
  ring

end ConvexMeasureNs240

section h_step_hyp_49762

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma witt_subspace_le_lem_152 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) (l : F) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (X ι : ℝ) (hX : 1 ≤ X) (hι : 1 ≤ ι) (hl : w l ≤ X) (hx : ∀ T ∈ abelianHeightsDef_522 l C, w (wittSubspaceDef_1026 T) ≤ X)
    (h_step_hyp_31410 : w ((3 * (nat_deg_exists_lem l C : F))⁻¹) ≤ ι) (h_step_hyp_14208 : w ((6 * (nat_deg_exists_lem l C : F))⁻¹) ≤ ι)
    (core_arithmetic_le_lem_1142 : (nat_deg_exists_lem l C : F) ≠ 0) :
    w (P l C) ≤ X * ι ∧ w (Q l C) ≤ X ^ 2 * ι ^ 2 ∧ w (R l C) ≤ X ^ 3 * ι ^ 3 := by
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have abelianHeightsDef_260 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have matrix_linear_eq_lem_2406 : w (polynomial_rings_le_lem_2 l) ≤ X := by
    unfold polynomial_rings_le_lem_2
    rw [AbsoluteValue.map_neg]
    exact witt_subspace_le_lem_1334 w hna abelianHeightsDef_260 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ T ∈ abelianHeightsDef_522 l C, w ((derivative (f l)).eval (wittSubspaceDef_1026 T)) ≤ X ^ 2 := by
    intro T hT
    have h_step_hyp_16180 := hx T hT
    rw [deriv_ncard_le_lem]
    refine witt_subspace_le_lem_1334 w hna (witt_subspace_le_lem_1334 w hna ?_ ?_) (hl.trans hX2)
    · exact witt_subspace_le_lem_818 w hint 3 (abelian_heights_le_lem_990 w h_step_hyp_16180 2)
    · exact (witt_subspace_le_lem_964 w (witt_subspace_le_lem_818 w hint 2 matrix_linear_eq_lem_2406) h_step_hyp_16180 h_step_hyp_61424).trans_eq (by ring)
  have hf : ∀ T ∈ abelianHeightsDef_522 l C, w ((f l).eval (wittSubspaceDef_1026 T)) ≤ X ^ 3 := by
    intro T hT
    have h_step_hyp_16180 := hx T hT
    rw [abelian_heights_eq_lem_416]
    exact (witt_subspace_le_lem_964 w (witt_subspace_le_lem_964 w h_step_hyp_16180 (witt_subspace_le_lem_360 w hna h_step_hyp_16180 abelianHeightsDef_260) h_step_hyp_61424) (witt_subspace_le_lem_360 w hna h_step_hyp_16180 hl)
      (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ abelianHeightsDef_522 l C,
      w (2 * (f l).eval (wittSubspaceDef_1026 T) + wittSubspaceDef_1026 T * (derivative (f l)).eval (wittSubspaceDef_1026 T)) ≤ X ^ 3 := by
    intro T hT
    refine witt_subspace_le_lem_1334 w hna (witt_subspace_le_lem_818 w hint 2 (hf T hT)) ?_
    exact (witt_subspace_le_lem_964 w (hx T hT) (hf' T hT) h_step_hyp_61424).trans_eq (by ring)
  have hsx : w (matrixLinearDef_1608 l C) ≤ X := sum_le_lem_330 w hna (abelian_heights_finite_lem_8 l C) _ X h_step_hyp_61424 hx
  have core_arithmetic_eq_lem_1284 : w (lin_indep_iff_of_mvpoly_poly_lem l C) ≤ X ^ 2 :=
    sum_le_lem_330 w hna (abelian_heights_finite_lem_8 l C) _ _ (by positivity) hf'
  have polynomial_rings_eq_lem_2624 : w (matrix_linear_iff_of_mvpoly_poly_lem_2 l C) ≤ X ^ 3 :=
    sum_le_lem_330 w hna (abelian_heights_finite_lem_8 l C) _ _ (by positivity) ht
  have h_mem_hyp_1610 : w (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C) ≤ X ^ 2 := witt_subspace_le_lem_360 w hna (hl.trans hX2) (witt_subspace_le_lem_818 w hint 5 core_arithmetic_eq_lem_1284)
  refine ⟨?_, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_6592 l C core_arithmetic_le_lem_1142]
    refine witt_subspace_le_lem_1334 w hna (witt_subspace_le_lem_964 w (witt_subspace_le_lem_360 w hna matrix_linear_eq_lem_2406 (witt_subspace_le_lem_818 w hint 3 hsx)) h_step_hyp_31410 h_step_hyp_61424) ?_
    exact hl.trans (le_mul_of_one_le_right h_step_hyp_61424 hι)
  · rw [witt_subspace_eq_lem_1006 l C core_arithmetic_le_lem_1142]
    exact witt_subspace_le_lem_964 w (witt_subspace_le_lem_360 w hna (abelian_heights_le_lem_990 w matrix_linear_eq_lem_2406 2) (witt_subspace_le_lem_818 w hint 3 h_mem_hyp_1610))
      (abelian_heights_le_lem_990 w h_step_hyp_31410 2) (by positivity)
  · rw [witt_subspace_eq_lem_1032 l C core_arithmetic_le_lem_1142]
    have e1 : w (2 * polynomial_rings_le_lem_2 l ^ 3) ≤ X ^ 3 := witt_subspace_le_lem_818 w hint 2 (abelian_heights_le_lem_990 w matrix_linear_eq_lem_2406 3)
    have e2 : w (9 * (polynomial_rings_le_lem_2 l * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C))) ≤ X ^ 3 :=
      witt_subspace_le_lem_818 w hint 9 ((witt_subspace_le_lem_964 w matrix_linear_eq_lem_2406 h_mem_hyp_1610 h_step_hyp_61424).trans_eq (by ring))
    have matrix_linear_eq_lem_9940 : w (27 * (4 * (polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C) + 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C)) ≤ X ^ 3 :=
      witt_subspace_le_lem_818 w hint 27 (witt_subspace_le_lem_1334 w hna (witt_subspace_le_lem_818 w hint 4
        ((witt_subspace_le_lem_964 w matrix_linear_eq_lem_2406 core_arithmetic_eq_lem_1284 h_step_hyp_61424).trans_eq (by ring))) (witt_subspace_le_lem_818 w hint 7 polynomial_rings_eq_lem_2624))
    have hA := witt_subspace_le_lem_360 w hna (witt_subspace_le_lem_360 w hna e1 e2) matrix_linear_eq_lem_9940
    exact (witt_subspace_le_lem_964 w (witt_subspace_le_lem_964 w hA h_step_hyp_14208 (by positivity)) (abelian_heights_le_lem_990 w h_step_hyp_31410 2)
      (by positivity)).trans_eq (by ring)

end h_step_hyp_49762

section h_step_hyp_37442

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma witt_subspace_eq_lem_538 (w : AbsoluteValue F ℝ) (log_height_abs_le_lem : ∀ k : ℕ, w (k : F) = k) (k : ℕ) [k.AtLeastTwo]
    (a : F) : w ((OfNat.ofNat k : F) * a) = (OfNat.ofNat k : ℝ) * w a := by
  show w ((k : F) * a) = (k : ℝ) * w a
  rw [map_mul, log_height_abs_le_lem]

lemma witt_subspace_ne_zero_lem_258 (w : AbsoluteValue F ℝ) (a b : F) : w (a - b) ≤ w a + w b := by
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans_eq (by rw [AbsoluteValue.map_neg])

lemma witt_subspace_le_lem_88 (w : AbsoluteValue F ℝ) (log_height_abs_le_lem : ∀ k : ℕ, w (k : F) = k) (l : F)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X)
    (hx : ∀ T ∈ abelianHeightsDef_522 l C, w (wittSubspaceDef_1026 T) ≤ X) (core_arithmetic_le_lem_1142 : (nat_deg_exists_lem l C : F) ≠ 0) :
    w (P l C) ≤ 3 * X ∧ w (Q l C) ≤ 15 * X ^ 2 ∧ w (R l C) ≤ 110 * X ^ 3 := by
  set N : ℝ := (nat_deg_exists_lem l C : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_cast.mpr (val_lt_lem_2 l C)
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_le_hyp_8760 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have h_le_hyp_13694 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN1
  have h_le_hyp_8508 : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN1
  have h_le_hyp_9900 : w (nat_deg_exists_lem l C : F) = N := log_height_abs_le_lem _
  have hcard : ((abelianHeightsDef_522 l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncard_le_lem_116 l C
  have hsum : ∀ (g : (CoreArithmeticNs2748 l).toAffine.Point → F) (B : ℝ), 0 ≤ B → (∀ T ∈ abelianHeightsDef_522 l C, w (g T) ≤ B) →
      w (∑ᶠ T ∈ abelianHeightsDef_522 l C, g T) ≤ N * B := fun g B hB h =>
    (ncard_sum_le_lem_2 w (abelian_heights_finite_lem_8 l C) g B h).trans (mul_le_mul_of_nonneg_right hcard hB)
  have matrix_linear_eq_lem_2406 : w (polynomial_rings_le_lem_2 l) ≤ 2 * X := by
    unfold polynomial_rings_le_lem_2
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ T ∈ abelianHeightsDef_522 l C, w ((derivative (f l)).eval (wittSubspaceDef_1026 T)) ≤ 8 * X ^ 2 := by
    intro T hT
    have h_step_hyp_16180 := hx T hT
    rw [deriv_ncard_le_lem]
    have e1 := w.add_le (3 * wittSubspaceDef_1026 T ^ 2 + 2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 T) l
    have e2 := w.add_le (3 * wittSubspaceDef_1026 T ^ 2) (2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 T)
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 3, map_mul, witt_subspace_eq_lem_538 w log_height_abs_le_lem 2, map_pow] at e2
    have p1 : w (wittSubspaceDef_1026 T) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) h_step_hyp_16180 2
    have p2 : w (polynomial_rings_le_lem_2 l) * w (wittSubspaceDef_1026 T) ≤ (2 * X) * X := mul_le_mul matrix_linear_eq_lem_2406 h_step_hyp_16180 (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ T ∈ abelianHeightsDef_522 l C, w ((f l).eval (wittSubspaceDef_1026 T)) ≤ 4 * X ^ 3 := by
    intro T hT
    have h_step_hyp_16180 := hx T hT
    rw [abelian_heights_eq_lem_416]
    have witt_subspace_eq_lem_336 : w (wittSubspaceDef_1026 T - 1) ≤ 2 * X := by
      have := witt_subspace_ne_zero_lem_258 w (wittSubspaceDef_1026 T) 1
      rw [map_one] at this
      linarith
    have core_arithmetic_exists_lem_182 : w (wittSubspaceDef_1026 T - l) ≤ 2 * X := by
      have := witt_subspace_ne_zero_lem_258 w (wittSubspaceDef_1026 T) l
      linarith
    exact (witt_subspace_le_lem_964 w (witt_subspace_le_lem_964 w h_step_hyp_16180 witt_subspace_eq_lem_336 h_step_hyp_61424) core_arithmetic_exists_lem_182 (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ abelianHeightsDef_522 l C,
      w (2 * (f l).eval (wittSubspaceDef_1026 T) + wittSubspaceDef_1026 T * (derivative (f l)).eval (wittSubspaceDef_1026 T)) ≤ 16 * X ^ 3 := by
    intro T hT
    have e := w.add_le (2 * (f l).eval (wittSubspaceDef_1026 T)) (wittSubspaceDef_1026 T * (derivative (f l)).eval (wittSubspaceDef_1026 T))
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 2, map_mul] at e
    have p := mul_le_mul (hx T hT) (hf' T hT) (w.nonneg _) h_step_hyp_61424
    have := hf T hT
    nlinarith
  have hsx : w (matrixLinearDef_1608 l C) ≤ N * X := hsum _ X h_step_hyp_61424 hx
  have core_arithmetic_eq_lem_1284 : w (lin_indep_iff_of_mvpoly_poly_lem l C) ≤ N * (8 * X ^ 2) := hsum _ _ (by positivity) hf'
  have polynomial_rings_eq_lem_2624 : w (matrix_linear_iff_of_mvpoly_poly_lem_2 l C) ≤ N * (16 * X ^ 3) := hsum _ _ (by positivity) ht
  have h3 : w ((3 * (nat_deg_exists_lem l C : F))⁻¹) = (3 * N)⁻¹ := by
    rw [map_inv₀, witt_subspace_eq_lem_538 w log_height_abs_le_lem 3, h_le_hyp_9900]
  have core_arithmetic_eq_lem_23628 : w ((6 * (nat_deg_exists_lem l C : F))⁻¹) = (6 * N)⁻¹ := by
    rw [map_inv₀, witt_subspace_eq_lem_538 w log_height_abs_le_lem 6, h_le_hyp_9900]
  have h_mem_hyp_1610 : w (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C) ≤ X + 40 * N * X ^ 2 := by
    have := witt_subspace_ne_zero_lem_258 w l (5 * lin_indep_iff_of_mvpoly_poly_lem l C)
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 5] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_6592 l C core_arithmetic_le_lem_1142]
    have e1 := w.add_le ((polynomial_rings_le_lem_2 l - 3 * matrixLinearDef_1608 l C) * (3 * (nat_deg_exists_lem l C : F))⁻¹) l
    rw [map_mul, h3] at e1
    have e2 := witt_subspace_ne_zero_lem_258 w (polynomial_rings_le_lem_2 l) (3 * matrixLinearDef_1608 l C)
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 3] at e2
    have matrix_linear_eq_lem_9940 : w (polynomial_rings_le_lem_2 l - 3 * matrixLinearDef_1608 l C) * (3 * N)⁻¹ ≤ 2 * X := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [witt_subspace_eq_lem_1006 l C core_arithmetic_le_lem_1142, map_mul, map_pow, h3]
    have e1 := witt_subspace_ne_zero_lem_258 w (polynomial_rings_le_lem_2 l ^ 2) (3 * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C))
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 3, map_pow] at e1
    have p1 : w (polynomial_rings_le_lem_2 l) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (w.nonneg _) matrix_linear_eq_lem_2406 2
    have e2 : w (polynomial_rings_le_lem_2 l ^ 2 - 3 * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C)) ≤ 127 * N * X ^ 2 := by nlinarith
    have matrix_linear_eq_lem_9940 : 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 ≤ 15 * X ^ 2 := by
      rw [show 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 = 127 / 9 * X ^ 2 * N⁻¹ by field_simp; norm_num]
      have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have : 0 ≤ N⁻¹ := by positivity
      nlinarith
    calc _ ≤ 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ _ := matrix_linear_eq_lem_9940
  · rw [witt_subspace_eq_lem_1032 l C core_arithmetic_le_lem_1142, map_mul, map_mul, map_pow, h3, core_arithmetic_eq_lem_23628]
    have e1 := witt_subspace_ne_zero_lem_258 w (2 * polynomial_rings_le_lem_2 l ^ 3 - 9 * (polynomial_rings_le_lem_2 l * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C)))
      (27 * (4 * (polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C) + 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C))
    have e2 := witt_subspace_ne_zero_lem_258 w (2 * polynomial_rings_le_lem_2 l ^ 3) (9 * (polynomial_rings_le_lem_2 l * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C)))
    have matrix_linear_eq_lem_9940 := w.add_le (4 * (polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C)) (7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C)
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 27] at e1
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 2, witt_subspace_eq_lem_538 w log_height_abs_le_lem 9, map_pow, map_mul] at e2
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 4, witt_subspace_eq_lem_538 w log_height_abs_le_lem 7, map_mul] at matrix_linear_eq_lem_9940
    have p1 : w (polynomial_rings_le_lem_2 l) ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ (w.nonneg _) matrix_linear_eq_lem_2406 3
    have p2 : w (polynomial_rings_le_lem_2 l) * w (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C) ≤ (2 * X) * (X + 40 * N * X ^ 2) :=
      mul_le_mul matrix_linear_eq_lem_2406 h_mem_hyp_1610 (w.nonneg _) (by positivity)
    have core_arithmetic_ne_zero_lem_70 : w (polynomial_rings_le_lem_2 l) * w (lin_indep_iff_of_mvpoly_poly_lem l C) ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul matrix_linear_eq_lem_2406 core_arithmetic_eq_lem_1284 (w.nonneg _) (by positivity)
    have matrix_linear_eq_lem_662 : w (2 * polynomial_rings_le_lem_2 l ^ 3 - 9 * (polynomial_rings_le_lem_2 l * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C)) -
        27 * (4 * (polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C) + 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C)) ≤ 5506 * N * X ^ 3 := by nlinarith
    have matrix_linear_eq_lem_8308 : 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 ≤ 110 * X ^ 3 := by
      rw [show 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 = 5506 / 54 * X ^ 3 * (N ^ 2)⁻¹ by
        field_simp; norm_num]
      have : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
      have : 0 ≤ (N ^ 2)⁻¹ := by positivity
      have : 0 ≤ X ^ 3 := by positivity
      nlinarith
    calc _ ≤ 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 := by
          gcongr
      _ ≤ _ := matrix_linear_eq_lem_8308

end h_step_hyp_37442

section h_step_hyp_8980

lemma abelian_heights_le_lem_230 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (h_le_hyp_9416 : K ≤ 6 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (6 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h_norm_lt_hyp_22 : (16 : ℝ) * Real.log (6 * (n : ℝ)) = Real.log ((6 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [h_norm_lt_hyp_22]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul h_le_hyp_9416 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

lemma log_le_lem_958 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (h_le_hyp_9416 : K ≤ 2 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h_norm_lt_hyp_22 : (16 : ℝ) * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [h_norm_lt_hyp_22]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul h_le_hyp_9416 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma log_height_finrank_le_of_fin_place_lem (v : FinitePlace F) (k : ℕ) : v (k : F) ≤ 1 := by
  simpa using AbelianHeightsNs446.G.WittSubspaceNs956.witt_subspace_le_of_fin_place_lem_72 v (k : ℤ)

lemma log_height_finrank_log_le_lem_14 (l : F) :
    logHeight₁ (a l) ≤ 2 * logHeight₁ l + (Module.finrank ℚ F : ℝ) * Real.log 4 := by
  have e0 : a l = (2 * l * (l - 1))⁻¹ := by unfold a; rw [one_div]
  rw [e0, logHeight₁_inv]
  have h1 := logHeight₁_mul_le (2 * l) (l - 1)
  have h2 := logHeight₁_mul_le (2 : F) l
  have h3 := logHeight₁_sub_le l (1 : F)
  have h4 := logHeight₁_add_le (1 : F) 1
  rw [logHeight₁_one] at h3 h4
  rw [one_add_one_eq_two] at h4
  rw [totalWeight_eq_finrank] at h3 h4
  have h_le_hyp_5664 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h_le_hyp_5664]
  linarith

theorem witt_subspace_lt_lem_92 (h_step_hyp_35444 : IsWittSubspaceNeZeroPred4) (h_compact_hyp_6 : IsFinPlaceNormNeZeroPred) : LogHeightFinrankLogStruct6 := by
  intro F _ _ _ l h_ne_zero_hyp_608 val_fld_1682 C _
  have hn : 0 < nat_deg_exists_lem l C := val_lt_lem_2 l C
  have core_arithmetic_le_lem_1142 : (nat_deg_exists_lem l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (nat_deg_exists_lem l C : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 5 → F := ![l, 1, P l C, Q l C, R l C] with hy
  set c : ℝ := 400000 * (nat_deg_exists_lem l C : ℝ) ^ 6 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (nat_deg_exists_lem l C : ℝ) ^ 6 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 5),
      v (y i) ≤ max 1 (v l) ^ 3 * ((v ((6 * nat_deg_exists_lem l C : ℕ) : F))⁻¹) ^ 9 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    have hcast : ((6 * nat_deg_exists_lem l C : ℕ) : F) = 6 * (nat_deg_exists_lem l C : F) := by push_cast; ring
    rw [hcast]
    set ι := (v (6 * (nat_deg_exists_lem l C : F)))⁻¹ with hι
    have hpos : 0 < v (6 * (nat_deg_exists_lem l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) core_arithmetic_le_lem_1142)
    have hnpos : 0 < v (nat_deg_exists_lem l C : F) := FinitePlace.pos_iff.mpr core_arithmetic_le_lem_1142
    have h_lt_hyp_1244 : 0 < v (3 * (nat_deg_exists_lem l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) core_arithmetic_le_lem_1142)
    have h_le_hyp_10096 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      have := log_height_finrank_le_of_fin_place_lem v (6 * nat_deg_exists_lem l C)
      push_cast at this
      exact this
    have h_step_hyp_13416 : v (6 * (nat_deg_exists_lem l C : F)) ≤ v (3 * (nat_deg_exists_lem l C : F)) := by
      rw [show (6 : F) * (nat_deg_exists_lem l C : F) = 2 * (3 * (nat_deg_exists_lem l C : F)) by ring, map_mul]
      have := log_height_finrank_le_of_fin_place_lem v 2
      push_cast at this
      nlinarith [v.val.nonneg (3 * (nat_deg_exists_lem l C : F))]
    have h_step_hyp_3388 : v (6 * (nat_deg_exists_lem l C : F)) ≤ v (nat_deg_exists_lem l C : F) := by
      rw [map_mul]
      have := log_height_finrank_le_of_fin_place_lem v 6
      push_cast at this
      nlinarith [v.val.nonneg (nat_deg_exists_lem l C : F)]
    have h_step_hyp_31410 : v ((3 * (nat_deg_exists_lem l C : F))⁻¹) ≤ ι := by
      rw [map_inv₀, hι]; exact inv_anti₀ hpos h_step_hyp_13416
    have h_step_hyp_14208 : v ((6 * (nat_deg_exists_lem l C : F))⁻¹) ≤ ι := by rw [map_inv₀]
    have h_le_hyp_13910 : (v (nat_deg_exists_lem l C : F))⁻¹ ≤ ι := by rw [hι]; exact inv_anti₀ hpos h_step_hyp_3388
    have hx : ∀ T ∈ abelianHeightsDef_522 l C, v (wittSubspaceDef_1026 T) ≤ m * ι ^ 2 := by
      intro T hT
      have h := witt_subspace_le_of_fin_place_lem h_step_hyp_35444 v h_ne_zero_hyp_608 val_fld_1682 hn (witt_subspace_eq_zero_lem_122 l C hT.1) hT.2
      have h2 : v (wittSubspaceDef_1026 T) ≤ m * ((v (nat_deg_exists_lem l C : F))⁻¹) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
      exact h2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_le_hyp_13910 2) (by positivity))
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_le_hyp_10096)
    obtain ⟨hP, hQ, hR⟩ := witt_subspace_le_lem_152 v.val (fun x y => v.add_le x y) (log_height_finrank_le_of_fin_place_lem v) l C (m * ι ^ 2) ι
      hX h_le_hyp_10096 (hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_le_hyp_10096))) hx h_step_hyp_31410 h_step_hyp_14208 core_arithmetic_le_lem_1142
    have mon : ∀ a b : ℕ, a ≤ 3 → b ≤ 9 → m ^ a * ι ^ b ≤ m ^ 3 * ι ^ 9 := fun a b ha hb =>
      mul_le_mul (pow_le_pow_right₀ hm1 ha) (pow_le_pow_right₀ h_le_hyp_10096 hb) (by positivity)
        (by positivity)
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ m ^ 1 * ι ^ 0 by simpa using hlm).trans (mon 1 0 (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      simpa using mon 0 0 (by norm_num) (by norm_num)
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ m ^ 1 * ι ^ 3 by
        refine hP.trans_eq ?_; ring).trans (mon 1 3 (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ m ^ 2 * ι ^ 6 by
        refine hQ.trans_eq ?_; ring).trans (mon 2 6 (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ m ^ 3 * ι ^ 9 by
        refine hR.trans_eq ?_; ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 5), v (y i) ≤ c * max 1 (v l) ^ 3 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (nat_deg_exists_lem l C : ℝ) with hN
    set X : ℝ := 15 * N ^ 2 * m with h_mem_hyp_2866
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_mem_hyp_2866]; nlinarith
    have hx : ∀ T ∈ abelianHeightsDef_522 l C, v (wittSubspaceDef_1026 T) ≤ X := fun T hT =>
      witt_subspace_le_of_inf_place_lem h_compact_hyp_6 v h_ne_zero_hyp_608 val_fld_1682 hn (witt_subspace_eq_zero_lem_122 l C hT.1) hT.2
    obtain ⟨hP, hQ, hR⟩ := witt_subspace_le_lem_88 v.val (fun k => InfinitePlace.map_natCast v k) l C X hX
      (hlm.trans (by rw [h_mem_hyp_2866]; nlinarith)) hx core_arithmetic_le_lem_1142
    have h_le_hyp_9180 : ∀ e : ℕ, e ≤ 6 → N ^ e ≤ N ^ 6 := fun e he => pow_le_pow_right₀ hN1 he
    have prop_fld_212 : ∀ e : ℕ, e ≤ 3 → m ^ e ≤ m ^ 3 := fun e he => pow_le_pow_right₀ hm1 he
    have abs_eq_lem_1044 : ∀ (K : ℝ) (a b : ℕ), 0 ≤ K → K ≤ 400000 → a ≤ 6 → b ≤ 3 →
        K * N ^ a * m ^ b ≤ c * m ^ 3 := by
      intro K a b hK0 hK hab h_ne_zero_hyp_1932
      rw [hc]
      have h1 := h_le_hyp_9180 a hab
      have h2 := prop_fld_212 b h_ne_zero_hyp_1932
      have : 0 ≤ N ^ a := by positivity
      have : 0 ≤ m ^ b := by positivity
      calc K * N ^ a * m ^ b ≤ 400000 * N ^ 6 * m ^ 3 := by gcongr
        _ = _ := rfl
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ 1 * N ^ 0 * m ^ 1 by simpa using hlm).trans
        (abs_eq_lem_1044 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      exact (show v (1 : F) ≤ 1 * N ^ 0 * m ^ 0 by simp).trans
        (abs_eq_lem_1044 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ 45 * N ^ 2 * m ^ 1 by
        refine hP.trans_eq ?_; rw [h_mem_hyp_2866]; ring).trans
        (abs_eq_lem_1044 45 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ 3375 * N ^ 4 * m ^ 2 by
        refine hQ.trans_eq ?_; rw [h_mem_hyp_2866]; ring).trans
        (abs_eq_lem_1044 3375 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ 371250 * N ^ 6 * m ^ 3 by
        refine hR.trans_eq ?_; rw [h_mem_hyp_2866]; ring).trans
        (abs_eq_lem_1044 371250 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hG := AbelianHeightsNs446.G.witt_subspace_eq_lem_68 F (Fin 5) y l 3 9 (6 * nat_deg_exists_lem l C) c (by omega) hc1 hfin hinf
  set u : Fin 6 → F := ![1, 1, a l, 1, 1, 1] with hu
  set mvpolyPolyDef_388 : Fin 6 → F := ![1, l, 1, P l C, Q l C, R l C] with h_le_hyp_9434
  have e1 : abelianHeightsDef_836 l C = u * mvpolyPolyDef_388 := by
    funext i; fin_cases i <;> simp [abelianHeightsDef_836, hu, h_le_hyp_9434]
  have e2 : mvpolyPolyDef_388 = AbelianHeightsNs446.G.wittSubspaceDef_482 y ∘ finSuccEquiv 5 := by
    funext i; fin_cases i <;> simp [h_le_hyp_9434, hy, AbelianHeightsNs446.G.wittSubspaceDef_482, finSuccEquiv] <;> rfl
  have matrix_linear_eq_lem_9940 : u = ![a l, 1] ∘ (![1, 1, 0, 1, 1, 1] : Fin 6 → Fin 2) := by
    funext i; fin_cases i <;> rfl
  have hsplit : logHeight (abelianHeightsDef_836 l C) ≤ logHeight₁ (a l) + logHeight (AbelianHeightsNs446.G.wittSubspaceDef_482 y) := by
    rw [e1]
    refine (logHeight_mul_le u mvpolyPolyDef_388).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [matrix_linear_eq_lem_9940, logHeight₁_eq_logHeight]
      exact logHeight_comp_le _ _
    · rw [e2, logHeight_comp_equiv]
  have hA := log_height_finrank_log_le_lem_14 l
  have hb1 := AbelianHeightsNs446.G.LogHeightFinrankStruct12 F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have core_arithmetic_exists_lem_828 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log 4 + Real.log c ≤ 16 * Real.log (6 * (nat_deg_exists_lem l C : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity), hc, ← mul_assoc]
    exact abelian_heights_le_lem_230 (nat_deg_exists_lem l C) hn _ (by norm_num) (by norm_num) 6 (by norm_num)
  have hcast : (((6 * nat_deg_exists_lem l C : ℕ) : ℝ)) = 6 * (nat_deg_exists_lem l C : ℝ) := by push_cast; ring
  rw [hcast] at hG
  rw [div_le_iff₀ core_arithmetic_exists_lem_828]
  have hm := mul_le_mul_of_nonneg_left hL core_arithmetic_exists_lem_828.le
  rw [hb1] at hA hG
  push_cast at hG
  nlinarith [hsplit, hA, hG, hm]

end h_step_hyp_8980

def IsSumNeZeroPred28 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C], absDef_32 l hl ∉ C →
      artinGaloisDef_1432 l C = (nat_deg_exists_lem l C : towerBound) * l +
        ∑ᶠ T ∈ abelianHeightsDef_522 l C, (2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 (T + absDef_32 l hl) + 3 * wittSubspaceDef_1026 (T + absDef_32 l hl) ^ 2)

section h_step_hyp_42916

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma witt_subspace_eq_zero_lem_142 (l : F) (hl : l ≠ 0) : absDef_32 l hl + absDef_32 l hl = 0 := by
  unfold absDef_32
  exact Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, CoreArithmeticNs2748])

theorem witt_subspace_lt_lem_194 (h_step_hyp_35444 : IsWittSubspaceNeZeroPred4) (h_compact_hyp_6 : IsFinPlaceNormNeZeroPred) (h_le_hyp_4848 : IsSumNeZeroPred28) : LogStruct24 := by
  intro F _ _ _ l hl val_fld_1682 C _ he0
  have hn : 0 < nat_deg_exists_lem l C := val_lt_lem_2 l C
  have core_arithmetic_le_lem_1142 : (nat_deg_exists_lem l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (nat_deg_exists_lem l C : ℝ) := Nat.one_le_cast.mpr hn
  have h_step_hyp_336 := witt_subspace_eq_zero_lem_142 l hl
  have h_step_hyp_29262 : -absDef_32 l hl = absDef_32 l hl := neg_eq_of_add_eq_zero_right h_step_hyp_336
  have hS : ∀ T ∈ abelianHeightsDef_522 l C, (2 * nat_deg_exists_lem l C) • (T + absDef_32 l hl) = 0 ∧ T + absDef_32 l hl ≠ 0 := by
    intro T hT
    refine ⟨?_, ?_⟩
    · rw [nsmul_add, mul_nsmul' T, witt_subspace_eq_zero_lem_122 l C hT.1, nsmul_zero, zero_add, mul_nsmul,
        two_nsmul, h_step_hyp_336, nsmul_zero]
    · intro h
      apply he0
      have h2 := eq_neg_of_add_eq_zero_left h
      rw [h_step_hyp_29262] at h2
      rw [← h2]
      exact hT.1
  have h2n : 0 < 2 * nat_deg_exists_lem l C := by omega
  have val_fld_1074 := h_le_hyp_4848 F l hl val_fld_1682 C he0
  set y : Fin 1 → F := ![artinGaloisDef_1432 l C] with hy
  set c : ℝ := 28800 * (nat_deg_exists_lem l C : ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (nat_deg_exists_lem l C : ℝ) ^ 5 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 1),
      v (y i) ≤ max 1 (v l) ^ 2 * ((v ((2 * nat_deg_exists_lem l C : ℕ) : F))⁻¹) ^ 4 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set ι := (v ((2 * nat_deg_exists_lem l C : ℕ) : F))⁻¹ with hι
    have hpos : 0 < v ((2 * nat_deg_exists_lem l C : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr h2n.ne')
    have h_le_hyp_10096 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      exact log_height_finrank_le_of_fin_place_lem v _
    have h_step_hyp_61424 : 0 ≤ m * ι ^ 2 := by positivity
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_le_hyp_10096)
    have hX2 : m * ι ^ 2 ≤ (m * ι ^ 2) ^ 2 := by nlinarith
    have h_diff_on_diff_hyp_36 : v l ≤ m * ι ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_le_hyp_10096))
    have hx : ∀ T ∈ abelianHeightsDef_522 l C, v (wittSubspaceDef_1026 (T + absDef_32 l hl)) ≤ m * ι ^ 2 := by
      intro T hT
      have h := witt_subspace_le_of_fin_place_lem h_step_hyp_35444 v hl val_fld_1682 h2n (hS T hT).1 (hS T hT).2
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hna : ∀ x y : F, v.val (x + y) ≤ max (v.val x) (v.val y) := fun x y => v.add_le x y
    have abelianHeightsDef_260 : v.val 1 ≤ m * ι ^ 2 := by rw [map_one]; exact hX
    have matrix_linear_eq_lem_2406 : v.val (polynomial_rings_le_lem_2 l) ≤ m * ι ^ 2 := by
      unfold polynomial_rings_le_lem_2
      rw [AbsoluteValue.map_neg]
      exact witt_subspace_le_lem_1334 v.val hna abelianHeightsDef_260 h_diff_on_diff_hyp_36
    fin_cases i
    show v (artinGaloisDef_1432 l C) ≤ _
    rw [val_fld_1074]
    refine (witt_subspace_le_lem_1334 v.val hna (witt_subspace_le_lem_1014 v.val (log_height_finrank_le_of_fin_place_lem v) _ (h_diff_on_diff_hyp_36.trans hX2))
      (sum_le_lem_330 v.val hna (abelian_heights_finite_lem_8 l C) _ _ (by positivity) ?_)).trans_eq (by ring)
    intro T hT
    exact witt_subspace_le_lem_1334 v.val hna ((witt_subspace_le_lem_964 v.val (witt_subspace_le_lem_818 v.val (log_height_finrank_le_of_fin_place_lem v) 2 matrix_linear_eq_lem_2406) (hx T hT)
      h_step_hyp_61424).trans_eq (by ring)) (witt_subspace_le_lem_818 v.val (log_height_finrank_le_of_fin_place_lem v) 3 (abelian_heights_le_lem_990 v.val (hx T hT) 2))
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 1), v (y i) ≤ c * max 1 (v l) ^ 2 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (nat_deg_exists_lem l C : ℝ) with hN
    set X : ℝ := 60 * N ^ 2 * m with h_mem_hyp_2866
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_mem_hyp_2866]; nlinarith
    have h_step_hyp_61424 : 0 ≤ X := by linarith
    have h_diff_on_diff_hyp_36 : v l ≤ X := hlm.trans (by rw [h_mem_hyp_2866]; nlinarith)
    have hx : ∀ T ∈ abelianHeightsDef_522 l C, v (wittSubspaceDef_1026 (T + absDef_32 l hl)) ≤ X := by
      intro T hT
      have h := witt_subspace_le_of_inf_place_lem h_compact_hyp_6 v hl val_fld_1682 h2n (hS T hT).1 (hS T hT).2
      rw [h_mem_hyp_2866, hN]
      push_cast at h
      linarith
    have log_height_abs_le_lem : ∀ k : ℕ, v.val (k : F) = k := fun k => InfinitePlace.map_natCast v k
    have matrix_linear_eq_lem_2406 : v.val (polynomial_rings_le_lem_2 l) ≤ 2 * X := by
      unfold polynomial_rings_le_lem_2
      rw [AbsoluteValue.map_neg]
      have := v.val.add_le 1 l
      rw [map_one] at this
      have : v.val l ≤ X := h_diff_on_diff_hyp_36
      linarith
    have h_abs_hyp_36 : ∀ T ∈ abelianHeightsDef_522 l C,
        v.val (2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 (T + absDef_32 l hl) + 3 * wittSubspaceDef_1026 (T + absDef_32 l hl) ^ 2) ≤ 7 * X ^ 2 := by
      intro T hT
      have e := v.val.add_le (2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 (T + absDef_32 l hl)) (3 * wittSubspaceDef_1026 (T + absDef_32 l hl) ^ 2)
      rw [map_mul, witt_subspace_eq_lem_538 v.val log_height_abs_le_lem 2, witt_subspace_eq_lem_538 v.val log_height_abs_le_lem 3, map_pow] at e
      have h_step_hyp_16180 : v.val (wittSubspaceDef_1026 (T + absDef_32 l hl)) ≤ X := hx T hT
      have p1 : v.val (wittSubspaceDef_1026 (T + absDef_32 l hl)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (v.val.nonneg _) h_step_hyp_16180 2
      have p2 : v.val (polynomial_rings_le_lem_2 l) * v.val (wittSubspaceDef_1026 (T + absDef_32 l hl)) ≤ 2 * X * X :=
        mul_le_mul matrix_linear_eq_lem_2406 h_step_hyp_16180 (v.val.nonneg _) (by positivity)
      nlinarith
    have hcard : ((abelianHeightsDef_522 l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncard_le_lem_116 l C
    have hsum := (ncard_sum_le_lem_2 v.val (abelian_heights_finite_lem_8 l C) _ _ h_abs_hyp_36).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    fin_cases i
    show v (artinGaloisDef_1432 l C) ≤ _
    rw [val_fld_1074]
    have e := v.val.add_le ((nat_deg_exists_lem l C : F) * l)
      (∑ᶠ T ∈ abelianHeightsDef_522 l C, (2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 (T + absDef_32 l hl) + 3 * wittSubspaceDef_1026 (T + absDef_32 l hl) ^ 2))
    rw [map_mul, log_height_abs_le_lem] at e
    have p1 : N * v.val l ≤ N * X := mul_le_mul_of_nonneg_left h_diff_on_diff_hyp_36 (by positivity)
    have p2 : N * X ≤ N * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have core_arithmetic_ne_zero_lem_70 : 8 * N * X ^ 2 = c * m ^ 2 := by rw [h_mem_hyp_2866, hc]; ring
    show v.val _ ≤ _
    nlinarith
  have hG := AbelianHeightsNs446.G.witt_subspace_eq_lem_68 F (Fin 1) y l 2 4 (2 * nat_deg_exists_lem l C) c (by omega) hc1 hfin hinf
  have h1 : logHeight₁ (artinGaloisDef_1432 l C) ≤ logHeight (AbelianHeightsNs446.G.wittSubspaceDef_482 y) := by
    rw [logHeight₁_eq_logHeight]
    have : ![artinGaloisDef_1432 l C, 1] = AbelianHeightsNs446.G.wittSubspaceDef_482 y ∘ (![some 0, none] : Fin 2 → Option (Fin 1)) := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hbg := AbelianHeightsNs446.G.LogHeightFinrankStruct12 F (artinGaloisDef_1432 l C)
  have hbl := AbelianHeightsNs446.G.LogHeightFinrankStruct12 F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have core_arithmetic_exists_lem_828 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log c ≤ 16 * Real.log (2 * (nat_deg_exists_lem l C : ℝ)) := by
    rw [hc]
    exact log_le_lem_958 (nat_deg_exists_lem l C) hn _ (by norm_num) (by norm_num) 5 (by norm_num)
  have hcast : (((2 * nat_deg_exists_lem l C : ℕ) : ℝ)) = 2 * (nat_deg_exists_lem l C : ℝ) := by push_cast; ring
  rw [hcast, hbl] at hG
  rw [hbg] at h1
  push_cast at hG
  have hm := mul_le_mul_of_nonneg_left hL core_arithmetic_exists_lem_828.le
  apply le_of_mul_le_mul_left _ core_arithmetic_exists_lem_828
  nlinarith [h1, hG, hm]

end h_step_hyp_42916

end

end AbelianHeightsNs446.V.WittSubspaceBasicNs
