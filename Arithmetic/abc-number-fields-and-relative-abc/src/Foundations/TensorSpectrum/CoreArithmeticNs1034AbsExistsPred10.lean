module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Foundations.TensorSpectrum.CompIndicator
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028CoreArithmeticNs782
public import Foundations.TensorSpectrum.CoreArithmeticNs226Lt128
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace SchemesCurvesNs492.CoreArithmeticNs1034
open Finset Filter Topology CoreArithmeticNs226
variable {K : Type} [Field K] {Z : Type} {D : Z → Z → ℝ}

lemma IsAbsExistsPred10 (h : Spec K Z D) : ∃ (Y : Type) (E : Y → Y → ℝ) (i : Z → Y) (m : Z → Z → ℝ → Y), Spec K Y E ∧
    (∀ u v, E (i u) (i v) = D u v) ∧ (∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, M.ArtinGaloisNs28 E (i x) (i y) r (m x y r)) ∧
    ∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1, E (m x y r) (m x y r') = |r - r'| * D x y := by
  have I := schemes_curves_prop_lem_758 K
  obtain ⟨Y, E, i, m, IsConvexMeasureExistsPred82, hi, m1, log_sum_prod_exists_lem, -⟩ := I.sat h
  refine ⟨Y, E, i, m, IsConvexMeasureExistsPred82, hi, m1, fun x v r hr r' hr' => le_antisymm (log_sum_prod_exists_lem x v r hr r' hr') ?_⟩
  have a1 := (m1 x v r hr).1; have a2 := (m1 x v r' hr').1
  rw [hi] at a1 a2
  rw [← abs_of_nonneg (I.polynomial_rings_eq_lem_2 h x v), ← abs_mul, abs_le]
  constructor <;> linarith [I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i x) (m x v r) (m x v r'), I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i x) (m x v r') (m x v r),
    I.comm IsConvexMeasureExistsPred82 (m x v r) (m x v r')]

lemma cat (h : Spec K Z D) {x v r c} (hr : r ∈ Set.Icc (0:ℝ) 1) (e : M.ArtinGaloisNs28 D x v r c) (z) :
    D c z ^ 2 ≤ (1 - r) * D x z ^ 2 + r * D v z ^ 2 - r * (1 - r) * D x v ^ 2 := by
  have I := schemes_curves_prop_lem_758 K
  rcases (I.polynomial_rings_eq_lem_2 h x v).eq_or_lt with convexMeasureDef_642 | convexMeasureDef_642
  · rw [M.ArtinGaloisNs28, ← convexMeasureDef_642, mul_zero, mul_zero] at e
    have a := pow_le_pow_left₀ (I.polynomial_rings_eq_lem_2 h ..) ((I.det_eq_lem_342 h c x z).trans_eq (by rw [I.comm h c, e.1, zero_add])) 2
    have b := pow_le_pow_left₀ (I.polynomial_rings_eq_lem_2 h ..) ((I.det_eq_lem_342 h c v z).trans_eq (by rw [e.2, zero_add])) 2
    rw [← convexMeasureDef_642]; nlinarith [hr.1, hr.2]
  obtain ⟨Y, E, i, m, hY, hi, m1, log_sum_prod_exists_lem⟩ := IsAbsExistsPred10 h
  have eq : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ c, M.ArtinGaloisNs28 D x v s c → E (m x v s) (i z) = D c z := fun s hs c e => by
    have := I.matrix_linear_eq_of_mvpoly_poly_lem_8 hY (c := i c) (by simpa only [M.ArtinGaloisNs28, hi] using e) (m1 x v s hs)
    linarith [hi c z, I.det_eq_lem_342 hY (i c) (m x v s) (i z), I.det_eq_lem_342 hY (m x v s) (i c) (i z), I.comm hY (i c) (m x v s)]
  have matrix_linear_le_lem_368 : ContinuousOn (fun s => E (m x v s) (i z)) (Set.Icc 0 1) :=
    (LipschitzOnWith.of_le_add_mul' (D x v) fun s a t b => by
      rw [Real.dist_eq, mul_comm, ← log_sum_prod_exists_lem x v s a t b, add_comm]; exact I.det_eq_lem_342 hY ..).continuousOn
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨s, a, IsMatrixLinearLePred76⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ ((matrix_linear_le_lem_368.pow 2).add (g := fun s => s * (1 - s) *
    (D x v ^ 2 - ε) - (1 - s) * D x z ^ 2 - s * D v z ^ 2) (by fun_prop))
  rw [isMaxOn_iff] at IsMatrixLinearLePred76
  simp only [Pi.add_apply, Pi.pow_apply] at IsMatrixLinearLePred76
  have k := IsMatrixLinearLePred76 r hr
  rw [eq r hr c e] at k
  have : r * (1 - r) * ε ≤ ε := mul_le_of_le_one_left ε0.le (by linarith [hr.2, sq_nonneg r])
  rcases a.1.eq_or_lt with rfl | s0
  · rw [eq 0 a x (by simp [M.ArtinGaloisNs28, I.self h])] at k; linarith
  rcases a.2.eq_or_lt with rfl | s1
  · rw [eq 1 a v (by simp [M.ArtinGaloisNs28, I.self h])] at k; linarith
  obtain ⟨σ, h_step_hyp_7516, H⟩ : ∃ σ, 0 < σ ∧ ∀ t ∈ Set.Icc (-1:ℝ) 2, s + t * σ ∈ Set.Icc (0:ℝ) 1 := by
    have := mul_pos s0 (sub_pos.2 s1)
    exact ⟨s * (1 - s) / 2, by positivity, fun t b => ⟨by nlinarith [b.1], by nlinarith [b.2]⟩⟩
  have := sum_eq_zero_lem_174 hY (γ := fun t => m x v (s + t * σ)) (mul_pos h_step_hyp_7516 convexMeasureDef_642) (fun s a t b => by
    rw [log_sum_prod_exists_lem _ _ _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos h_step_hyp_7516, mul_assoc]) (i z)
  rw [zero_mul, add_zero] at this
  linarith [IsMatrixLinearLePred76 _ (H 1 (by norm_num)), IsMatrixLinearLePred76 _ (H (-1) (by norm_num)), mul_pos (mul_pos h_step_hyp_7516 h_step_hyp_7516) ε0]

end SchemesCurvesNs492.CoreArithmeticNs1034
