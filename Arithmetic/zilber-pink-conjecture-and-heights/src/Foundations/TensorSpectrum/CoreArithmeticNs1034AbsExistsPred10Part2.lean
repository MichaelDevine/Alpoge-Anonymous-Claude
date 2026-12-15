module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Foundations.TensorSpectrum.CompIndicatorPart2
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028CoreArithmeticNs782Part2
public import Foundations.TensorSpectrum.CoreArithmeticNs226Lt128Part2
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace SchemesCurvesNs492.CoreArithmeticNs1034
open Finset Filter Topology CoreArithmeticNs226
variable {K : Type} [Field K] {Z : Type} {D : Z → Z → ℝ}

lemma IsAbsExistsPred10 (h : Spec K Z D) : ∃ (Y : Type) (E : Y → Y → ℝ) (i : Z → Y) (m : Z → Z → ℝ → Y),
    Spec K Y E ∧ (∀ u v, E (i u) (i v) = D u v) ∧
    (∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, M.ArtinGaloisNs28 E (i x) (i y) r (m x y r)) ∧
    ∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1,
      E (m x y r) (m x y r') = |r - r'| * D x y := by
  have I := schemes_curves_prop_lem_758 K
  obtain ⟨Y, E, i, m, hY, hi, m1, log_sum_prod_exists_lem, -⟩ := I.sat h
  refine ⟨Y, E, i, m, hY, hi, m1, fun x y r hr r' hr' => (log_sum_prod_exists_lem x y r hr r' hr').antisymm ?_⟩
  wlog h_eq_hyp_2206 : r ≤ r' generalizing r r'
  · rw [I.comm hY, abs_sub_comm]; exact this r' hr' r hr (not_le.1 h_eq_hyp_2206).le
  have t1 := I.det_eq_lem_342 hY (i x) (m x y r) (i y)
  have t2 := I.det_eq_lem_342 hY (m x y r) (m x y r') (i y)
  rw [(m1 x y r hr).1, hi] at t1; rw [(m1 x y r' hr').2, hi] at t2
  rw [abs_of_nonpos (by linarith)]; linarith

lemma cat (h : Spec K Z D) {x v r c} (hr : r ∈ Set.Icc (0:ℝ) 1) (e : M.ArtinGaloisNs28 D x v r c) (z) :
    D c z ^ 2 ≤ (1 - r) * D x z ^ 2 + r * D v z ^ 2 - r * (1 - r) * D x v ^ 2 := by
  have I := schemes_curves_prop_lem_758 K
  have c0 := I.polynomial_rings_eq_lem_2 h c z
  have r1 : 0 ≤ 1 - r := by linarith [hr.2]
  rcases (I.polynomial_rings_eq_lem_2 h x v).eq_or_lt with h_eq_hyp_7516 | h_eq_hyp_7516
  · have a := I.det_eq_lem_342 h c x z; have b := I.det_eq_lem_342 h c v z
    rw [I.comm h c x, e.1, ← h_eq_hyp_7516] at a; rw [e.2, ← h_eq_hyp_7516] at b; rw [← h_eq_hyp_7516]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 (by linarith : D c z ≤ D x z) 2) r1,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 (by linarith : D c z ≤ D v z) 2) hr.1]
  obtain ⟨Y, E, i, m, hY, hi, m1, log_sum_prod_exists_lem⟩ := IsAbsExistsPred10 h
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ s, f s = E (m x v s) (i z) := ⟨_, fun _ => rfl⟩
  have hc : D c z ≤ f r := by
    have e' : M.ArtinGaloisNs28 E (i x) (i v) r (i c) := by simpa [M.ArtinGaloisNs28, hi] using e
    rw [hf, ← hi]
    linarith [I.matrix_linear_eq_of_mvpoly_poly_lem_8 hY e' (m1 x v r hr), I.det_eq_lem_342 hY (i c) (m x v r) (i z)]
  have linear_recurrence_eq_lem_96 : f 0 ≤ D x z := by
    rw [hf, ← hi]
    linarith [I.det_eq_lem_342 hY (m x v 0) (i x) (i z), I.comm hY (m x v 0) (i x),
      (m1 x v 0 (Set.left_mem_Icc.2 zero_le_one)).1]
  have f1 : f 1 ≤ D v z := by
    rw [hf, ← hi]
    linarith [I.det_eq_lem_342 hY (m x v 1) (i v) (i z), (m1 x v 1 (Set.right_mem_Icc.2 zero_le_one)).2]
  have fn : ∀ s, 0 ≤ f s := fun s => hf s ▸ I.polynomial_rings_eq_lem_2 hY _ _
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ContinuousOn f (Set.Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨D x v, h_eq_hyp_7516.le⟩) fun a ha b hb => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]; change |f a - f b| ≤ D x v * |a - b|
    have := log_sum_prod_exists_lem x v a ha b hb
    rw [hf, hf, abs_sub_le_iff]; constructor <;> linarith [I.det_eq_lem_342 hY (m x v a) (m x v b) (i z),
      I.det_eq_lem_342 hY (m x v b) (m x v a) (i z), I.comm hY (m x v a) (m x v b)]
  have loc : ∀ s δ, 0 < δ → 0 ≤ s - δ → s + 2 * δ ≤ 1 →
      2 * f s ^ 2 + 2 * (δ * D x v) ^ 2 ≤ f (s + δ) ^ 2 + f (s - δ) ^ 2 := by
    intro s δ δ0 h1 h2
    have := sum_eq_zero_lem_174 hY (γ := fun t => m x v (s + t * δ)) (mul_pos δ0 h_eq_hyp_7516) (fun a ha b hb => by
      rw [log_sum_prod_exists_lem x v _ ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩ _
        ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩,
        show s + a * δ - (s + b * δ) = (a - b) * δ by ring, abs_mul, abs_of_pos δ0]; ring) (i z)
    simpa only [zero_mul, add_zero, one_mul, neg_mul, ← sub_eq_add_neg, ← hf] using this
  have A : f r ^ 2 - r ^ 2 * D x v ^ 2 - (1 - r) * f 0 ^ 2 - r * (f 1 ^ 2 - D x v ^ 2) ≤ 0 :=
    le_of_forall_pos_le_add fun ε ε0 => by
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
      (f := fun s => f s ^ 2 - s ^ 2 * D x v ^ 2 - (1 - s) * f 0 ^ 2
        - s * (f 1 ^ 2 - D x v ^ 2) + ε * (s ^ 2 - s)) (by fun_prop)
    have hr' := isMaxOn_iff.1 hmax r hr
    have q := mul_nonneg ε0.le (sq_nonneg (r - 1 / 2))
    rcases ht.1.eq_or_lt with rfl | h0; · linarith
    rcases ht.2.eq_or_lt with rfl | h1; · linarith
    obtain ⟨δ, δ0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ t ∧ δ ≤ (1 - t) / 2 :=
      ⟨_, lt_min h0 (by linarith), min_le_left _ _, min_le_right _ _⟩
    linarith [loc t δ δ0 (by linarith) (by linarith), mul_pos ε0 (pow_pos δ0 2),
      isMaxOn_iff.1 hmax (t + δ) ⟨by linarith, by linarith⟩,
      isMaxOn_iff.1 hmax (t - δ) ⟨by linarith, by linarith⟩]
  linarith [pow_le_pow_left₀ c0 hc 2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fn 0) linear_recurrence_eq_lem_96 2) r1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fn 1) f1 2) hr.1]

end SchemesCurvesNs492.CoreArithmeticNs1034
