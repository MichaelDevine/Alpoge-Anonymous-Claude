import Proofs.PolynomialRings.ProjectiveVarietiesExpLePred14
import Proofs.PolynomialRings.PolynomialRingsNs142AbelianHeightsLe

noncomputable section

open MeasureTheory MvPolynomial Metric Filter Topology Arithmetic2 Arithmetic2.Hyperbolic

namespace ProjectiveVarieties
namespace PolynomialRingsNs142
variable {n : ℕ}

theorem matrix_linear_le_lem_14 (ξ : Space2 n) : 1 ≤ 1 + matrixNormSumDef ξ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem convex_measure_lt_of_mvpoly_poly_lem (Z : CombinatoricsGraphNs30 n) (a : ℕ) {q : Space2 n × ℂ} (h : q ∈ Z.matrix_linear_nonempty_lem_12) : 0 < Z.abelian_heights_eq_lem_3072 a q.1 :=
  pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (by linarith [matrix_linear_le_lem_14 q.1]) _)) _
theorem core_arithmetic_prop_lem_12 {Z : CombinatoricsGraphNs30 n} {U U' : Set (Space2 n)} {t : Space2 n → ℂ} (h : Z.IsDiffOnDiffMemPred U t) (o : IsOpen U') (s : U' ⊆ U) : Z.IsDiffOnDiffMemPred U' t :=
  ⟨o, h.2.1.mono s, fun ξ m => h.2.2 ξ (s m)⟩
theorem abelian_heights_lt_lem_46 (P : MvPolynomial (Fin n) ℂ) : Differentiable ℂ fun ξ : Space2 n => eval ξ P :=
  fun ξ => (AnalyticOnNhd.eval_mvPolynomial P ξ (Set.mem_univ _)).differentiableAt
theorem artin_galois_prop_lem_1672 {Z : CombinatoricsGraphNs30 n} {h : Space2 n × ℂ → ℂ} (a : Z.IsDiffOnDiffEqPred h) (k : ℕ) : Z.IsDiffOnDiffEqPred fun p => eval p.1 Z.matrix_linear_eq_lem_10600 ^ k * h p :=
  fun U t s => ((abelian_heights_lt_lem_46 Z.matrix_linear_eq_lem_10600).differentiableOn.fun_pow k).fun_mul (a U t s)

theorem witt_subspace_eq_of_mvpoly_poly_lem (z : IsAbelianHeightsExistsPred226) (Z : CombinatoricsGraphNs30 n) (a : ℕ) : ∃ e : ℕ, ∀ (h : Space2 n × ℂ → ℂ) (A : ℝ) (j : ℕ), Z.IsDiffOnDiffEqPred h →
    Z.IsMvpolyPolyNormExistsPred a (fun p => A + j * Real.log (1 + matrixNormSumDef p.1)) h → ∃ S, ∀ p ∈ Z.matrix_linear_nonempty_lem_12, abelianHeightsDef_36 S p = eval p.1 Z.matrix_linear_eq_lem_10600 ^ e * h p := by
  obtain ⟨E, E', p⟩ := z.pointwise n 0 0 a Z (fun _ => Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ 0)) rfl
  obtain ⟨e, g⟩ := z.val_fld_2710 n Z
  refine ⟨e + E, fun h A j b c => ?_⟩
  obtain ⟨B, hB⟩ := p h _ 0 j A b c fun p _ => by simp
  obtain ⟨S, -, hS⟩ := g _ (artin_galois_prop_lem_1672 b E) ⟨1 + B, j + E', fun p m => by
    have x := hB p m
    have y := one_le_pow₀ (n := j + E') (matrix_linear_le_lem_14 p.1)
    rw [pow_zero, mul_one] at x
    nlinarith [sq_nonneg (‖eval p.1 Z.matrix_linear_eq_lem_10600 ^ E * h p‖ - 1), norm_nonneg (eval p.1 Z.matrix_linear_eq_lem_10600 ^ E * h p)]⟩
  exact ⟨S, fun p m => (hS p m).trans (by ring)⟩
end PolynomialRingsNs142
open PolynomialRingsNs142

theorem complex_analytic_eq_lem_462 : IsAbelianHeightsExistsPred226 → IsLogNormExistsPred4 → IsNormEventuallyPred6 := fun z sg n c Z W π B ad lp matrixLinearDef_1292 => by
  obtain ⟨a, l, h, B₁, hh, ⟨q₀, m₀, ne⟩, ms⟩ := sg n (2 * n + 1) Z W ad
  obtain ⟨e, core_arithmetic_eq_lem_16174⟩ := witt_subspace_eq_of_mvpoly_poly_lem z Z a
  obtain ⟨B', d, WittSubspaceNs1172, hd⟩ := abelian_heights_le_lem_190 Z.matrix_linear_eq_lem_10600
  have IsMvpolyPolyCardExistsPred10 := fun q (m : q ∈ Z.matrix_linear_nonempty_lem_12) => bound' (Nat.succ_ne_zero (2 * n)) (ad.1 q m)
    (bound (2 * n + 1) (matrix_linear_le_lem_14 q.1) WittSubspaceNs1172 (hd q.1) (matrixLinearDef_1292 q m))
  have K0 : 0 < ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) := by positivity
  generalize ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) = K at IsMvpolyPolyCardExistsPred10 K0
  generalize (c + d * c + d * c) * (2 * n + 1) = k at IsMvpolyPolyCardExistsPred10
  generalize c * (2 * n + 1) = b at IsMvpolyPolyCardExistsPred10
  obtain ⟨S, hS⟩ := core_arithmetic_eq_lem_16174 _ (Real.log K) (k + l) (artin_galois_prop_lem_1672 hh b) ⟨B₁, fun U t s => le_trans (setLIntegral_mono' s.1.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal
    (mvpolyPolyIdealDef (convex_measure_lt_of_mvpoly_poly_lem Z a (s.2.2 ξ m)).le (lt_max_of_lt_right one_pos) (one_pos.trans_le (matrix_linear_le_lem_14 ξ)) K0 (IsMvpolyPolyCardExistsPred10 _ (s.2.2 ξ m)).1)) (ms 1 one_pos U t s)⟩
  refine ⟨S, ⟨q₀, m₀, (hS _ m₀).trans_ne (mul_ne_zero (pow_ne_zero _ m₀.2) (mul_ne_zero (pow_ne_zero _ m₀.2) ne))⟩, fun q m w => ?_, fun hπ pos => ?_⟩
  · obtain ⟨a', ha⟩ := (z.IsMvpolyPolyAbsEventuallyPred n 0 0 Z Fin.elim0).2.2.exists
    obtain ⟨-, -, t, s, e', -⟩ := ha q m
    obtain ⟨y, _⟩ := q
    obtain rfl : t y = _ := e'
    have IsCoreArithmeticExistsPred468 := convex_measure_lt_of_mvpoly_poly_lem Z a' m
    obtain ⟨C, hC⟩ := lp _ t s y (mem_ball_self IsCoreArithmeticExistsPred468) w
    have cn : Continuous fun ξ : Space2 n => matrixNormSumDef ξ := by unfold matrixNormSumDef; fun_prop
    have c1 : ContinuousAt (fun ξ => Z.abelian_heights_eq_lem_3072 a ξ) y :=
      ((abelian_heights_lt_lem_46 Z.matrix_linear_eq_lem_10600).continuous.norm.continuousAt.div₀ ((cn.const_add 2).pow a).continuousAt (pow_pos (by linarith [matrix_linear_le_lem_14 y]) _).ne').pow a
    have c2 : ContinuousAt (fun ξ => h (ξ, t ξ)) y := (hh _ t s).continuousOn.continuousAt (ball_mem_nhds y IsCoreArithmeticExistsPred468)
    have matrix_linear_eq_lem_12938 : ContinuousAt (fun ξ : Space2 n => (l : ℝ) * Real.log (1 + matrixNormSumDef ξ)) y :=
      ((cn.const_add 1).continuousAt.log (one_pos.trans_le (matrix_linear_le_lem_14 y)).ne').const_mul _
    have combinatoricsGraphDef_634 : ContinuousAt (fun ξ => Z.abelian_heights_eq_lem_3072 a ξ * ‖h (ξ, t ξ)‖ ^ 2) y := c1.mul (c2.norm.pow 2)
    have matrixLinearDef_936 : 0 < Z.abelian_heights_eq_lem_3072 a y := convex_measure_lt_of_mvpoly_poly_lem (q := (y, t y)) Z a m
    have : h (y, t y) = 0 := by
      by_contra ne
      have linear_recurrence_eq_lem_96 : 0 < Z.abelian_heights_eq_lem_3072 a y * ‖h (y, t y)‖ ^ 2 := mul_pos matrixLinearDef_936 (pow_pos (norm_pos_iff.2 ne) 2)
      refine IsAbsLtPred40 (B := B₁) (W := fun ξ => W (ξ, t ξ)) IsCoreArithmeticExistsPred468 combinatoricsGraphDef_634 matrix_linear_eq_lem_12938 linear_recurrence_eq_lem_96 hC fun r hr ε ε0 => ?_
      exact ms ε ε0 (ball y r) t (core_arithmetic_prop_lem_12 s isOpen_ball (ball_subset_ball hr))
    rw [hS _ m, this, mul_zero, mul_zero]
  · obtain ⟨S', hS'⟩ := core_arithmetic_eq_lem_16174 (fun p => eval p.1 Z.matrix_linear_eq_lem_10600 ^ b * π p * h p) (Real.log K) (k + l) (fun U t s => (artin_galois_prop_lem_1672 hπ b U t s).fun_mul (hh U t s))
      ⟨B₁, fun U t s => integral_le_lem_24 (W := fun ξ => W (ξ, t ξ)) (fun ξ m => pos _ (s.2.2 ξ m)) _ fun ε ε0 => by
        have o := (ad.2.2.1 U t s).isOpen_inter_preimage s.1 (isOpen_Ioi (a := ε))
        refine le_trans (setLIntegral_mono' o.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal ?_) (ms ε ε0 _ t (core_arithmetic_prop_lem_12 s o Set.inter_subset_left))
        refine mvpolyPolyIdealDef (convex_measure_lt_of_mvpoly_poly_lem Z a (s.2.2 ξ m.1)).le (lt_max_of_lt_right ε0) (one_pos.trans_le (matrix_linear_le_lem_14 ξ)) K0 ?_
        rw [max_eq_left (le_of_lt m.2)]
        exact (IsMvpolyPolyCardExistsPred10 _ (s.2.2 ξ m.1)).2⟩
    exact ⟨S', fun q m => by rw [hS' q m, hS q m]; ring⟩

end ProjectiveVarieties
