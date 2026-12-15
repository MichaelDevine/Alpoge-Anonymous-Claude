import Proofs.PolynomialRings.MatrixLinearNs44CutOutIn
import Proofs.MatrixLinear.CoreArithmeticNs2796MatrixLinearNs1836

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.CoreArithmeticNs2796
open MvPolynomial Set
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (ArtinGaloisNs80 polynomial_rings_iff_lem_218 mvpolyPolyIdealDef_66 linear_recurrence_le_lem IsAbsMvpolyPolyEqZeroPred IsMvpolyPolyIdealExistsPred70 MatrixLinearNs2376)

theorem convex_measure_eq_lem_120 : IsMatrixLinearEqPred1434 := by
  intro linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 tensorKronecker A A' B κ κ' _ _ X X' Y j θ θ' η 𝒯 h_step_hyp_59978 M M' o h Z W z w s
  obtain ⟨𝒮, N⟩ := artin_galois_exists_lem_240 M M' o h
  have wittSubspaceDef_1018 : ∀ x y, j x y ∈ W → x ∈ X ∧ y ∈ X' := fun x y u => (h x y).1.1 (w.1.choose_spec.2.le u).1
  obtain ⟨z₀, matrix_linear_mem_lem_1776⟩ := w.2.1
  obtain ⟨x₀, y₀, rfl⟩ := o z₀
  obtain ⟨⟨a, b⟩, matrix_linear_ne_zero_lem_38⟩ := Function.ne_iff.1 (N.ne _ ((h _ _).1.2 (wittSubspaceDef_1018 _ _ matrix_linear_mem_lem_1776)))
  obtain ⟨p, e, -⟩ := ((linear_recurrence_eq_lem_500 _ _ Y η 𝒮 N).2 (a, b)).1 W w ⟨_, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩
  have matrix_linear_mem_lem_616 : ∃ x ∈ Z, θ x a ≠ 0 := ⟨x₀, s _ _ matrix_linear_mem_lem_1776, left_ne_zero_of_mul (((h _ _).2 _).symm.trans_ne matrix_linear_ne_zero_lem_38)⟩
  rw [(tensorKronecker _ _ Y η 𝒮 N).2 W _ w ⟨_, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, (tensorKronecker _ _ X θ 𝒯 M).2 Z a z matrix_linear_mem_lem_616]
  have IsMvpolyPolyCoeffNeZeroPred : ∀ x y, linear_recurrence_le_lem η (a, b) (j x y) = fun p => linear_recurrence_le_lem θ a x p.1 * linear_recurrence_le_lem θ' b y p.2 := fun x y => funext fun p => by
    simp only [linear_recurrence_le_lem, (h x y).2, mul_div_mul_comm]
  have mp : ∀ G, G ∈ mvpolyPolyIdealDef_66 η (a, b) W ↔ ∀ x y, j x y ∈ W → θ x a ≠ 0 ∧ θ' y b ≠ 0 →
      aeval (fun p : κ × κ' => linear_recurrence_le_lem θ a x p.1 * linear_recurrence_le_lem θ' b y p.2) G = 0 := fun G => ⟨fun u x y v t => IsMvpolyPolyCoeffNeZeroPred x y ▸ u _ ⟨_, ⟨v, ((h x y).2 _).trans_ne
    (mul_ne_zero_iff.2 t)⟩, rfl⟩, fun u => forall_mem_image.2 fun τ v => by
      obtain ⟨x, y, rfl⟩ := o τ
      exact IsMvpolyPolyCoeffNeZeroPred x y ▸ u x y v.1 (mul_ne_zero_iff.1 (((h x y).2 _).symm.trans_ne v.2))⟩
  generalize mvpolyPolyIdealDef_66 η (a, b) W = P at p e mp
  have r1 : ∀ x, θ x a ≠ 0 → linear_recurrence_le_lem θ a x a = 1 := fun _ t => div_self t
  have r2 : ∀ y, θ' y b ≠ 0 → linear_recurrence_le_lem θ' b y b = 1 := fun _ t => div_self t
  obtain ⟨r, m, c, i, D, CoreArithmeticNs646, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := mvpoly_poly_ne_zero_lem_320 linear_recurrence_eq_lem_486 p (a := a) (b := b) fun p => (mp _).2 fun x y _ t => by
    simp only [map_sub, map_mul, aeval_X, r1 x t.1, r2 y t.2, mul_one, one_mul, sub_self]
  obtain ⟨n, H, H1, H2⟩ := IsMvpolyPolySuppLePred16 D (a, b)
  replace H2 : ∀ x y, eval (η (j x y)) H ≠ 0 ↔ (θ x a ≠ 0 ∧ θ' y b ≠ 0) ∧
      aeval (fun p : κ × κ' => linear_recurrence_le_lem θ a x p.1 * linear_recurrence_le_lem θ' b y p.2) D ≠ 0 := fun x y => by rw [H2, ← IsMvpolyPolyCoeffNeZeroPred, (h x y).2, mul_ne_zero_iff, ← (h x y).2 (a, b)]; rfl
  have ev := fun x y (u : j x y ∈ W \ {τ ∈ Y | eval (η τ) H = 0}) => (H2 x y).1 fun v => u.2 ⟨(h _ _).1.2 (wittSubspaceDef_1018 _ _ u.1), v⟩
  refine ⟨m, c, {τ ∈ Y | eval (η τ) H = 0}, ⟨{fun τ => eval (η τ) H}, singleton_subset_iff.2 ⟨n, H, H1, fun _ => trivial, rfl⟩, by simp⟩,
    fun u => CoreArithmeticNs646 ((mp D).2 fun x y v t => not_not.1 fun d => (H2 x y).2 ⟨t, d⟩ (u v).2), c2.trans (Nat.add_le_add_right
      (((linear_recurrence_eq_lem_486 _ _ (((linear_recurrence_eq_lem_500 _ _ X θ 𝒯 M).2 a).1 Z z matrix_linear_mem_lem_616).1).1 r).2 ⟨i, fun Q u => c1 Q ((mp _).2 fun x y v t => ?_)⟩) m), fun x y u => ?_,
    fun m0 x S u v => ?_⟩
  · have := u _ ⟨x, ⟨s x y v, t.1⟩, rfl⟩
    rw [aeval_rename] at this ⊢
    simpa only [Function.comp_def, r2 y t.2, mul_one] using this
  · obtain ⟨t, d⟩ := ev x y u
    obtain ⟨P', p', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_eq_lem_12938 _ (fun G v => (mp G).1 v x y u.1 t) d
    simp only [r1 x t.1, r2 y t.2, mul_one, one_mul] at core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := complex_analytic_mem_lem_142 linear_recurrence_eq_lem_500 tensorKronecker M' p' (wittSubspaceDef_1018 x y u.1).2 t.2 (fun Q v => by
      rw [← (matrix_linear_eq_of_mvpoly_poly_lem_316 Q a (r1 x t.1)).1]
      refine matrix_linear_ne_zero_lem_334 _ ((mp _).2 fun x' y' v' t' => ?_)
      rw [(matrix_linear_eq_of_mvpoly_poly_lem_316 Q a (r1 x' t'.1)).2]
      exact v _ ⟨y', ⟨(wittSubspaceDef_1018 x' y' v').2, t'.2⟩, rfl⟩) core_arithmetic_exists_lem_182
    refine ⟨_, f1, f2, fun τ v => e.le ⟨(h _ _).1.2 ⟨(wittSubspaceDef_1018 x y u.1).1, v.1⟩, fun G g k g' => ?_⟩, witt_subspace_eq_lem_336.trans linear_recurrence_eq_lem_228.ge⟩
    rw [funext (h x τ).2]
    exact (polynomial_rings_eq_lem_4332 g' (θ x) t.1).2 _ (v.2 _ (matrix_linear_ne_zero_lem_334 G g) _ (polynomial_rings_eq_lem_4332 g' (θ x) t.1).1)
  · have t := fun y : S => ev x y (u y.2)
    rw [← Fintype.card_coe]
    refine combinatoricsGraphDef_634 m0 S (fun y p => linear_recurrence_le_lem θ a x p.1 * linear_recurrence_le_lem θ' b y p.2) (fun y y' g => Subtype.ext (v _ y.2 _ y'.2 (matrix_linear_prop_lem_1048 (t y).1.2 (t y').1.2
      fun k => ?_))) (fun y G g => (mp G).1 g x y (u y.2).1 (t y).1) (fun y y' i => ?_) fun y => (t y).2
    · exact mul_left_cancel₀ ((r1 x (t y).1.1).trans_ne one_ne_zero) (congrFun g (a, k))
    · simp only [r2 _ (t _).1.2]
end PureShimura.MatrixLinearNs44.CoreArithmeticNs2796
