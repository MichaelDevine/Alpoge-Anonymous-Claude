module

public import Proofs.CoreArithmetic.CoreArithmeticNs3334PolynomialRingsNs1532

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub

variable {r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} {I I' : Finset matrixDef_658} (w : MatrixStruct102 r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']

theorem core_arithmetic_eq_lem_25602 : CoreArithmeticJoinNs w.A.r w.B.r w.r := w.mul

theorem abs_eq_lem_528 {u : w.A.C} (hu : PolynomialRingsNs1532 w.A u) (u' : w.B.C) : w.r.MatrixStruct16 (u, u') (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [matrix_linear_eq_lem_982 _, w.abs_eq_lem_528 x b u' hx hσ]

theorem abs_eq_lem_916 (u : w.A.C) {u' : w.B.C} (hu : PolynomialRingsNs1532 w.B u') : w.r.MatrixStruct16 (u, u') (u, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [matrix_linear_eq_lem_982 _, w.abs_eq_lem_916 x b u hx hσ]

theorem core_arithmetic_prop_lem_2014 {τ : w.A.R} (hτ : IsMatrixCardExistsPred w.A τ) (τ' : w.B.R) : w.r.CoreArithmeticNs898 (τ, τ') (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [matrix_eq_lem_2444 _, w.core_arithmetic_prop_lem_2014 x b τ' hx hσ]

theorem core_arithmetic_prop_lem_3216 (τ : w.A.R) {τ' : w.B.R} (hτ : IsMatrixCardExistsPred w.B τ') : w.r.CoreArithmeticNs898 (τ, τ') (τ, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [matrix_eq_lem_2444 _, w.core_arithmetic_prop_lem_3216 x b τ hx hσ]

theorem matrix_eq_lem_1052 {I : Finset matrixDef_658} (F : MatrixStruct58 r₀ I) :
    F.r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (1 : Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using card_eventually_lem F Unit)

theorem core_arithmetic_eq_lem_18708 : CoreArithmeticNs40 w.A w.r (fun u => (u, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) fun τ => (τ, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) where
  matrixDef_46 := w.matrixDef_46
  core_arithmetic_eq_lem_19488 {ι κ} _ _ b a m := by
    have h := w.mul b a m (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : Unit => w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : Unit => w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) 1
    rw [matrix_eq_lem_1052, mul_one,
      ← w.r.tensor_liouville_eq_of_matrix_lem _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, core_arithmetic_eq_of_matrix_lem_476]
    · funext i; simp [Tag.map, Tag.mul, core_arithmetic_eq_of_matrix_lem_476]
    · ext k i; simp
  core_arithmetic_prop_lem_1406 _ hu := abs_eq_lem_528 w hu _
  core_arithmetic_prop_lem_3234 _ hτ := core_arithmetic_prop_lem_2014 w hτ _

theorem core_arithmetic_eq_lem_3830 : CoreArithmeticNs40 w.B w.r (fun u => (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, u)) fun τ => (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, τ) where
  matrixDef_46 := w.matrixDef_46
  core_arithmetic_eq_lem_19488 {ι κ} _ _ b a m := by
    have h := w.mul (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : Unit => w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : Unit => w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) 1 b a m
    rw [matrix_eq_lem_1052, one_mul,
      ← w.r.tensor_liouville_eq_of_matrix_lem _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, core_arithmetic_eq_of_matrix_lem_476]
    · funext i; simp [Tag.map, Tag.mul, core_arithmetic_eq_of_matrix_lem_476]
    · ext k i; simp
  core_arithmetic_prop_lem_1406 _ hu := abs_eq_lem_916 w _ hu
  core_arithmetic_prop_lem_3234 _ hτ := core_arithmetic_prop_lem_3216 w _ hτ

variable {w} {ρ : CoreArithmeticNs1212 w.r}
  (W : ConvexMeasureNs1968 ρ (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, PolynomialRingsNs1532 w.A (a i)) (ha' : ∀ i, PolynomialRingsNs1532 w.B (a' i)) (hb : ∀ k, IsMatrixCardExistsPred w.A (b k)) (hb' : ∀ k, IsMatrixCardExistsPred w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem core_arithmetic_eq_lem_3592 : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) ((det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)).convexMeasureDef_624
      (polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) *
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k)) := by
  classical
  rw [(core_arithmetic_eq_lem_18708 w).matrix_linear_eq_lem_3426 W ha, (core_arithmetic_eq_lem_3830 w).matrix_eq_lem_1646 W hb', matrix_eq_lem_142, matrix_eq_lem_1382, matrix_eq_lem_2374,
    matrix_linear_prop_lem_568 (a := fun i : ι × μ' => (a i.1, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
      (b := fun k : μ × κ' => (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k.2)) (fun i => abs_eq_lem_528 w (ha i.1) _)
      (fun k => core_arithmetic_prop_lem_3216 w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a q (fun _ => w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun _ => w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) 1,
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a q b' (fun _ => w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) p', card_eventually_lem, mul_sub]

include hb ha' in
theorem core_arithmetic_eq_lem_8158 : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) ((polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)).convexMeasureDef_624
      (det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) *
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i)) := by
  classical
  rw [(core_arithmetic_eq_lem_18708 w).matrix_eq_lem_1646 W hb, (core_arithmetic_eq_lem_3830 w).matrix_linear_eq_lem_3426 W ha', matrix_eq_lem_142, matrix_eq_lem_2684, matrix_eq_lem_464, inf_comm,
    matrix_linear_prop_lem_568 (a := fun i : μ × ι' => (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i.2))
      (b := fun k : κ × μ' => (b k.1, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) (fun i => abs_eq_lem_916 w _ (ha' i.2))
      (fun k => core_arithmetic_prop_lem_2014 w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun _ => w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) 1
      (fun _ => w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a' q',
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) b (fun _ => w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) p (fun _ => w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a' q', card_eventually_lem, sub_mul]

include ha ha' in
theorem core_arithmetic_eq_lem_13428 : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) ((det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)).convexMeasureDef_624
      (det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) *
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i)) := by
  classical
  rw [(core_arithmetic_eq_lem_18708 w).matrix_linear_eq_lem_3426 W ha, (core_arithmetic_eq_lem_3830 w).matrix_linear_eq_lem_3426 W ha', matrix_eq_lem_142, matrix_eq_lem_1382, matrix_eq_lem_464]
  have h := ConvexMeasureNs826.convex_measure_eq_lem_6674 (M := W.N)
    (det_ne_zero_of_lin_indep_lem (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => IsAbsExistsPred156 W (a i.1, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
    (det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i.2))
  have e : (Sum.elim (fun i : ι × μ' => IsAbsExistsPred156 W (a i.1, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
      fun i : μ × ι' => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i.2)) =
      fun i => IsAbsExistsPred156 W (matrixDef_482 (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← core_arithmetic_eq_of_matrix_lem_666, e, matrix_linear_eq_lem_3426 (by rintro (i | i); exacts [abs_eq_lem_528 w (ha i.1) _, abs_eq_lem_916 w _ (ha' i.2)]),
    matrix_eq_of_card_lem_6 w.matrixDef_46 (core_arithmetic_eq_lem_25602 w) (core_arithmetic_prop_of_matrix_lem_18 _ ha q) (core_arithmetic_prop_of_matrix_lem_18 _ ha' q') (card_eventually_lem _ μ) (card_eventually_lem _ μ')
      (fun i => abs_eq_lem_528 w (ha i)) fun u j => abs_eq_lem_916 w u (ha' j),
    matrix_linear_eq_lem_3426 (a := fun i : ι × μ' => (a i.1, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) fun i => abs_eq_lem_528 w (ha i.1) _,
    matrix_linear_eq_lem_3426 (a := fun i : μ × ι' => (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i.2)) fun i => abs_eq_lem_916 w _ (ha' i.2),
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a q (fun _ => w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun _ => w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) 1,
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun _ => w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) 1
      (fun _ => w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a' q',
    card_eventually_lem, card_eventually_lem] at h
  linarith

include hb hb' in
theorem core_arithmetic_eq_lem_21788 : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) ((polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)).convexMeasureDef_624
      (polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) *
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k)) := by
  classical
  have e : (Sum.elim (fun k : κ × μ' => card_eq_lem_12 W (b k.1, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
      fun k : μ × κ' => card_eq_lem_12 W (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k.2)) =
      fun k => card_eq_lem_12 W (matrixDef_482 (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(core_arithmetic_eq_lem_18708 w).matrix_eq_lem_1646 W hb, (core_arithmetic_eq_lem_3830 w).matrix_eq_lem_1646 W hb', matrix_eq_lem_142, matrix_eq_lem_2684, matrix_eq_lem_2374, ← core_arithmetic_eq_of_matrix_lem_318, e,
    matrix_eq_lem_1646 (by rintro (k | k); exacts [core_arithmetic_prop_lem_2014 w (hb k.1) _, core_arithmetic_prop_lem_3216 w _ (hb' k.2)]),
    core_arithmetic_prop_of_matrix_card_lem w.matrixDef_46 (core_arithmetic_eq_lem_25602 w) (core_arithmetic_prop_of_matrix_lem_22 _ hb p) (core_arithmetic_prop_of_matrix_lem_22 _ hb' p') (card_eventually_lem _ μ) (card_eventually_lem _ μ')
      (fun k => core_arithmetic_prop_lem_2014 w (hb k)) fun τ k => core_arithmetic_prop_lem_3216 w τ (hb' k), ← Matrix.one_kronecker_one,
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun _ => w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) 1 (fun _ => w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
      (fun _ => w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) 1, card_eventually_lem, card_eventually_lem]
  ring

theorem finrank_eq_of_submodule_lem_26 {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, IsCoreArithmeticExistsPred26 (F := w.A) (fun u => (u, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) (fun τ => (τ, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) W (U i))
    (hU' : ∀ i, IsCoreArithmeticExistsPred26 (F := w.B) (fun u => (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, u)) (fun τ => (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = det_ne_zero_of_lin_indep_lem q U) ∨ ∃ p, S = polynomial_rings_eq_lem_4394 p U)
    (hT : (∃ q, T = det_ne_zero_of_lin_indep_lem q U') ∨ ∃ p, T = polynomial_rings_eq_lem_4394 p U') : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := matrix_exists_lem_206 hU q
    obtain ⟨a', q', ha', e'⟩ := matrix_exists_lem_206 hU' q'
    rw [e, e']; exact core_arithmetic_eq_lem_13428 W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := matrix_exists_lem_206 hU q
    obtain ⟨b', p', hb', e'⟩ := matrix_exists_lem_236 hU' p'
    rw [e, e']; exact core_arithmetic_eq_lem_3592 W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := matrix_exists_lem_236 hU p
    obtain ⟨a', q', ha', e'⟩ := matrix_exists_lem_206 hU' q'
    rw [e, e']; exact core_arithmetic_eq_lem_8158 W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := matrix_exists_lem_236 hU p
    obtain ⟨b', p', hb', e'⟩ := matrix_exists_lem_236 hU' p'
    rw [e, e']; exact core_arithmetic_eq_lem_21788 W hb hb' p p'

def coreArithmeticDef_848 {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def ConvexMeasureNs564 (I I' : Finset matrixDef_658) : Type := {p : ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658 // CombinatoricsGraphNs406 I p.1 ∧ CombinatoricsGraphNs406 I' p.2}

def coreArithmeticDef_2674 (I I' : Finset matrixDef_658) (ρ₀ : CoreArithmeticNs1212 r₀) :=
  ρ₀.pull (coreArithmeticDef_848 fun p : ConvexMeasureNs564 I I' => p.1.1.add p.1.2) (coreArithmeticDef_848 fun p : ConvexMeasureNs564 I I' => p.1.1.add p.1.2)

def coreArithmeticDef_344 (ρ : CoreArithmeticNs1212 w.r) :=
  ρ.pull (coreArithmeticDef_848 fun p : ConvexMeasureNs564 I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (coreArithmeticDef_848 fun p : ConvexMeasureNs564 I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def ConvexMeasureNs564.mvpoly_poly_eq_lem_20 (I I' : Finset matrixDef_658) : ConvexMeasureNs564 I I' := ⟨(ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.mvpoly_poly_eq_lem_20), combinatorics_graph_lt_lem_304 I, combinatorics_graph_lt_lem_304 I'⟩

theorem core_arithmetic_eq_of_matrix_zmod_lem (ρ₀ : CoreArithmeticNs1212 r₀) (ρ : CoreArithmeticNs1212 w.r) :
    CoreArithmeticNs2200 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩ ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩
      (ρ₀.U ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ ⊔ ρ₀.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (ρ₀.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
      (ρ.U ⟨(w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩ ⊔ ρ.K ⟨(w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩)
      (ρ.K ⟨(w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (convex_measure_eq_lem_310 ConvexMeasureNs406.mvpoly_poly_eq_lem_20).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (convex_measure_eq_lem_310 ConvexMeasureNs406.mvpoly_poly_eq_lem_20).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2

variable {ρ₀ : CoreArithmeticNs1212 r₀} (m : CombinatoricsGraphStruct40 ρ₀)

theorem core_arithmetic_prop_lem_1262 {x : ConvexMeasureNs406 matrixDef_658} (hx : x.Chain2) (γ : ℝ → ConvexMeasureNs564 I I') (h₀ : γ 0 = ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = IsCombinatoricsGraphLePred62 x y) (b : ℝ) :
    CombinatoricsGraphNs772 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.core_arithmetic_prop_lem_2 ⟨(w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := core_arithmetic_eq_of_matrix_zmod_lem ρ₀ ρ
  rw [← h₀] at L
  have e : (coreArithmeticDef_2674 I I' ρ₀).core_arithmetic_prop_lem_2 ⟨γ 0, 0⟩ γ 0 b = combinatoricsGraphDef_232 ρ₀ x 0 b := by
    rw [combinatoricsGraphDef_232, ← funext hγ, ← (convex_measure_eq_lem_310 ConvexMeasureNs406.mvpoly_poly_eq_lem_20).1, h₀]
    rfl
  have h := CoreArithmeticNs2200.core_arithmetic_prop_lem_2 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h

theorem core_arithmetic_prop_lem_3528 (h : CombinatoricsGraphNs402 r₀) {S : m.W.N.Sub μ} (hS : MatrixLinearNs116 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I) μ S) :
    ∃ S' : W.N.Sub μ, CombinatoricsGraphNs772 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsCoreArithmeticExistsPred26 (F := w.A) (fun u => (u, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) (fun τ => (τ, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) W (U k)) ∧
        ((∃ q, S' = det_ne_zero_of_lin_indep_lem q U) ∨ ∃ p, S' = polynomial_rings_eq_lem_4394 p U) := by
  refine CoreArithmeticNs2200.core_arithmetic_exists_lem_20 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) (core_arithmetic_eq_of_matrix_zmod_lem ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : CombinatoricsGraphNs406 I x := ⟨hx, hI⟩
  exact ⟨_, core_arithmetic_prop_lem_1262 W m hx (fun y => ⟨(IsCombinatoricsGraphLePred62 x y, ConvexMeasureNs406.mvpoly_poly_eq_lem_20), hx'.IsCombinatoricsGraphLePred62 y, combinatorics_graph_lt_lem_304 I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (convex_measure_eq_lem_310 _).1) b, (core_arithmetic_eq_lem_18708 w).core_arithmetic_eq_lem_20268 W h hx' b⟩

theorem core_arithmetic_prop_lem_308 (h : CombinatoricsGraphNs402 r₀) {T : m.W.N.Sub μ} (hT : MatrixLinearNs116 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I') μ T) :
    ∃ T' : W.N.Sub μ, CombinatoricsGraphNs772 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsCoreArithmeticExistsPred26 (F := w.B) (fun u => (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, u)) (fun τ => (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, τ)) W (U k)) ∧
        ((∃ q, T' = det_ne_zero_of_lin_indep_lem q U) ∨ ∃ p, T' = polynomial_rings_eq_lem_4394 p U) := by
  refine CoreArithmeticNs2200.core_arithmetic_exists_lem_20 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) (core_arithmetic_eq_of_matrix_zmod_lem ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : CombinatoricsGraphNs406 I' x := ⟨hx, hI⟩
  exact ⟨_, core_arithmetic_prop_lem_1262 W m hx (fun y => ⟨(ConvexMeasureNs406.mvpoly_poly_eq_lem_20, IsCombinatoricsGraphLePred62 x y), combinatorics_graph_lt_lem_304 I, hx'.IsCombinatoricsGraphLePred62 y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (convex_measure_eq_lem_310 _).2) b, (core_arithmetic_eq_lem_3830 w).core_arithmetic_eq_lem_20268 W h hx' b⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
