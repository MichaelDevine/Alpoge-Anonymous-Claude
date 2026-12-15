module

public import Proofs.CoreArithmetic.CoreArithmeticNs3334PolynomialRingsNs1532Part2

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub

variable {r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} {I I' : Finset matrixDef_658} (w : MatrixStruct102 r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  [Fintype μ']

theorem core_arithmetic_eq_lem_25602 : CoreArithmeticJoinNs w.A.r w.B.r w.r := w.mul

theorem abs_eq_lem_528 {u : w.A.C} (hu : PolynomialRingsNs1532 w.A u) (u' : w.B.C) :
    w.r.MatrixStruct16 (u, u') (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, u') := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [matrix_linear_eq_lem_982 _, w.abs_eq_lem_528 x b u' hx hs]

theorem abs_eq_lem_916 (u : w.A.C) {u' : w.B.C} (hu : PolynomialRingsNs1532 w.B u') :
    w.r.MatrixStruct16 (u, u') (u, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [matrix_linear_eq_lem_982 _, w.abs_eq_lem_916 x b u hx hs]

theorem core_arithmetic_prop_lem_2014 {τ : w.A.R} (hτ : IsMatrixCardExistsPred w.A τ) (τ' : w.B.R) :
    w.r.CoreArithmeticNs898 (τ, τ') (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [matrix_eq_lem_2444 _, w.core_arithmetic_prop_lem_2014 x b τ' hx hs]

theorem core_arithmetic_prop_lem_3216 (τ : w.A.R) {τ' : w.B.R} (hτ : IsMatrixCardExistsPred w.B τ') :
    w.r.CoreArithmeticNs898 (τ, τ') (τ, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [matrix_eq_lem_2444 _, w.core_arithmetic_prop_lem_3216 x b τ hx hs]

theorem matrix_eq_lem_1052 {I : Finset matrixDef_658} (F : MatrixStruct58 r₀ I) :
    F.r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
      (1 : Matrix Unit Unit ℚ) = 1 := by
  simpa using card_eventually_lem F Unit

theorem core_arithmetic_eq_lem_18708 :
    CoreArithmeticNs40 w.A w.r (fun u => (u, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) fun τ => (τ, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := by
  refine ⟨w.matrixDef_46, fun b a m => ?_, fun u hu => abs_eq_lem_528 w hu _, fun τ hτ => core_arithmetic_prop_lem_2014 w hτ _⟩
  have h := w.mul b a m (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : Unit => w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
    (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (1 : Matrix Unit Unit ℚ)
  rw [matrix_eq_lem_1052, mul_one] at h
  refine .trans ?_ ((CoreArithmeticNs760.tensor_liouville_eq_of_matrix_lem _ _ _ _ (Equiv.prodPUnit _).symm
    (Equiv.prodPUnit _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, core_arithmetic_eq_of_matrix_lem_476]

theorem core_arithmetic_eq_lem_3830 :
    CoreArithmeticNs40 w.B w.r (fun u => (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, u)) fun τ => (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, τ) := by
  refine ⟨w.matrixDef_46, fun b a m => ?_, fun u hu => abs_eq_lem_916 w _ hu, fun τ hτ => core_arithmetic_prop_lem_3216 w _ hτ⟩
  have h := w.mul (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : Unit => w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
    (1 : Matrix Unit Unit ℚ) b a m
  rw [matrix_eq_lem_1052, one_mul] at h
  refine .trans ?_ ((CoreArithmeticNs760.tensor_liouville_eq_of_matrix_lem _ _ _ _ (Equiv.punitProd _).symm
    (Equiv.punitProd _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, core_arithmetic_eq_of_matrix_lem_476]

variable {w} {ρ : CoreArithmeticNs1212 w.r}
  (W : ConvexMeasureNs1968 ρ (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, PolynomialRingsNs1532 w.A (a i)) (ha' : ∀ i, PolynomialRingsNs1532 w.B (a' i)) (hb : ∀ k, IsMatrixCardExistsPred w.A (b k))
  (hb' : ∀ k, IsMatrixCardExistsPred w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem core_arithmetic_eq_lem_3592 : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) ((det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)).convexMeasureDef_624
      (polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) *
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k)) := by
  classical
  rw [matrix_eq_lem_142, matrix_eq_lem_1382, matrix_eq_lem_2374, matrix_linear_prop_lem_568 (fun i => abs_eq_lem_528 w (ha i.1) (w.B.pc _))
    (fun k => core_arithmetic_prop_lem_3216 w (w.A.pr _) (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, (core_arithmetic_eq_lem_18708 w).matrix_linear_eq_lem_3426 W ha, (core_arithmetic_eq_lem_3830 w).matrix_eq_lem_1646 W hb',
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr _) a q b' (fun _ => w.B.pc _) p', card_eventually_lem w.B]
  ring

include hb ha' in
theorem core_arithmetic_eq_lem_8158 : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) ((polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)).convexMeasureDef_624
      (det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) *
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i)) := by
  classical
  rw [matrix_eq_lem_142, matrix_eq_lem_2684, matrix_eq_lem_464, inf_comm, matrix_linear_prop_lem_568
    (fun i => abs_eq_lem_916 w (w.A.pc _) (ha' i.2)) (fun k => core_arithmetic_prop_lem_2014 w (hb k.1) (w.B.pr _)),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, (core_arithmetic_eq_lem_18708 w).matrix_eq_lem_1646 W hb,
    (core_arithmetic_eq_lem_3830 w).matrix_linear_eq_lem_3426 W ha',
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) b (fun _ => w.A.pc _) p (fun _ => w.B.pr _) a' q', card_eventually_lem w.A]
  ring

include ha ha' in
theorem core_arithmetic_eq_lem_13428 : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) ((det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)).convexMeasureDef_624
      (det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) *
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i)) := by
  classical
  have hA : ∀ i : ι × μ', w.r.MatrixStruct16 (a i.1, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) _ := fun i => abs_eq_lem_528 w (ha i.1) _
  have hB : ∀ i : μ × ι', w.r.MatrixStruct16 (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i.2) _ := fun i => abs_eq_lem_916 w _ (ha' i.2)
  have matrix_eq_zero_lem_168 := matrix_linear_eq_lem_3426 (a := matrixDef_482 (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a a' μ μ')
    (by rintro (i | i); exacts [hA i, hB i])
    (Matrix.fromCols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ q')) W
  have hm := ConvexMeasureNs826.convex_measure_eq_lem_6674
    (det_ne_zero_of_lin_indep_lem (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => IsAbsExistsPred156 W (a i.1, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
    (det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i.2))
  rw [show (fun i => IsAbsExistsPred156 W (matrixDef_482 (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a a' μ μ' i)) =
      Sum.elim (fun i : ι × μ' => IsAbsExistsPred156 W (a i.1, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
        (fun i : μ × ι' => IsAbsExistsPred156 W (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, a' i.2)) from
      funext (by rintro (i | i) <;> rfl), core_arithmetic_eq_of_matrix_lem_666, matrix_eq_of_card_lem_6 w.matrixDef_46 (core_arithmetic_eq_lem_25602 w)
      (core_arithmetic_prop_of_matrix_lem_18 w.A ha q) (core_arithmetic_prop_of_matrix_lem_18 w.B ha' q') (card_eventually_lem w.A μ) (card_eventually_lem w.B μ')
      (fun i => abs_eq_lem_528 w (ha i)) fun u j => abs_eq_lem_916 w u (ha' j)] at matrix_eq_zero_lem_168
  rw [matrix_linear_eq_lem_3426 hA _ W, matrix_linear_eq_lem_3426 hB _ W,
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    card_eventually_lem w.A, card_eventually_lem w.B] at hm
  rw [matrix_eq_lem_142, matrix_eq_lem_1382, matrix_eq_lem_464, (core_arithmetic_eq_lem_18708 w).matrix_linear_eq_lem_3426 W ha, (core_arithmetic_eq_lem_3830 w).matrix_linear_eq_lem_3426 W ha']
  linarith

include hb hb' in
theorem core_arithmetic_eq_lem_21788 : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) ((polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)).convexMeasureDef_624
      (polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) *
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, b' k)) := by
  classical
  have matrix_eq_zero_lem_168 : ∀ k, w.r.CoreArithmeticNs898 (matrixDef_482 (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) b b' μ μ' k)
      (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := by
    rintro (k | k); exacts [core_arithmetic_prop_lem_2014 w (hb k.1) _, core_arithmetic_prop_lem_3216 w _ (hb' k.2)]
  rw [matrix_eq_lem_142, matrix_eq_lem_2684, matrix_eq_lem_2374, ← core_arithmetic_eq_of_matrix_lem_318, show Sum.elim _ _ =
      fun k => card_eq_lem_12 W (matrixDef_482 (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) b b' μ μ' k) from
      funext (by rintro (k | k) <;> rfl),
    matrix_eq_lem_1646 matrix_eq_zero_lem_168, ← Matrix.one_kronecker_one,
    CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_25602 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _)
      (fun _ => w.B.pc _) 1,
    core_arithmetic_prop_of_matrix_card_lem w.matrixDef_46 (core_arithmetic_eq_lem_25602 w) (core_arithmetic_prop_of_matrix_lem_22 w.A hb p) (core_arithmetic_prop_of_matrix_lem_22 w.B hb' p') (card_eventually_lem w.A μ)
      (card_eventually_lem w.B μ') (fun k => core_arithmetic_prop_lem_2014 w (hb k)) fun τ k => core_arithmetic_prop_lem_3216 w τ (hb' k),
    (core_arithmetic_eq_lem_18708 w).matrix_eq_lem_1646 W hb, (core_arithmetic_eq_lem_3830 w).matrix_eq_lem_1646 W hb', card_eventually_lem w.A, card_eventually_lem w.B]
  ring

theorem finrank_eq_of_submodule_lem_26 {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, IsCoreArithmeticExistsPred26 (F := w.A) (fun u => (u, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
      (fun τ => (τ, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) W (U i))
    (hU' : ∀ i, IsCoreArithmeticExistsPred26 (F := w.B) (fun u => (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, u))
      (fun τ => (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = det_ne_zero_of_lin_indep_lem q U) ∨ ∃ p, S = polynomial_rings_eq_lem_4394 p U)
    (hT : (∃ q, T = det_ne_zero_of_lin_indep_lem q U') ∨ ∃ p, T = polynomial_rings_eq_lem_4394 p U') :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := matrix_exists_lem_206 hU q
    obtain ⟨a', q', ha', e'⟩ := matrix_exists_lem_206 hU' q'
    rw [e, e', core_arithmetic_eq_lem_13428 W ha ha']
  · obtain ⟨a, q, ha, e⟩ := matrix_exists_lem_206 hU q
    obtain ⟨b', p', hb', e'⟩ := matrix_exists_lem_236 hU' p'
    rw [e, e', core_arithmetic_eq_lem_3592 W ha hb']
  · obtain ⟨b, p, hb, e⟩ := matrix_exists_lem_236 hU p
    obtain ⟨a', q', ha', e'⟩ := matrix_exists_lem_206 hU' q'
    rw [e, e', core_arithmetic_eq_lem_8158 W ha' hb]
  · obtain ⟨b, p, hb, e⟩ := matrix_exists_lem_236 hU p
    obtain ⟨b', p', hb', e'⟩ := matrix_exists_lem_236 hU' p'
    rw [e, e', core_arithmetic_eq_lem_21788 W hb hb']

def coreArithmeticDef_848 {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def ConvexMeasureNs564 (I I' : Finset matrixDef_658) : Type := {p : ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658 // CombinatoricsGraphNs406 I p.1 ∧ CombinatoricsGraphNs406 I' p.2}

def coreArithmeticDef_2674 (I I' : Finset matrixDef_658) (ρ₀ : CoreArithmeticNs1212 r₀) :=
  ρ₀.pull (coreArithmeticDef_848 fun p : ConvexMeasureNs564 I I' => p.1.1.add p.1.2)
    (coreArithmeticDef_848 fun p : ConvexMeasureNs564 I I' => p.1.1.add p.1.2)

def coreArithmeticDef_344 (ρ : CoreArithmeticNs1212 w.r) :=
  ρ.pull (coreArithmeticDef_848 fun p : ConvexMeasureNs564 I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (coreArithmeticDef_848 fun p : ConvexMeasureNs564 I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def ConvexMeasureNs564.mvpoly_poly_eq_lem_20 (I I' : Finset matrixDef_658) : ConvexMeasureNs564 I I' :=
  ⟨(ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.mvpoly_poly_eq_lem_20), combinatorics_graph_lt_lem_304 I, combinatorics_graph_lt_lem_304 I'⟩

theorem core_arithmetic_eq_of_matrix_zmod_lem (ρ₀ : CoreArithmeticNs1212 r₀) (ρ : CoreArithmeticNs1212 w.r) :
    CoreArithmeticNs2200 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩ ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩
      (ρ₀.U ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ ⊔ ρ₀.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (ρ₀.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
      (ρ.U ⟨(w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩ ⊔
        ρ.K ⟨(w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩)
      (ρ.K ⟨(w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩) := by
  have e : ConvexMeasureNs406.mvpoly_poly_eq_lem_20.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := (convex_measure_eq_lem_310 _).1
  exact ⟨(congrArg (fun z => ρ₀.U ⟨z, 0⟩ ⊔ ρ₀.K ⟨z, 0⟩) e).symm,
    (congrArg (fun z => ρ₀.K ⟨z, 0⟩) e).symm,
    rfl, rfl, fun b a m => w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m
      (fun k => (b k).c.2) fun i => (a i).c.2⟩

variable {ρ₀ : CoreArithmeticNs1212 r₀} (m : CombinatoricsGraphStruct40 ρ₀)

theorem core_arithmetic_prop_lem_1262 {x : ConvexMeasureNs406 matrixDef_658} (hx : x.Chain2) (γ : ℝ → ConvexMeasureNs564 I I') (h₀ : γ 0 = ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = IsCombinatoricsGraphLePred62 x y) (b : ℝ) :
    CombinatoricsGraphNs772 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩ m.W W Unit
      ((m.F x).step b)
      (W.read Unit (ρ.core_arithmetic_prop_lem_2 ⟨(w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have e : (coreArithmeticDef_2674 I I' ρ₀).core_arithmetic_prop_lem_2 ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩ γ 0 b = combinatoricsGraphDef_232 ρ₀ x 0 b := by
    rw [combinatoricsGraphDef_232, ← funext hγ, ← (convex_measure_eq_lem_310 ConvexMeasureNs406.mvpoly_poly_eq_lem_20).1]; rfl
  rw [m.step x hx b, ← e]
  exact CoreArithmeticNs2200.core_arithmetic_prop_lem_2 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) (by rw [h₀]; exact core_arithmetic_eq_of_matrix_zmod_lem ρ₀ ρ) b

theorem core_arithmetic_prop_lem_3528 (h : CombinatoricsGraphNs402 r₀) {S : m.W.N.Sub μ} (hS : MatrixLinearNs116 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I) μ S) :
    ∃ S' : W.N.Sub μ, CombinatoricsGraphNs772 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩
      m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsCoreArithmeticExistsPred26 (F := w.A) (fun u => (u, w.B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
          (fun τ => (τ, w.B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) W (U k)) ∧
        ((∃ q, S' = det_ne_zero_of_lin_indep_lem q U) ∨ ∃ p, S' = polynomial_rings_eq_lem_4394 p U) := by
  refine (core_arithmetic_eq_of_matrix_zmod_lem ρ₀ ρ).core_arithmetic_exists_lem_20 (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, core_arithmetic_prop_lem_1262 W m hx (fun y => ⟨(IsCombinatoricsGraphLePred62 x y, ConvexMeasureNs406.mvpoly_poly_eq_lem_20),
    CombinatoricsGraphNs406.IsCombinatoricsGraphLePred62 ⟨hx, hI⟩ y, combinatorics_graph_lt_lem_304 I'⟩) (Subtype.ext (by simp
    [ConvexMeasureNs564.mvpoly_poly_eq_lem_20, IsCombinatoricsGraphLePred62])) (fun y => (convex_measure_eq_lem_310 _).1) b,
    (core_arithmetic_eq_lem_18708 w).core_arithmetic_eq_lem_20268 W h ⟨hx, hI⟩ b⟩

theorem core_arithmetic_prop_lem_308 (h : CombinatoricsGraphNs402 r₀) {T : m.W.N.Sub μ} (hT : MatrixLinearNs116 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F I') μ T) :
    ∃ T' : W.N.Sub μ, CombinatoricsGraphNs772 (ρ := coreArithmeticDef_2674 I I' ρ₀) (ρ' := coreArithmeticDef_344 ρ) ⟨ConvexMeasureNs564.mvpoly_poly_eq_lem_20 I I', 0⟩
      m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsCoreArithmeticExistsPred26 (F := w.B) (fun u => (w.A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, u))
          (fun τ => (w.A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, τ)) W (U k)) ∧
        ((∃ q, T' = det_ne_zero_of_lin_indep_lem q U) ∨ ∃ p, T' = polynomial_rings_eq_lem_4394 p U) := by
  refine (core_arithmetic_eq_of_matrix_zmod_lem ρ₀ ρ).core_arithmetic_exists_lem_20 (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, core_arithmetic_prop_lem_1262 W m hx (fun y => ⟨(ConvexMeasureNs406.mvpoly_poly_eq_lem_20, IsCombinatoricsGraphLePred62 x y), combinatorics_graph_lt_lem_304 I,
    CombinatoricsGraphNs406.IsCombinatoricsGraphLePred62 ⟨hx, hI⟩ y⟩) (Subtype.ext (by simp
    [ConvexMeasureNs564.mvpoly_poly_eq_lem_20, IsCombinatoricsGraphLePred62])) (fun y => (convex_measure_eq_lem_310 _).2) b,
    (core_arithmetic_eq_lem_3830 w).core_arithmetic_eq_lem_20268 W h ⟨hx, hI⟩ b⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
