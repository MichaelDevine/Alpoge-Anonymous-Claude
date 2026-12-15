import Proofs.MatrixLinear.AbelianHeightsNs16PolynomialRingsMem
import Proofs.ComplexAnalytic.GCoreArithmeticNs1836
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1144PolynomialRingsNs104

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AbelianHeightsNs16
open Matrix Complex Set Filter Topology MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 AbelianHeightsNs314)
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 PolynomialRingsNs104 core_arithmetic_eq_lem_4272)
open Metric MvPolynomial
variable {D : PolynomialRingsNs280} {Λ Γ : Subgroup (matrixLinearDef_768 D.n)}

def SchemesCurvesNs588 (D : PolynomialRingsNs280) (G : Subgroup (matrixLinearDef_768 D.n)) (U : MatrixLinearNs1520 D.n) (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := ∃ y, D.ArtinGaloisNs1668 U y ∧ S = abelian_heights_le_lem_94 G (D.submoduleAbsDef U y)
theorem complex_analytic_eq_lem_108 (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) {γ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) {U y} (h : D.ArtinGaloisNs1668 U y) :
    D.ArtinGaloisNs1668 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) ∧ arithmeticAction γ '' D.submoduleAbsDef U y = D.submoduleAbsDef (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) := by
  obtain ⟨a, b, -⟩ := complex_analytic_eq_lem_634 D D _ U y ((lv D 1).2 γ (polynomial_rings_eq_lem_90 lv g)) h
  rw [show submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = artinGaloisDef_1108 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨a, b⟩
theorem closed_eq_lem_28 {U y x} (h : x ∈ D.submoduleAbsDef U y) : D.submoduleAbsDef U x = D.submoduleAbsDef U y := Set.ext fun z => and_congr_right fun _ => by
  rw [← sub_add_sub_cancel z x y, (matrixLinearDef_666 U).add_mem_iff_left h.2]
theorem complex_analytic_iff_lem_12 (le : Λ ≤ Γ) (U S') : SchemesCurvesNs588 D Γ U S' ↔ ∃ S, SchemesCurvesNs588 D Λ U S ∧ S' = MatrixLinearNs2372.F.IsAbsExistsPred10 (fun γ : Γ => arithmeticAction γ.1) ⊤ S := by
  simp only [matrix_linear_le_lem_1054]
  exact ⟨fun ⟨y, a, e⟩ => ⟨_, ⟨y, a, rfl⟩, e.trans (matrix_linear_eq_lem_8302 le _).symm⟩,
    fun ⟨_, ⟨y, a, e⟩, e'⟩ => ⟨y, a, (e'.trans (congrArg _ e)).trans (matrix_linear_eq_lem_8302 le _)⟩⟩

theorem complex_analytic_exists_lem_48 (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) {κ : Type} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (K : ArtinGaloisNs206 D θ Γ Λ) :
    MatrixLinearNs2372.F.IsAbsExistsPred300 D.X (matrixMatrixDef_114 D Λ) fun S => ∃ U, SchemesCurvesNs588 D Λ U S := by
  obtain ⟨g1, -, le, -, -, -, -, -, n, gen, sp, -⟩ := K
  have s1 : ∀ S, (∃ U, SchemesCurvesNs588 D Λ U S) → MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Λ) S := fun S ⟨U, y, u, e⟩ => e ▸ sp U y u
  refine ⟨s1, fun W w => ?_⟩
  obtain ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, m⟩ := n.wf {S | (∃ U, SchemesCurvesNs588 D Λ U S) ∧ W ⊆ S}
    ⟨_, ⟨⊤, D.y₀, ⟨ArtinGaloisStruct12 D, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩, rfl⟩,
      fun x v => polynomial_rings_mem_lem_546 _ _ ⟨(linear_recurrence_iff_lem_94.1 w.1).1 v, L.matrix_linear_mem_lem_2534⟩⟩ fun S v => (s1 S v.1).1
  refine ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, ?_⟩
  rintro _ ⟨⟨U', y', u', rfl⟩, l'⟩
  have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ {γ ∈ Λ | (D.submoduleAbsDef U y ∩ arithmeticAction γ '' D.submoduleAbsDef U' y').Nonempty},
      ∃ V, SchemesCurvesNs588 D Λ V (abelian_heights_le_lem_94 Λ (D.submoduleAbsDef U y ∩ arithmeticAction γ '' D.submoduleAbsDef U' y')) := fun γ ⟨g, x, a, b⟩ => by
    obtain ⟨p, q⟩ := complex_analytic_eq_lem_108 lv complex_analytic_eq_lem_634 (g1 (le g)) u'
    rw [q] at b ⊢
    refine ⟨_, x, L.matrix_linear_mem_lem_2098 ((val_fld_3436 D U y u).1 x a).1 ((val_fld_3436 D _ _ p).1 x b).1, congrArg _ ?_⟩
    rw [← closed_eq_lem_28 a, ← closed_eq_lem_28 b]
    exact Set.ext fun z => ⟨fun v => ⟨v.1.1, L.submodule_eq_lem_226.ge ⟨v.1.2, v.2.2⟩⟩,
      fun v => ⟨⟨v.1, (L.submodule_eq_lem_226.le v.2).1⟩, v.1, (L.submodule_eq_lem_226.le v.2).2⟩⟩
  obtain ⟨_, ⟨γ, g, rfl⟩, z⟩ := gen W w _ ((to_countable _).image fun γ => abelian_heights_le_lem_94 Λ (D.submoduleAbsDef U y ∩ arithmeticAction γ '' D.submoduleAbsDef U' y'))
    (forall_mem_image.2 fun γ g => (s1 _ (k γ g)).1) fun x v => by
      obtain ⟨α, a, p, hp, rfl⟩ := l v
      obtain ⟨β, b, q, hq, e⟩ := l' v
      have : p ∈ D.submoduleAbsDef U y ∩ arithmeticAction (α⁻¹ * β) '' D.submoduleAbsDef U' y' := ⟨hp, q, hq, by rw [core_arithmetic_eq_lem_24950, ← e, matrix_linear_eq_lem_4446]⟩
      exact ⟨_, ⟨_, ⟨mul_mem (inv_mem a) b, p, this⟩, rfl⟩, α, a, p, this, rfl⟩
  refine (m ⟨k γ g, z⟩ fun _ ⟨δ, d, x, v, e⟩ => ⟨δ, d, x, v.1, e⟩).trans ?_
  rintro _ ⟨δ, d, _, ⟨-, x, v, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem d g.1, x, v, (core_arithmetic_eq_lem_24950 _ _ x).symm⟩
theorem diff_eq_lem_36 (fr : IsMatrixLinearExistsPred404) {y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} {F : ℂ → MatrixLinearNs718 D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IsFrame D.L D.y₀ (y t) (F t)) :
    DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := by
  obtain ⟨_, T, d, _, -, matrix_linear_eq_lem_6810, -, h⟩ := fr D
  have a1 : DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := fun t u =>
    have k := fun t u => (h _ (f2 t u).1).2.2.2.2.2 _ (f2 t u)
    (((matrix_linear_eq_lem_6810 _).2 ((k t u).2.elim fun _ w => w.2.2.trans_ne w.1)).differentiableAt.comp_differentiableWithinAt t
      (f1 t u)).congr (fun s v => (k s v).1.symm) (k t u).1.symm
  exact a1
theorem complex_analytic_eq_of_diff_on_diff_lem (hc : Lie.IsFinrankClosedConvexExistsPred) (coreArithmeticDef_224 : G.IsComplexAnalyticMemPred) {y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} {F : ℂ → MatrixLinearNs718 D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IsFrame D.L D.y₀ (y t) (F t)) (linear_recurrence_eq_lem_228 : D.ArtinGaloisNs2220 y) {a : ℕ}
    (tr : IsMvpolyPolyExistsPred314 a fun t (p : Fin D.n × Fin (matrixLinearDef_510 D.L D.y₀)) => F t p.1 p.2) : MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 a fun t => D.co D.y₀ (y t) := by
  refine coreArithmeticDef_224 D y (fun t => of fun p q => if h : q.1 < matrixLinearDef_510 D.L D.y₀ then F t p ⟨q, h⟩ else 0) a linear_recurrence_eq_lem_228 (fun p => ?_)
    (fun t u => ⟨?_, ?_⟩) fun j => ?_
  · simp only [MatrixLinearNs2372.artinGaloisDef_934, of_apply]
    split_ifs
    exacts [differentiableOn_pi.1 (differentiableOn_pi.1 f1 _) _, differentiableOn_const _]
  · have : (1 - D.mvpoly_poly_coeff_ne_zero_lem (y t)) * of (F t) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, core_arithmetic_ne_zero_lem_494, ← matrix_eq_lem_994, MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_lt_lem_34 (D := MatrixLinearNs642.MatrixLinearNs2792.polynomial_rings_eq_of_matrix_lem_166 _) (f2 t u).2.1, sub_self]
    ext p q
    simp only [Matrix.mul_apply, of_apply]
    split_ifs with h
    exacts [congrFun (congrFun this p) ⟨q, h⟩, by simp]
  · have le : matrixLinearDef_510 D.L D.y₀ ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
    refine ⟨(1 : CoreArithmeticNs1920 D.n ℂ).submatrix id (Fin.castLE le) * _, Eq.trans ((Matrix.mul_assoc _ _ _).symm.trans
      (congrArg (· * _) ?_)) (matrix_linear_eq_of_matrix_lem_1234 (abs_mem_of_submodule_matrix_lem_4 hc (f2 t u).1) (IsConvexMeasureExistsPred2 (f2 t u).1) (f2 t u).2.1 (f2 t u).2.2).symm⟩
    ext p q
    simp [Matrix.mul_apply, one_apply]
  · by_cases z : ∀ i, (j i).2.1 < matrixLinearDef_510 D.L D.y₀
    · simpa only [MatrixLinearNs2372.artinGaloisDef_934, of_apply, z, dif_pos] using tr fun i => ((j i).1, ⟨_, z i⟩)
    · obtain ⟨i, z⟩ := not_forall.1 z
      exact ⟨X i, X_ne_zero i, fun t _ => (eval_X i).trans (dif_neg z)⟩
theorem prime_eq_lem_34 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (hc : Lie.IsFinrankClosedConvexExistsPred) (fr : IsMatrixLinearExistsPred404) (ch : IsDiffExistsPred10) (as : MatrixLinearNs1428)
    (coreArithmeticDef_224 : G.IsComplexAnalyticMemPred) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (K : ArtinGaloisNs206 D θ Γ Λ)
    (witt_subspace_eq_lem_336 : MatrixLinearNs2372.F.ArtinGaloisStruct628 D.X (matrixMatrixDef_114 D Γ)) (core_arithmetic_exists_lem_1208 : ∀ U y, D.ArtinGaloisNs1668 U y → MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Γ) (abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U y)))
    (d3 : ∀ Z, MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Λ) Z →
      MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) (abelian_heights_le_lem_94 Γ Z) = MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) Z))
    (core_arithmetic_le_lem_3474 : ∀ U y, D.ArtinGaloisNs1668 U y → MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) (abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U y)) = D.finrankDef_12 U y)
    (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (F : ℂ → MatrixLinearNs718 D.L D.y₀) (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IsFrame D.L D.y₀ (y t) (F t)) (linear_recurrence_eq_lem_228 : ∃ t ∈ ball (0 : ℂ) 1, y t ≠ y 0) :
    ∃ S, (∃ U, SchemesCurvesNs588 D Γ U S) ∧ y '' ball 0 1 ⊆ S ∧ ∀ V a, MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Γ) V → y '' ball 0 1 ⊆ V →
      IsMvpolyPolyExistsPred314 a (fun t (p : Fin D.n × Fin (matrixLinearDef_510 D.L D.y₀)) => F t p.1 p.2) →
        MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) S < a + MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) V := by
  obtain ⟨-, -, -, -, -, c, c', -, n, -⟩ := K
  have a1 := diff_eq_lem_36 fr f1 f2
  have a0 := fun a => complex_analytic_eq_of_diff_on_diff_lem hc coreArithmeticDef_224 f1 f2 ⟨differentiableOn_pi.1 a1, fun t u => (f2 t u).1, linear_recurrence_eq_lem_228⟩ (a := a)
  obtain ⟨t₀, h₀, linear_recurrence_eq_lem_228⟩ := linear_recurrence_eq_lem_228
  obtain ⟨-, -, -, -, ψ, -, matrix_linear_eq_lem_12938⟩ := ch D
  have o := mem_ball_self (x := (0 : ℂ)) one_pos
  have a2 : ∀ f, D.ComplexAnalyticNs154 f → AnalyticOnNhd ℂ (fun t => f (y t)) (ball 0 1) := fun f ⟨φ, p, q⟩ =>
    ((p.comp a1 fun t u => ⟨_, (f2 t u).1, rfl⟩).congr fun t u => q _ (f2 t u).1).analyticOnNhd isOpen_ball
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (B.model.ne _ (f2 0 o).1)
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, hρ⟩ := Metric.eventually_nhds_iff_ball.1 (((a2 _ (B.artin_galois_prop_lem_1672 c₀).1 0 o).continuousAt.eventually_ne hc₀).and
    (ball_mem_nhds (0 : ℂ) one_pos))
  have m : ∀ t ∈ ball (0 : ℂ) 1, θ (y (ρ * t)) c₀ ≠ 0 ∧ ρ * t ∈ ball (0 : ℂ) 1 := fun t u => hρ _ (mem_ball_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg IsCoreArithmeticExistsPred468.le]
    exact mul_lt_of_lt_one_right IsCoreArithmeticExistsPred468 (mem_ball_zero_iff.1 u)))
  have pc := (convex_ball (0 : ℂ) 1).isPreconnected
  have ext : ∀ f, D.ComplexAnalyticNs154 f → (∀ t ∈ ball (0 : ℂ) 1, f (y (ρ * t)) = 0) → ∀ t ∈ ball (0 : ℂ) 1, f (y t) = 0 := fun f p q =>
    (a2 f p).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc o (mem_of_superset (ball_mem_nhds 0 IsCoreArithmeticExistsPred468) fun t u =>
      (congrArg (fun s => f (y s)) (mul_div_cancel₀ t (ofReal_ne_zero.2 IsCoreArithmeticExistsPred468.ne')).symm).trans (q _ (mem_ball_zero_iff.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg IsCoreArithmeticExistsPred468.le, div_lt_one IsCoreArithmeticExistsPred468]
        exact mem_ball_zero_iff.1 u))))
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := as D 3 _ θ 𝒯 three_pos dvd_rfl B (fun t => y (ρ * t)) c₀
    ⟨differentiableOn_pi.1 (a1.comp ((differentiable_id.const_mul _).differentiableOn) fun t u => (m t u).2),
      fun t u => (f2 _ (m t u).2).1, by_contra fun z => linear_recurrence_eq_lem_228 ((matrix_linear_eq_lem_12938 _ (f2 t₀ h₀).1).symm.trans ((congrArg ψ (funext fun i =>
        sub_eq_zero.1 (ext (fun x => D.co D.y₀ x i - D.co D.y₀ (y 0) i)
          ⟨_, ((differentiable_apply i).sub_const _).differentiableOn, fun _ _ => rfl⟩ (fun t u => by
            rw [show y (ρ * t) = y (ρ * 0) from by_contra fun w => z ⟨t, u, w⟩, mul_zero, sub_self]) t₀ h₀))).trans
        (matrix_linear_eq_lem_12938 _ (f2 0 o).1)))⟩ fun t u => (m t u).1
  refine ⟨_, ⟨U, _, u1, rfl⟩, forall_mem_image.2 fun t u => by_contra fun z => ?_, fun V a v l tr => ?_⟩
  · obtain ⟨f, ⟨_, p, -⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (linear_recurrence_iff_lem_94.1 (core_arithmetic_exists_lem_1208 U _ u1)).2 _ (f2 t u).1 z
    exact mvpoly_poly_eq_lem_1986 (ext f p (fun s w => polynomial_rings_eq_lem_4406 _ (polynomial_rings_mem_lem_546 _ _ (core_arithmetic_eq_lem_20322 s w))) t u)
  refine (core_arithmetic_le_lem_3474 U _ u1).trans_lt (wittMvpolyPolyDef_84 a (MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) V)
    (fun j => (a0 a tr j).imp fun P b => ⟨b.1, fun t u => b.2 _ (m t u).2⟩) fun j => ?_)
  have hl : ∀ f ∈ MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ, D.ComplexAnalyticNs154 f := fun f ⟨_, P, _, _, e⟩ => e ▸ (mvpoly_poly_mem_lem_102 B.artin_galois_prop_lem_1672 P).1
  have z := (linear_recurrence_eq_lem_500 _ _ _ θ 𝒯 B.model).1 (y '' ball 0 1) (forall_mem_image.2 fun t u => (f2 t u).1) ⟨_, 0, o, rfl⟩
    fun f p f' p' w => ((a2 f (hl f p)).eq_zero_or_eq_zero_of_mul_eq_zero (a2 f' (hl f' p')) (fun t u => w _ ⟨t, u, rfl⟩)
      pc).imp forall_mem_image.2 forall_mem_image.2
  have matrix_linear_mem_lem_1776 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ {x ∈ D.X | ∀ f ∈ MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ, (∀ p ∈ y '' ball 0 1, f p = 0) → f x = 0} :=
    fun t u => ⟨(f2 t u).1, fun _ _ w => w _ ⟨t, u, rfl⟩⟩
  obtain ⟨v1, v2⟩ := (c'.cl V).1 v.1
  obtain ⟨Z, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_exists_lem_46 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 z v1 fun x u => by_contra fun w =>
    let ⟨f, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 (c.IsAbsExistsPred10 v1)).2 x u.1 w
    polynomial_rings_eq_lem_4406 (u.2 f mvpoly_poly_eq_lem_1986 fun p t => polynomial_rings_eq_lem_3516 p ((matrix_linear_le_lem_1054 _ V).ge (polynomial_rings_mem_lem_546 _ _ (l t))))
  rw [← polynomialRingsDef_754, matrix_linear_le_lem_1054] at z matrix_linear_mem_lem_1776
  exact (rel linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 tensorKronecker B.model z ⟨_, matrix_linear_mem_lem_1776 0 o, hc₀⟩ ((d3 Z matrix_linear_ne_zero_lem_38).ge.trans ((n1 _ _ _ witt_subspace_eq_lem_336).2.2.2.1 _ _
    ((matrix_linear_le_lem_1054 Γ Z).ge.trans ((CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_8 matrix_linear_mem_lem_616).trans v2.le)))) j).imp fun R b => ⟨b.1, fun t s => b.2 _ (matrix_linear_mem_lem_1776 _ (m t s).2) (m t s).1⟩

theorem core_arithmetic_eq_zero_lem_8 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (artin_galois_le_lem_2710 : MatrixLinearNs2372.F.AbsStruct64) (linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (hc : Lie.IsFinrankClosedConvexExistsPred)
    (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (fr : IsMatrixLinearExistsPred404) (ch : IsDiffExistsPred10) (primeDef_258 : IsMatrixLinearLtPred70) (ho : IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (polynomial_rings_iff_lem_218 : MvpolyPolyCoeffStruct60) (sp : IsPolynomialRingsExistsPred454)
    (snd : IsConvexMeasureEqPred2 → IsLogNeZeroPred6) : G.IsConvexMeasureEqPred224 := fun poly_prop_of_coeff_lem_4 as al matrixDef_896 coreArithmeticDef_224 _ ge => by
  suffices h : ∀ (D : PolynomialRingsNs280) Γ, SchemesCurvesGaloisNs D.L D.y₀ Γ → IsFinrankAbsExistsPred2 D.L D.y₀ Γ ∧ IsDiffOnDiffExistsPred6 D.L D.y₀ Γ ∧ IsSubmoduleAbsExistsPred88 D.L D.y₀ Γ from
    fun n L J Γ m a => ⟨snd poly_prop_of_coeff_lem_4 n L J Γ m a, h ⟨n, L, J, m⟩ Γ a⟩
  intro D Γ ar
  obtain ⟨r, θ, 𝒯, B⟩ := poly_prop_of_coeff_lem_4 D 3 three_pos dvd_rfl
  obtain ⟨Λ, K⟩ := matrix_linear_eq_lem_7804 n1 tensorKronecker p2 lv matrixDef_896 primeDef_258 ho mvpolyPolyIdealDef_138 polynomial_rings_iff_lem_218 sp B ar
  have witt_subspace_eq_lem_2272 := complex_analytic_exists_lem_48 lv val_fld_3436 complex_analytic_eq_lem_634 K
  have matrixDef_332 := prime_eq_lem_34 n1 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 tensorKronecker hc fr ch as coreArithmeticDef_224 B K
  obtain ⟨g1, core_arithmetic_le_lem_1308, le, core_arithmetic_eq_lem_11026, nm, c, c', n0, n, gen, sp, e⟩ := K
  have t1 : ∀ {G}, G ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 → ∀ U (γ : G), ∃ U', ∀ S, SchemesCurvesNs588 D Λ U S → SchemesCurvesNs588 D Λ U' (arithmeticAction γ.1 '' S) := fun a U γ =>
    ⟨_, fun S ⟨y, u, e⟩ => ⟨_, (complex_analytic_eq_lem_108 lv complex_analytic_eq_lem_634 (a γ.2) u).1, by rw [e, matrix_linear_eq_lem_14052 nm (a γ.2), (complex_analytic_eq_lem_108 lv complex_analytic_eq_lem_634 (a γ.2) u).2]⟩⟩
  obtain ⟨witt_subspace_eq_lem_336, -, -, core_arithmetic_exists_lem_1208, -⟩ := artin_galois_le_lem_2710 _ _ (fun γ : Γ => arithmeticAction γ.1) ⊤ D.X (matrixMatrixDef_114 D Λ) (matrixMatrixDef_114 D Γ) (fun S => ∃ U, SchemesCurvesNs588 D Λ U S)
    (fun S => ∃ U, SchemesCurvesNs588 D Γ U S) n c'.act c'.polynomial_rings_eq_lem_4466 c'.cl (fun S ⟨U, h⟩ γ _ => (t1 g1 U γ).imp fun _ u => u S h) (fun S' => ⟨fun ⟨U, h⟩ => ((complex_analytic_iff_lem_12 le U S').1 h).imp
      fun _ u => ⟨⟨U, u.1⟩, u.2⟩, fun ⟨S, ⟨U, h⟩, e⟩ => ⟨U, (complex_analytic_iff_lem_12 le U S').2 ⟨S, h, e⟩⟩⟩) witt_subspace_eq_lem_2272
  have d3 : ∀ Z, MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Λ) Z →
      MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) (abelian_heights_le_lem_94 Γ Z) = MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) Z) := fun Z z => by
    rw [← matrix_linear_le_lem_1054, ← matrix_linear_le_lem_1054, core_arithmetic_eq_lem_4272 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 z, core_arithmetic_eq_lem_4272 c'.cl n1 n c'.act c'.polynomial_rings_eq_lem_4466 z]
  have core_arithmetic_le_lem_3474 : ∀ U y, D.ArtinGaloisNs1668 U y → MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) (abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U y)) = D.finrankDef_12 U y := fun U y u => by
    rw [← matrix_linear_eq_lem_8302 le, d3 _ (sp U y u), matrix_linear_eq_lem_8302 core_arithmetic_eq_lem_11026, (al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2]
  have mvpoly_poly_le_of_submodule_lem : absDef_2 D.L D.y₀ Γ = fun U y => abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U y) := funext fun U => funext fun y => Set.ext fun _ =>
    ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩
  have ty := c'.core_arithmetic_prop_lem_350 n1 n (t1 g1) (complex_analytic_iff_lem_12 le) witt_subspace_eq_lem_2272 (c.core_arithmetic_prop_lem_1764 n1 n (t1 core_arithmetic_le_lem_1308) (complex_analytic_iff_lem_12 core_arithmetic_eq_lem_11026) witt_subspace_eq_lem_2272 fun V v =>
    (ge D 3 _ θ 𝒯 three_pos dvd_rfl B V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a =>
      ⟨a.1, a.2.elim fun y b => ⟨_, ⟨y, b.1, rfl⟩, b.2⟩⟩⟩)
  unfold IsFinrankAbsExistsPred2 IsDiffOnDiffExistsPred6 IsSubmoduleAbsExistsPred88 IsMatrixLinearLtPred48 IsAbsExistsPred306 IsMatrixLinearExistsPred398 dim chains_2 Subvariety
  rw [e, mvpoly_poly_le_of_submodule_lem]
  exact ⟨⟨fun U y u => ⟨core_arithmetic_exists_lem_1208.1 _ ⟨U, y, u, rfl⟩, core_arithmetic_le_lem_3474 U y u⟩, core_arithmetic_exists_lem_1208.2⟩, matrixDef_332 witt_subspace_eq_lem_336 (fun U y u => (core_arithmetic_exists_lem_1208.1 _ ⟨U, y, u, rfl⟩).1) d3 core_arithmetic_le_lem_3474, fun V v =>
    (ty V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a => ⟨a.1, a.2.elim fun S b => b.1.elim fun y z =>
      ⟨y, z.1, (congrArg (IsLeast _) z.2).mp b.2⟩⟩⟩⟩

end PureShimura.AbelianHeightsNs16
