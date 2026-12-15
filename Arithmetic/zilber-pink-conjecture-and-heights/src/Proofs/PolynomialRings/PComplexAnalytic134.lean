import Proofs.ArtinGalois.PArtinGaloisIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.P
open Matrix Complex MvPolynomial MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem SL IsMatrixLinearLtPred46 IsMatrixLinearExistsPred20 core_arithmetic_dvd_lem_168 matrix_eq_lem_450 artin_galois_eq_lem_6518)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (matrix_linear_mem_of_coeff_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920 det_sum_mem_of_matrix_lem_6)
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)

section
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : MatrixLinearNs1698 A N) {ψ : A →ₐ[ℂ] A} {T T' P : CoreArithmeticNs1920 N ℂ}
def complexAnalyticDef_134 (P : CoreArithmeticNs1920 N ℂ) : MatrixLinearNs1698 A N := ⟨fun a => ∑ b, P b a • R.d b, R.ev⟩
theorem sum_eq_lem_806 (P : CoreArithmeticNs1920 N ℂ) (a : Fin N) (x : A) : (complexAnalyticDef_134 R P).d a x = ∑ b, P b a • R.d b x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := A) (M := A)) _ _) x).trans (Finset.sum_apply _ _ _)
def IsCoreArithmeticEqPred (f : Fin (N + 1) → A) : CoreArithmeticNs1920 (N + 1) ℂ := (R.matrix_linear_ne_zero_lem_760 f).map R.ev
theorem det_eq_lem_354 (f : Fin (N + 1) → A) : R.ev (R.matrix_linear_ne_zero_lem_760 f).det = (IsCoreArithmeticEqPred R f).det := R.ev.map_det _
theorem det_lt_lem_8 (P : CoreArithmeticNs1920 N ℂ) (f : Fin (N + 1) → A) : (complexAnalyticDef_134 R P).matrix_linear_ne_zero_lem_760 f = R.matrix_linear_ne_zero_lem_760 f * (core_arithmetic_eq_lem_17920 1 0 P).map (algebraMap ℂ A) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [MatrixLinearNs1698.matrix_linear_ne_zero_lem_760, core_arithmetic_eq_lem_17920, sum_eq_lem_806, Algebra.smul_def, mul_comm]
theorem matrix_det_eq_lem_26 (P : CoreArithmeticNs1920 N ℂ) (f : Fin (N + 1) → A) : ((complexAnalyticDef_134 R P).matrix_linear_ne_zero_lem_760 f).det = P.det • (R.matrix_linear_ne_zero_lem_760 f).det := by
  rw [det_lt_lem_8, det_mul, ← (algebraMap ℂ A).mapMatrix_apply, ← RingHom.map_det, det_sum_mem_of_matrix_lem_6, one_mul, Algebra.smul_def, mul_comm]
theorem matrix_linear_eq_zero_lem_1542 (P : CoreArithmeticNs1920 N ℂ) (f : Fin (N + 1) → A) : IsCoreArithmeticEqPred (complexAnalyticDef_134 R P) f = IsCoreArithmeticEqPred R f * core_arithmetic_eq_lem_17920 1 0 P := by
  rw [IsCoreArithmeticEqPred, det_lt_lem_8, Matrix.map_mul, Matrix.map_map]
  exact congrArg _ (Matrix.ext fun _ _ => R.ev.commutes _)
theorem matrix_det_sum_eq_lem_34 (z : ℂ) (f : Fin (N + 1) → A) : (R.matrix_linear_ne_zero_lem_760 fun i => z • f i) = z • R.matrix_linear_ne_zero_lem_760 f :=
  Matrix.ext fun i j => Fin.cases rfl (fun a => (R.d a).map_smul z (f i)) j
theorem sum_eq_lem_1670 (f : Fin (N + 1) → A) (g : A) : (R.matrix_linear_ne_zero_lem_760 f).det * g = ∑ r, (R.matrix_linear_ne_zero_lem_760 (Function.update f r g)).det * f r ∧
    ∀ a, (R.matrix_linear_ne_zero_lem_760 f).det * R.d a g = ∑ r, (R.matrix_linear_ne_zero_lem_760 (Function.update f r g)).det * R.d a (f r) := by
  have := fun j => congrFun (mulVec_cramer (R.matrix_linear_ne_zero_lem_760 f)ᵀ (Fin.cons g fun p => R.d p g)) j
  simp only [mulVec, dotProduct, cramer_transpose_apply, det_transpose, Pi.smul_apply, smul_eq_mul, transpose_apply,
    show ∀ r, (R.matrix_linear_ne_zero_lem_760 f).updateRow r (Fin.cons g fun p => R.d p g) = R.matrix_linear_ne_zero_lem_760 (Function.update f r g) from fun r =>
      (Function.comp_update (fun g => (Fin.cons g fun p => R.d p g : Fin (N + 1) → A)) f r g).symm, mul_comm (R.matrix_linear_ne_zero_lem_760 f _ _)] at this
  exact ⟨(this 0).symm, fun a => (this a.succ).symm⟩
theorem matrix_linear_eq_lem_7268 (z : ℂ) : ∀ w x, R.mvpoly_poly_ideal_eq_zero_lem_10 w (z • x) = z * R.mvpoly_poly_ideal_eq_zero_lem_10 w x
  | [], x => map_smul R.ev z x
  | a :: w, x => (congrArg (R.mvpoly_poly_ideal_eq_zero_lem_10 w) ((R.d a).map_smul z x)).trans (matrix_linear_eq_lem_7268 z w _)
variable {R}
theorem polynomial_rings_eq_lem_6160 (h : R.Sub ψ T) (e : T * P = P * T') : (complexAnalyticDef_134 R P).Sub ψ T' := fun x => ⟨(h x).1, fun a => by
  simp only [sum_eq_lem_806, (h x).2, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b l => (T' b a * P l b) • ψ (R.d l x))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  exact congrArg (· • _) (by simpa only [mul_apply, mul_comm] using congrFun₂ e l a)⟩
theorem abs_lt_lem_176 (h : R.Sub ψ T) (f : Fin (N + 1) → A) : (IsCoreArithmeticEqPred R fun i => ψ (f i)) = IsCoreArithmeticEqPred R f * core_arithmetic_eq_lem_17920 1 0 T := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [IsCoreArithmeticEqPred, MatrixLinearNs1698.matrix_linear_ne_zero_lem_760, core_arithmetic_eq_lem_17920, (h _).1, (h _).2, mul_comm]
theorem polynomial_rings_prop_of_mvpoly_poly_lem_974 {Λ : Fin N → ℂ} (h : R.Sub ψ (diagonal Λ)) : ∀ w x, R.mvpoly_poly_ideal_eq_zero_lem_10 w (ψ x) = (w.map Λ).prod * R.mvpoly_poly_ideal_eq_zero_lem_10 w x
  | [], x => (h x).1.trans (one_mul _).symm
  | a :: w, x => by
    rw [MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, (h x).2, Finset.sum_eq_single a (fun b _ n => by rw [diagonal_apply_ne _ n, zero_smul]) (by simp),
      matrix_linear_eq_lem_7268, polynomial_rings_prop_of_mvpoly_poly_lem_974 h w, diagonal_apply_eq, List.map_cons, List.prod_cons, mul_assoc]
theorem abelian_heights_eq_of_mvpoly_poly_lem_10 {A' σ : Type} [CommRing A'] [Algebra ℂ A'] (φ : A →ₐ[ℂ] A') (f : σ → A) (p : MvPolynomial σ ℂ) :
    φ (aeval f p) = aeval (fun i => φ (f i)) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
end

theorem proj (κ : Type) {n : ℂ} (n0 : n ≠ 0) : ∃ (l : ℂ → ℂ) (Λ : MvPolynomial κ ℂ → MvPolynomial κ AlgebraicNumbers), l n = 1 ∧
    (∀ x a, PolynomialRingsNs410 a → l (x * a) = l x * a) ∧ ∀ P, (∀ e, P.IsHomogeneous e → (map AlgebraicNumbers.subtype (Λ P)).IsHomogeneous e) ∧
      ∀ v : κ → ℂ, (∀ i, PolynomialRingsNs410 (v i)) → eval v (map AlgebraicNumbers.subtype (Λ P)) = l (eval v P) := by
  classical
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton AlgebraicNumbers ℂ n).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton AlgebraicNumbers n0)
  have m : ∀ x a, PolynomialRingsNs410 a → (l (x * a) : ℂ) = l x * a := fun x a h => by
    rw [mul_comm, mul_comm _ a]; exact congrArg Subtype.val (l.map_smul ⟨a, artin_galois_iff_lem_484.2 h⟩ x)
  refine ⟨fun x => l x, fun P => ∑ ν ∈ P.support, monomial ν (l (P.coeff ν)),
    congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l n = 1), m, fun P => ⟨fun e h => .map (.sum _ _ _ fun ν a =>
      isHomogeneous_monomial _ (h.degree_eq_sum_deg_support a).symm) _, fun v h => ?_⟩⟩
  beta_reduce
  rw [eval_eq v P, map_sum, map_sum, map_sum l, AddSubmonoidClass.coe_finset_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_monomial, eval_monomial, m _ _ (artin_galois_iff_lem_484.1 (prod_mem fun i _ => _root_.pow_mem (artin_galois_iff_lem_484.2 (h i)) _))]
  rfl

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (c : ComplexAnalyticNs30 D) {k k' M : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {ζ z : ℂ}
  (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : PureShimura.F.CoreArithmeticNs2540)
  (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : IsMatrixLinearLtPred46) (sl : SL) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430)
include abs_subset_lem
include c core_arithmetic_le_lem_6338 in
theorem den {f d : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (a : f ∈ CoreArithmeticNs3660 D) (b : d ∈ CoreArithmeticNs3660 D) (hy : y ∈ D.X) (n : d y ≠ 0)
    (h : ∀ p, D.CombinatoricsGraphNs366 p → d p ≠ 0 → f p = 0) : ∀ x ∈ D.X, f x = 0 :=
  (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 f a d b fun _ hx => Set.EqOn.of_subset_closure (s := {x | D.CombinatoricsGraphNs366 x}) (g := fun _ => 0)
    (fun p q => mul_eq_zero.2 (or_iff_not_imp_right.2 (h p q))) (cont_deriv_eq_lem_2 c (mul_mem a b).1) continuousOn_const
    (fun _ q => q.1) (fun x hx => closure_mono (fun _ => And.right)
      ((abs_subset_lem D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩)) hx).resolve_right fun q => n (q y hy)
include a2 matrix_linear_eq_lem_12148 pc hk
theorem matrix_linear_eq_lem_9136 (p : 0 < M) (d : 3 ∣ M) (h : D.CombinatoricsGraphNs366 x) (a : D.MatrixLinearNs62 D α) (Ψ : CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (H : ∀ σ x' u β M',
    (∀ a, PolynomialRingsNs410 a → σ a = a) → C.SchemesCurvesNs244 σ x x' u → MatrixLinearNs774 M (u M) 1 → D.MatrixLinearNs62 D β → 0 < M' →
    (∀ y y', C.IsMatrixLinearExistsPred124 σ u M' y y' → ∃ v, C.SchemesCurvesNs244 σ (matrix_linear_eq_lem_120 D α y) (matrix_linear_eq_lem_120 D β y') v) → σ (Ψ α x) = Ψ β x') : PolynomialRingsNs410 (Ψ α x) := by
  haveI : Countable (CoreArithmeticNs1920 D.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℚ))
  refine ideal_mem_lem_20 ((a2 AlgebraicNumbers artin_galois_eq_lem_7014).2.1 _ (((Set.countable_univ.prod (abs_subset_lem D).1).image fun q => Ψ q.1 q.2).mono ?_))
  rintro _ ⟨σ, e, rfl⟩
  obtain ⟨x', u, m, g⟩ := (C.ex M σ p d (e _ (artin_galois_iff_lem_484.2 (C.base M p d).2))).1 x h.1
  obtain ⟨x'', v, m', -⟩ := (MatrixLinearNs806.matrixLinearDef_1564 C).tot M _ _ _ _ p d m _ (convexMeasureDef_598 a h.1)
  obtain ⟨β, b, -, -, U⟩ := hk D D (MatrixLinearNs806.matrixLinearDef_1564 C) (MatrixLinearNs806.matrixLinearDef_1564 C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨M', p', U⟩ := U 3 three_pos
  exact ⟨(β, x'), ⟨trivial, (matrix_linear_eq_lem_12148 D C σ x x' u m h).1⟩, (H σ x' u β M' (fun a q => e a (artin_galois_iff_lem_484.2 q)) m g b p'
    fun y y' r => (U y y' r).imp fun _ => And.left).symm⟩
theorem combinatorics_graph_eq_of_abs_lem (p : 0 < M) (d : 3 ∣ M) (h : D.CombinatoricsGraphNs366 x) (a : D.MatrixLinearNs62 D α) (i j : Fin (C.r M)) : PolynomialRingsNs410 (linear_recurrence_le_lem (C.θ M) i x j) :=
  matrix_linear_eq_lem_9136 (C := C) a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk p d h a (fun _ x => linear_recurrence_le_lem (C.θ M) i x j) fun σ x' u _ _ e m g _ _ _ => by
    obtain ⟨-, -, s, s0, hs⟩ := (C.ex M σ p d (e _ (C.base M p d).2)).2 x x' u m g
    simp only [linear_recurrence_le_lem, hs, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]

include lv core_arithmetic_le_lem_6338 wo wz sum_eq_lem_1946 in
theorem matrixLinearDef_1020 (p : 0 < M) (d : 3 ∣ M) (w : AbelianHeightsNs16.ConvexMeasureNs1494 D M (C.θ M) k) : ∃ a : ℂ, a ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous ((c.N + 1) * k + 1) ∧ (∀ ν, PolynomialRingsNs410 (Q.coeff ν)) ∧
      ∀ y ∈ D.X, deriv_dvd_lem c (fun i x => C.θ M x (I i)) y ^ k = a * eval (C.θ M y) Q := by
  obtain ⟨ζ, z, core_arithmetic_le_lem_4728, -, z0, H⟩ := coreArithmeticDef_12 C c a2 core_arithmetic_le_lem_6338 wo wz sum_eq_lem_1946 p d w
  obtain ⟨l, Λ, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := proj (Fin (C.r M)) (inv_ne_zero z0)
  have o := (lv D 1).2 1 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (D.core_arithmetic_eq_of_matrix_lem_476 1).one_mem)
  refine ⟨z⁻¹, inv_ne_zero z0, fun I => ?_⟩
  have IsProdLePred14 := polynomial_rings_eq_lem_1772 (polynomial_rings_ne_zero_lem_96 c wo (F := polynomial_rings_eq_lem_48 C M ∘ I) fun _ => mvpoly_poly_eq_lem_2286 w _) k
  obtain ⟨R, r1, r2⟩ := (w.2 _ _).1 IsProdLePred14
  obtain ⟨i, hi⟩ : ∃ i, polynomial_rings_eq_lem_48 C M i D.y₀ ≠ 0 := Function.ne_iff.1 ((C.base M p d).1.model.ne _ mvpoly_poly_coeff_le_lem_62)
  refine ⟨_, (core_arithmetic_le_lem_1308 R).1 _ r1, fun ν => by rw [coeff_map]; exact artin_galois_iff_lem_484.1 (Subtype.prop _), fun y hy => sub_eq_zero.1
    (den c core_arithmetic_le_lem_6338 abs_subset_lem (f := fun x => deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) x ^ k - z⁻¹ * eval (C.θ M x) (map AlgebraicNumbers.subtype (Λ R))) (d := polynomial_rings_eq_lem_48 C M i)
      (sub_mem IsProdLePred14.1 ((CoreArithmeticNs3660 D).smul_mem (matrix_linear_mem_of_coeff_lem (C.base M p d).1.artin_galois_prop_lem_1672 _) z⁻¹)) (mvpoly_poly_eq_lem_2286 w i).1 mvpoly_poly_coeff_le_lem_62 hi (fun x h n => ?_) y hy)⟩
  have al := matrix_linear_eq_lem_9136 (C := C) a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk p d h o (fun _ x => z * deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) x ^ k / polynomial_rings_eq_lem_48 C M i x ^ ((c.N + 1) * k + 1))
    fun σ x' u _ _ e m g _ _ _ => by
      obtain ⟨s, r, q, q'⟩ := H σ x x' (e _ (core_arithmetic_le_lem_4728.isAlgebraic.extendScalars Int.cast_injective)) ⟨u, m, g⟩
      simp only [q.2.2.1, q.2.2.2, map_div₀, map_mul, map_pow, mul_pow]
      rw [← mul_assoc, q', mul_comm (σ z) (s ^ _), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ q.1)]
  have e : C.θ M x = C.θ M x i • linear_recurrence_le_lem (C.θ M) i x := funext fun j => (mul_div_cancel₀ _ n).symm
  have e1 : deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) x ^ k = _ := r2 x h.1
  refine sub_eq_zero.2 (e1.trans ?_)
  replace n : C.θ M x i ≠ 0 := n
  beta_reduce at al
  have hs := fun Q (q : IsHomogeneous Q ((c.N + 1) * k + 1)) => show eval (C.θ M x) Q = _ from
    (congrArg (eval · Q) e).trans (MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q _ _)
  rw [e1, hs _ r1, mul_div_assoc, polynomial_rings_eq_lem_48, mul_div_cancel_left₀ _ (pow_ne_zero _ n)] at al
  have := sqrtNormIntegralDef z⁻¹ _ al
  rw [inv_mul_cancel_left₀ z0] at this
  rw [hs _ r1, hs _ ((core_arithmetic_le_lem_1308 R).1 _ r1), (core_arithmetic_le_lem_1308 R).2 _ (combinatorics_graph_eq_of_abs_lem a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk p d h o i), this, l1]
  field_simp

variable (C k) in
def complexAnalyticDef_2 (α : CoreArithmeticNs1920 D.n ℚ) : Fin (C.r 3) ⊕ Fin (C.r 3) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ := Sum.elim (mvpolyPolyDef_720 C) fun i => cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i)
variable (C k M) in
def absDef_232 (α : CoreArithmeticNs1920 D.n ℚ) (p : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := polynomial_rings_eq_lem_48 C M p.1 x * complexAnalyticDef_2 C k α p.2 x
theorem polynomial_rings_prop_lem_1444 (g : IsNormExistsPred56 C c k ζ z) (h : D.CombinatoricsGraphNs366 x) (a : D.MatrixLinearNs62 D α) (i : Fin (C.r 3)) : (∀ j, PolynomialRingsNs410 (complexAnalyticDef_2 C k α j x / mvpolyPolyDef_720 C i x)) ∧
    ∀ j, PolynomialRingsNs410 (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k α j x / mvpolyPolyDef_720 C i x ^ ((c.N + 1) * k + 1)) := by
  have az : PolynomialRingsNs410 ζ := g.1.1.isAlgebraic.extendScalars Int.cast_injective
  refine ⟨fun j => matrix_linear_eq_lem_9136 (C := C) a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk three_pos dvd_rfl h a (fun α x => complexAnalyticDef_2 C k α j x / mvpolyPolyDef_720 C i x) ?_, fun j =>
    matrix_linear_eq_lem_9136 (C := C) a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk three_pos dvd_rfl h a (fun α x => z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k α j x / mvpolyPolyDef_720 C i x ^ ((c.N + 1) * k + 1)) ?_⟩ <;>
    intro σ x' u β M' e m _ b p U <;> obtain ⟨s, s0, t, t'⟩ := g.2.2 σ u α β M' (e _ az) a b p U x x' ⟨u, m, artin_galois_eq_lem_6518⟩
  · have : complexAnalyticDef_2 C k β j x' = s * σ (complexAnalyticDef_2 C k α j x) := Sum.rec (fun j => (t j).1) (fun j => (t j).2) j
    simp only [this, (t i).1, map_div₀, mul_div_mul_left _ _ s0]
  · simp only [t', (t i).1, map_div₀, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
omit abs_subset_lem a2 matrix_linear_eq_lem_12148 pc hk in
include hc ce cn in
theorem polynomial_rings_eq_lem_4994 (w : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k) (w' : AbelianHeightsNs16.ConvexMeasureNs1494 D M (C.θ M) k') (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (hx : x ∈ D.X) :
    deriv_dvd_lem c (absDef_232 C k M α ∘ fun r => (t, .inl (I r))) x = polynomial_rings_eq_lem_48 C M t x ^ (c.N + 1) * deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) x :=
  matrix_det_card_eq_lem_2 c hc ce cn (F := polynomial_rings_eq_lem_48 C 3 ∘ I) hx (mvpoly_poly_eq_lem_2286 w' t).1.1 fun _ => (mvpoly_poly_eq_lem_2286 w _).1.1
include hc ce cn lv wo wz sum_eq_lem_1946 sl
theorem polynomial_rings_eq_lem_6582 (w : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k) (p : 0 < M) (d : 3 ∣ M) (w' : AbelianHeightsNs16.ConvexMeasureNs1494 D M (C.θ M) k') (g : IsNormExistsPred56 C c k ζ z) (h : D.CombinatoricsGraphNs366 x)
    (a : D.MatrixLinearNs62 D α) (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (J : Fin (c.N + 1) → _) :
    PolynomialRingsNs410 (deriv_dvd_lem c (absDef_232 C k M α ∘ J) x / deriv_dvd_lem c (absDef_232 C k M α ∘ fun r => (t, .inl (I r))) x) := by
  refine matrix_linear_eq_lem_9136 (C := C) a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk p d h a (fun α x => deriv_dvd_lem c (absDef_232 C k M α ∘ J) x / deriv_dvd_lem c (absDef_232 C k M α ∘ fun r => (t, .inl (I r))) x)
    fun σ x' u β M' e m g' b p' U => ?_
  have e' := e _ (C.base M p d).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * (M * M') := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * (M * M') := (d₁.mul_right _).mul_right _
  have h_step_hyp_28846 : M ∣ M₁ * M₂ * (M * M') := (dvd_mul_right _ _).mul_left _
  have f₀ := fun i => polynomial_rings_eq_lem_7414 lv d₃ (mvpoly_poly_eq_lem_2286 w i)
  have E := sum_eq_lem_1946 D C c σ x x' u _ (k' + k) _ (absDef_232 C k M α) (absDef_232 C k M β) p₃ d₃ m (fun q => ⟨witt_subspace_eq_lem_688 (polynomial_rings_eq_lem_7414 lv h_step_hyp_28846 (mvpoly_poly_eq_lem_2286 w' _))
    (Sum.rec (motive := fun j => D.ArtinGaloisNs1316 _ k (complexAnalyticDef_2 C k α j)) f₀ (fun i => polynomial_rings_eq_lem_7414 lv ((dvd_mul_right M₁ M₂).mul_right _) (f₁ i)) q.2),
    witt_subspace_eq_lem_688 (polynomial_rings_eq_lem_7414 lv h_step_hyp_28846 (mvpoly_poly_eq_lem_2286 w' _)) (Sum.rec (motive := fun j => D.ArtinGaloisNs1316 _ k (complexAnalyticDef_2 C k β j)) f₀
      (fun i => polynomial_rings_eq_lem_7414 lv ((dvd_mul_left M₂ M₁).mul_right _) (f₂ i)) q.2)⟩) fun y y' r => by
      have deriv_norm_integral_le_lem_2 := ((MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ x x' u m).2.2.2 _ y y' p₃ d₃ r).1
      obtain ⟨v, m₁, g₁⟩ := deriv_norm_integral_le_lem_2 M h_step_hyp_28846
      obtain ⟨s, r, q⟩ := matrix_linear_eq_of_mvpoly_poly_lem_4 C c wz sum_eq_lem_1946 p d w' e' ⟨v, m₁, core_arithmetic_dvd_lem_168 g₁ g'⟩
      obtain ⟨s', s0, t, -⟩ := g.2.2 σ u α β M' (e _ (g.1.1.isAlgebraic.extendScalars Int.cast_injective)) a b p' U y y'
        (deriv_norm_integral_le_lem_2 M' ((dvd_mul_left _ _).mul_left _))
      refine ⟨s * s', mul_ne_zero q.1 s0, funext fun j => ?_⟩
      have : complexAnalyticDef_2 C k β j.2 y' = s' * σ (complexAnalyticDef_2 C k α j.2 y) := Sum.rec (motive := fun j => complexAnalyticDef_2 C k β j y' = s' * σ (complexAnalyticDef_2 C k α j y))
        (fun j => (t j).1) (fun j => (t j).2) j.2
      rw [Pi.smul_apply, smul_eq_mul, absDef_232, absDef_232, this, q.2.2.1, map_mul, mul_mul_mul_comm]
  obtain ⟨s, -, s0, -, q, -⟩ := matrix_linear_eq_of_mvpoly_poly_lem_4 C c wz sum_eq_lem_1946 p d w' e' ⟨u, m, g'⟩
  obtain ⟨-, r, -, abelianHeightsDef_526, -, q'⟩ := matrix_linear_eq_of_mvpoly_poly_lem_4 C c wz sum_eq_lem_1946 three_pos dvd_rfl w (e _ (C.base 3 three_pos dvd_rfl).2) ⟨u, m, (C.wf _ _ _ _ m).2.2.1⟩
  have e0 : deriv_dvd_lem c (absDef_232 C k M β ∘ fun r => (t, .inl (I r))) x' =
      s ^ (c.N + 1) * r * σ (deriv_dvd_lem c (absDef_232 C k M α ∘ fun r => (t, .inl (I r))) x) := by
    rw [polynomial_rings_eq_lem_4994 c hc ce cn w w' t I h.1, polynomial_rings_eq_lem_4994 c hc ce cn w w' t I (C.wf _ _ _ _ m).2.1, q, q', map_mul, map_pow]; ring
  beta_reduce
  by_cases n : deriv_dvd_lem c (absDef_232 C k M α ∘ fun r => (t, .inl (I r))) x = 0
  · rw [e0, n, map_zero, mul_zero, div_zero, div_zero, map_zero]
  · rw [matrix_linear_exists_lem_692 E n e0 J, e0, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ s0) abelianHeightsDef_526), map_div₀]

end PureShimura.ArtinGaloisNs2080.P
