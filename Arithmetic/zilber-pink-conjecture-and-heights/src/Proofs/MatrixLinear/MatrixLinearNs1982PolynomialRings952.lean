import Proofs.CoreArithmetic.MatrixLinearNs1982CoreArithmeticIff
import Proofs.PolynomialRings.PComplexAnalytic134
import Proofs.CoreArithmetic.CoreArithmeticNs1726CoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMem
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.MatrixLinear.AbCoreArithmeticExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open Matrix MvPolynomial Filter Topology PureShimura.CombinatoricsGraphNs1064.P PureShimura.L
open PureShimura.ArtinGaloisNs2080 (PolynomialRingsNs410)
open PureShimura.ArtinGaloisNs2080.P (artin_galois_iff_lem_484)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open W (IsPolynomialRingsNeZeroPred CoreArithmeticNs40 CoreArithmeticNs1166 CoreArithmeticNs86 PolynomialRingsNs988)
variable {D : PolynomialRingsNs280} {M k k' : ℕ} {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}

theorem polynomial_rings_prop_lem_952 (p : 0 < M) (d : 3 ∣ M) : ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 M) ((D.core_arithmetic_eq_of_matrix_lem_476 M).relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3)) := by
  have : NeZero M := ⟨p.ne'⟩
  let ψ : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n (ZMod M) := (Int.castRingHom (ZMod M)).mapMatrix
  have : Finite (CoreArithmeticNs1920 D.n (ZMod M)) := inferInstanceAs (Finite (Fin D.n → Fin D.n → ZMod M))
  have le : ((Units.map ψ.toMonoidHom).comp (D.core_arithmetic_eq_of_matrix_lem_476 3).subtype).ker ≤ (D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3) := fun γ h => by
    have z : ψ (γ.1.1 - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact congrArg Units.val h
    exact Subgroup.subset_closure ⟨combinatorics_graph_le_lem_676 γ.2, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (congrFun₂ z i j)⟩
  exact ⟨Subgroup.closure_mono fun γ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩,
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_of_le le).index_ne_zero, le_rfl⟩
theorem witt_subspace_eq_lem_688 (h : D.ArtinGaloisNs1316 M k f) (h' : D.ArtinGaloisNs1316 M k' f') : D.ArtinGaloisNs1316 M (k + k') fun y => f y * f' y :=
  ⟨(CoreArithmeticNs3660 D).mul_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, pow_add, mul_mul_mul_comm]⟩
theorem core_arithmetic_le_lem_4718 (h : D.ArtinGaloisNs1316 M k f) (h' : D.ArtinGaloisNs1316 M k f') : D.ArtinGaloisNs1316 M k fun y => f y - f' y :=
  ⟨(CoreArithmeticNs3660 D).sub_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, mul_sub]⟩
theorem mvpoly_poly_weighted_homog_eq_lem_16 (h : D.ArtinGaloisNs1316 M k f) (a : ℕ) : D.ArtinGaloisNs1316 M (k * a) fun y => f y ^ a :=
  ⟨(CoreArithmeticNs3660 D).pow_mem h.1 a, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, mul_pow, pow_mul]⟩
theorem ideal_submodule_iff_lem_10 {r : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (s : Span D D.X (D.ArtinGaloisNs1316 M k) z) :
    D.ArtinGaloisNs1316 M k f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X := by
  refine ⟨fun h => ?_, fun ⟨f', m, e⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := s.2 f h
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, rfl⟩, fun y hy => (hb y hy).trans (Finset.sum_apply y _ fun i => b i • fun y => z y i).symm⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  refine ⟨core_arithmetic_mem_lem_1202 (sum_mem (S := CoreArithmeticNs3660 D) fun i _ => (CoreArithmeticNs3660 D).smul_mem (s.1 i).1 (b i)) e, fun γ m y hy => ?_⟩
  rw [e hy, e (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 m) hy), Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (b i * ·) ((s.1 i).2 γ m y hy)).trans (mul_left_comm _ _ _)
theorem abs_subset_lem : F.IsAbsMemPred16 := finrank_submodule_eq_lem_24 matrix_linear_eq_lem_10916 submodule_eq_lem_448
theorem mvpoly_poly_abs_ne_zero_lem_2 : D.X ⊆ closure {x | D.CombinatoricsGraphNs366 x} := fun x hx =>
  closure_mono (fun _ => And.right) ((abs_subset_lem D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩)
theorem mvpoly_poly_lin_indep_le_lem {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {x : IsPolynomialRingsEqPred490 D.n ℝ} {i : κ} (n : θ x i ≠ 0) {Q : MvPolynomial κ ℂ}
    (q : Q.IsHomogeneous k) : eval (θ x) Q = θ x i ^ k * eval (linear_recurrence_le_lem θ i x) Q :=
  (congrArg (eval · Q) (show θ x = θ x i • linear_recurrence_le_lem θ i x from _root_.funext fun _ => (mul_div_cancel₀ _ n).symm)).trans (MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q _ _)

theorem matrix_linear_iff_lem_48 (matrix_linear_eq_zero_lem_412 : IsMatrixLinearExistsPred346) (c : ComplexAnalyticNs30 D) (b : ContainsSpecialLinear D) {w r Δ g e : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (E : CoreArithmeticNs40 D M w z Δ) (sum_eq_lem_1310 : ∀ y ∈ D.X, z y ≠ 0)
    {A : Set _} {B : ℝ} (polynomial_rings_eq_lem_2330 : CoreArithmeticNs1166 D M (2 * w) A) (hA : ∀ y ∈ A, D.sd y = 0 ∧ CoreArithmeticNs86 B (z y)) {κ ι : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ}
    (wt : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k) (al : ∀ x, D.CombinatoricsGraphNs366 x → ∃ i, θ x i ≠ 0 ∧ ∀ j, PolynomialRingsNs410 (linear_recurrence_le_lem θ i x j)) {G : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (g1 : ∀ J, D.ArtinGaloisNs1316 M g (G J))
    (g2 : ∀ y ∈ D.X, ∃ J, G J y ≠ 0) (coreArithmeticDef_2204 : ∀ x, D.CombinatoricsGraphNs366 x → ∀ I J, PolynomialRingsNs410 (G I x / G J x)) (core_arithmetic_eq_lem_15206 : w + g = k * e) :
    ∃ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
      (∃ y ∈ D.X, ∃ i, eval (θ y) (P i) ≠ 0) ∧ ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (θ y) (P i)) = s • z y := by
  choose P p1 p2 using fun i J => (wt.2 e _).1 (core_arithmetic_eq_lem_15206 ▸ witt_subspace_eq_lem_688 (E.polynomial_rings_iff_lem_218 i) (g1 J))
  obtain ⟨x₀, x0⟩ := closure_nonempty_iff.1 ⟨_, mvpoly_poly_abs_ne_zero_lem_2 (mvpoly_poly_coeff_le_lem_62 (D := D))⟩
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (sum_eq_lem_1310 x₀ x0.1)
  obtain ⟨J₀, polynomial_rings_not_lem_24⟩ := g2 x₀ x0.1
  obtain ⟨c₀, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := al x₀ x0
  obtain ⟨l, Λ, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := ArtinGaloisNs2080.P.proj κ (right_ne_zero_of_mul (((p2 i₀ J₀ x₀ x0.1).trans (mvpoly_poly_lin_indep_le_lem convexMeasureDef_106 (p1 i₀ J₀))).symm.trans_ne
    (mul_ne_zero n1 polynomial_rings_not_lem_24)))
  have witt_subspace_eq_lem_336 := fun i J => (core_arithmetic_le_lem_1308 (P i J)).1 e (p1 i J)
  have key : ∀ x, D.CombinatoricsGraphNs366 x → ∀ i I j J α β, PolynomialRingsNs410 α → PolynomialRingsNs410 β → z x i * G I x * α = z x j * G J x * β →
      eval (θ x) (map AlgebraicNumbers.subtype (Λ (P i I))) * α = eval (θ x) (map AlgebraicNumbers.subtype (Λ (P j J))) * β := fun x h i I j J α β a a' u => by
    obtain ⟨t, t1, t2⟩ := al x h
    rw [p2 i I x h.1, p2 j J x h.1, mvpoly_poly_lin_indep_le_lem t1 (p1 i I), mvpoly_poly_lin_indep_le_lem t1 (p1 j J), mul_assoc, mul_assoc] at u
    rw [mvpoly_poly_lin_indep_le_lem t1 (witt_subspace_eq_lem_336 i I), mvpoly_poly_lin_indep_le_lem t1 (witt_subspace_eq_lem_336 j J), mul_assoc, mul_assoc, (core_arithmetic_le_lem_1308 _).2 _ t2, (core_arithmetic_le_lem_1308 _).2 _ t2, ← sqrtNormIntegralDef _ _ a, ← sqrtNormIntegralDef _ _ a',
      mul_left_cancel₀ (pow_ne_zero _ t1) u]
  have polynomial_rings_le_lem_1756 : eval (θ x₀) (map AlgebraicNumbers.subtype (Λ (P i₀ J₀))) ≠ 0 := by
    rw [mvpoly_poly_lin_indep_le_lem convexMeasureDef_106 (witt_subspace_eq_lem_336 _ _), (core_arithmetic_le_lem_1308 _).2 _ polynomial_rings_le_lem_1608, l1, mul_one]; exact pow_ne_zero _ convexMeasureDef_106
  have core_arithmetic_exists_lem_182 : ∀ i μ, IsAlgebraic ℚ ((map AlgebraicNumbers.subtype (Λ (P i J₀))).coeff μ) := fun i μ => by
    rw [coeff_map]; exact artin_galois_iff_lem_484.1 (Subtype.prop _)
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin r → ι → MvPolynomial κ ℂ, ∀ i J, map AlgebraicNumbers.subtype (Λ (P i J)) = Q i J := ⟨_, fun _ _ => rfl⟩
  simp only [hQ] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 key polynomial_rings_le_lem_1756
  have matrixMatrixDef_222 : ∀ i J, D.ArtinGaloisNs1316 M (w + g) fun y => eval (θ y) (Q i J) := fun i J => core_arithmetic_eq_lem_15206 ▸ (wt.2 e _).2 ⟨_, witt_subspace_eq_lem_336 i J, fun _ _ => rfl⟩
  have : Nonempty ι := ⟨J₀⟩
  choose! τ hτ using g2
  have con : ∀ i I J, Set.EqOn (fun x => eval (θ x) (Q i I) * G J x) (fun x => eval (θ x) (Q i J) * G I x) D.X := fun i I J =>
    Set.EqOn.of_subset_closure (s := {x | D.CombinatoricsGraphNs366 x}) (fun x h => by
      have := key x h i I i J _ _ (coreArithmeticDef_2204 x h J (τ x)) (coreArithmeticDef_2204 x h I (τ x)) (by ring)
      rwa [mul_div_assoc', mul_div_assoc', div_left_inj' (hτ x h.1)] at this) (cont_deriv_eq_lem_2 c (witt_subspace_eq_lem_688 (matrixMatrixDef_222 i I) (g1 J)).1.1)
      (cont_deriv_eq_lem_2 c (witt_subspace_eq_lem_688 (matrixMatrixDef_222 i J) (g1 I)).1.1) (fun _ q => q.1) mvpoly_poly_abs_ne_zero_lem_2
  obtain ⟨u, hu⟩ : ∃ u : Fin r → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, ∀ i J, ∀ y ∈ D.X, eval (θ y) (Q i J) = u i y * G J y :=
    ⟨fun i y => eval (θ y) (Q i (τ y)) / G (τ y) y, fun i J y hy => by
      rw [div_mul_eq_mul_div, eq_div_iff (hτ y hy)]; exact con i J (τ y) hy⟩
  have matrixLinearDef_580 : ∀ i, D.ArtinGaloisNs1316 M w (u i) := fun i => core_arithmetic_iff_lem_556.1 (matrix_linear_eq_zero_lem_412 D _ _ w g _ _ _ E.pos.1 b (polynomial_rings_prop_lem_952 E.pos.2.1 E.pos.2.2.1) (core_arithmetic_iff_lem_556.2 (matrixMatrixDef_222 i J₀))
    (core_arithmetic_iff_lem_556.2 (g1 J₀)) ⟨x₀, x0.1, polynomial_rings_not_lem_24⟩ ((polynomial_rings_iff_lem_422 c).2 fun v core_arithmetic_eq_lem_15176 => by
      have n := hτ _ (c.bij.1 v core_arithmetic_eq_lem_15176).1
      have a := analytic_exists_lem_6 c (g1 (τ (c.pt v))).1.1 v core_arithmetic_eq_lem_15176
      exact (((analytic_exists_lem_6 c (matrixMatrixDef_222 i (τ (c.pt v))).1.1 v core_arithmetic_eq_lem_15176).div a n).congr (((a.continuousAt.eventually_ne n).and
        (c.op.1.eventually_mem core_arithmetic_eq_lem_15176)).mono fun v' m => (div_eq_iff m.1).2
          (hu i _ _ (c.bij.1 v' m.2).1))).differentiableAt.differentiableWithinAt) (hu i J₀))
  refine ⟨fun i => Q i J₀, fun i => ⟨witt_subspace_eq_lem_336 i J₀, core_arithmetic_exists_lem_182 i⟩, ⟨x₀, x0.1, i₀, polynomial_rings_le_lem_1756⟩, fun y hy => ?_⟩
  obtain ⟨j, n⟩ := Function.ne_iff.1 (sum_eq_lem_1310 y hy)
  refine ⟨u j y * G J₀ y / z y j, _root_.funext fun i => ?_⟩
  have par := polynomial_rings_eq_lem_2330.2 _ (two_mul w).ge _ (core_arithmetic_le_lem_4718 (witt_subspace_eq_lem_688 (matrixLinearDef_580 i) (E.polynomial_rings_iff_lem_218 j)) (witt_subspace_eq_lem_688 (matrixLinearDef_580 j) (E.polynomial_rings_iff_lem_218 i))) (fun x m => by
    obtain ⟨a1, -, s, s0, a2⟩ := hA x m
    have hx := polynomial_rings_eq_lem_2330.1 m
    have := key x (((abs_subset_lem D).2.1 x hx).2 a1) i (τ x) j (τ x) _ _ ((a2 j).1.isAlgebraic.extendScalars Int.cast_injective)
      ((a2 i).1.isAlgebraic.extendScalars Int.cast_injective) (by ring)
    rw [hu _ _ x hx, hu _ _ x hx] at this
    exact mul_left_cancel₀ (mul_ne_zero (hτ x hx) s0) (by linear_combination this)) y hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, hu _ _ y hy]
  linear_combination G J₀ y * par

theorem IsSchemesCurvesNeZeroPred10 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (sum_eq_lem_1946 : MatrixLinearNs806.IsMatrixLinearLtPred46) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) (matrix_linear_eq_zero_lem_412 : IsMatrixLinearExistsPred346) (S : WittSubspaceNs1120) : IsMatrixLinearEqZeroPred24 S :=
  fun D M w r z Δ A B b E sp polynomial_rings_eq_lem_2330 hA => by
  generalize S.C D = C
  obtain ⟨-, p, d, polynomial_rings_lt_lem_158, -⟩ := E.pos
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have core_arithmetic_le_lem_6338 := complex_analytic_eq_lem_476 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478
  have wz := MatrixLinearNs806.Ab.matrix_linear_eq_lem_9372 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_le_lem_6338
  have bs := (C.base M p d).1
  obtain ⟨k, wt⟩ := bs.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  obtain ⟨a, a0, ha⟩ := ArtinGaloisNs2080.P.matrixLinearDef_1020 c a2 card_abs_eq_lem_4 core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 pc hk p d wt
  obtain ⟨⟨β, hβ⟩, -⟩ := PolynomialRingsNs1568.CoreArithmeticNs1726.polynomial_rings_prop_lem_342 matrix_linear_eq_lem_10916 submodule_eq_lem_448 matrix_linear_le_lem_368 D
  have al : ∀ x, D.CombinatoricsGraphNs366 x → ∃ i, C.θ M x i ≠ 0 ∧ ∀ j, PolynomialRingsNs410 (linear_recurrence_le_lem (C.θ M) i x j) := fun x h => (Function.ne_iff.1 (bs.model.ne x h.1)).imp
    fun i n => ⟨n, ArtinGaloisNs2080.P.combinatorics_graph_eq_of_abs_lem a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk p d h ((card_abs_eq_lem_4 D 1).2 1 (combinatorics_graph_le_lem_676 (D.core_arithmetic_eq_of_matrix_lem_476 1).one_mem)) i⟩
  have polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 M (k + 1) fun y => C.θ M y i := fun i =>
    mul_one (k + 1) ▸ (wt.2 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  refine ⟨polynomial_rings_lt_lem_158, fun f => ideal_submodule_iff_lem_10 sp, w * (1 + k * (c.N + 1)), matrix_linear_iff_lem_48 matrix_linear_eq_zero_lem_412 c b E (fun y hy n => ?_) polynomial_rings_eq_lem_2330 hA wt al
    (G := fun (J : Fin (c.N + 1) → _) y => MatrixLinearNs806.deriv_dvd_lem c (fun i x => C.θ M x (J i)) y ^ (k * w))
    (fun J => mvpoly_poly_weighted_homog_eq_lem_16 (wo D c M _ (fun i x => C.θ M x (J i)) fun i => polynomial_rings_iff_lem_218 _) _) (fun y hy => ?_) (fun x h I J => ?_) (by ring)⟩
  · obtain ⟨J, matrix_eq_zero_lem_168⟩ := E.core_arithmetic_eq_lem_19028 β hβ y hy
    exact matrix_eq_zero_lem_168 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  · have : ∃ J : Fin (c.N + 1) → _, MatrixLinearNs806.deriv_dvd_lem c (fun i x => C.θ M x (J i)) y ≠ 0 := by
      first | exact (wz D M _ _ _ p d bs c y hy).2 | exact (wz D M _ _ _ bs c y hy).2 | exact (wz D M _ _ _ p bs c y hy).2
    exact this.imp fun J n => pow_ne_zero _ n
  obtain ⟨i, n, t⟩ := al x h
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := ha I
  obtain ⟨Q', r1, r2, matrix_linear_le_lem_238⟩ := ha J
  have ev : ∀ Q : MvPolynomial _ ℂ, (∀ ν, PolynomialRingsNs410 (Q.coeff ν)) → eval (linear_recurrence_le_lem (C.θ M) i x) Q ∈ AlgebraicNumbers := fun Q h => by
    rw [eval_eq]
    exact sum_mem fun ν _ => mul_mem (artin_galois_iff_lem_484.2 (h ν)) (prod_mem fun j _ => pow_mem (artin_galois_iff_lem_484.2 (t j)) _)
  rw [← div_pow]
  refine (IsAlgebraic.of_pow wt.1 ?_).pow _
  rw [div_pow, matrix_linear_ne_zero_lem_334 x h.1, matrix_linear_le_lem_238 x h.1, mul_div_mul_left _ _ a0, mvpoly_poly_lin_indep_le_lem n witt_subspace_eq_lem_336, mvpoly_poly_lin_indep_le_lem n r1, mul_div_mul_left _ _ (pow_ne_zero _ n)]
  exact artin_galois_iff_lem_484.1 (div_mem (ev Q core_arithmetic_exists_lem_182) (ev Q' r2))

end PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
