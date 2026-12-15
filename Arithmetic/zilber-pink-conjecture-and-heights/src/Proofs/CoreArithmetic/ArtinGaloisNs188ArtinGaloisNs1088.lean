import Proofs.PolynomialRings.ArtinGaloisNs188PolynomialRingsEq
import Proofs.PolynomialRings.MatrixLinearNs2118PolynomialRingsLt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
open PureShimura PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 Matrix PureShimura.PolynomialRingsNs1568.K PureShimura.MatrixLinearNs1676.MatrixLinearNs2118 PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 CoreArithmeticNs40 IsMatrixMatrixExistsPred24 deriv_eq_zero_lem)
variable {D : PolynomialRingsNs280} {t α : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {B B' N M k k' : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
def ArtinGaloisNs1088 (t : CoreArithmeticNs1920 D.n ℚ) (B : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ l, CoreArithmeticNs3740.SchemesCurvesNs922 D B t l ∧ coreArithmeticDef_224 l y = y ∧ W.IsMultiplicativeSpectrumPoint D B y
def CoreArithmeticCalculusNs (M k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := D.ArtinGaloisNs1316 M k f ∧ ∃ y ∈ D.X, f y ≠ 0
theorem ArtinGaloisNs1088.mono (h : ArtinGaloisNs1088 t B y) (l : B ≤ B') : ArtinGaloisNs1088 t B' y := h.imp fun _ u => ⟨matrix_linear_le_lem_2302 u.1 l, u.2.1, abelian_heights_le_lem_1046 u.2.2 l⟩
theorem ArtinGaloisNs1088.convex_measure_mem_lem_12 (h : ArtinGaloisNs1088 t B y) : y ∈ D.X := h.elim fun _ u => u.2.2.1.1
theorem ArtinGaloisNs1088.matrix_linear_eq_lem_120 (gp : CoreArithmeticNs3740.IsPolynomialRingsIffPred) (a : D.MatrixLinearNs62 D α) (m : artin_galois_iff_lem_86 α ∈ W.CoreArithmeticNs4008 D) (d : IsMatrixMatrixExistsPred24 N α) (d' : IsMatrixMatrixExistsPred24 N α⁻¹) (h : ArtinGaloisNs1088 t B y) (l : N * B ≤ B')
    (l' : B * N ^ 2 * N ≤ B') : ArtinGaloisNs1088 t B' (coreArithmeticDef_224 α y) := by
  obtain ⟨u, ⟨β, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩, e⟩, e', s⟩ := h
  have i := mul_eq_one_comm.1 (artinGaloisDef_752 a)
  exact ⟨α * u * α⁻¹, ⟨α * β, ⟨det_eq_lem_328 a mvpoly_poly_eq_lem_1986, (congrArg (· ∈ W.CoreArithmeticNs4008 D) (L.matrix_eq_lem_2850 α β)).mpr (((gp D).2.2.1 _ m).2.2 _ polynomial_rings_eq_lem_4406),
    matrix_linear_eq_lem_4126 (combinatorics_graph_eq_lem_24 d polynomial_rings_eq_lem_3516) l⟩, by rw [mul_assoc, ← mul_assoc α⁻¹, i, one_mul, mul_assoc, e, mul_assoc]⟩,
    by rw [← matrix_linear_eq_of_matrix_lem_776, mul_assoc, i, mul_one, matrix_linear_eq_of_matrix_lem_776, e'], abelian_heights_le_lem_1046 (matrix_linear_prop_lem_1582 a d d' s) l'⟩
theorem CoreArithmeticCalculusNs.mul (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (h : CoreArithmeticCalculusNs M k f) (h' : CoreArithmeticCalculusNs M k' g) : CoreArithmeticCalculusNs M (k + k') fun y => f y * g y := ⟨witt_subspace_eq_lem_688 h.1 h'.1, by_contra fun n =>
  (schemes_curves_eq_zero_of_diff_on_diff_lem matrix_linear_le_of_matrix_lem_2 h.1.1.1 h'.1.1.1 fun y m => by_contra fun z => n ⟨y, m, z⟩).elim (fun u => h.2.elim fun y m => m.2 (u y m.1))
    fun u => h'.2.elim fun y m => m.2 (u y m.1)⟩
theorem core_arithmetic_le_lem_4718 (h : D.ArtinGaloisNs1316 M k f) (h' : D.ArtinGaloisNs1316 M k g) : D.ArtinGaloisNs1316 M k fun y => f y - g y :=
  ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).sub_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem core_arithmetic_eq_lem_16332 {w r : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (E : CoreArithmeticNs40 D M w z B) (l : B ≤ B') : CoreArithmeticNs40 D M w z B' :=
  ⟨⟨E.pos.1, E.pos.2.1, E.pos.2.2.1, E.pos.2.2.2.1, E.pos.2.2.2.2.trans l⟩, E.polynomial_rings_iff_lem_218, E.sep, E.core_arithmetic_eq_lem_19028, E.int, fun M' k n f a b c =>
    (E.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), E.matrix_linear_prop_lem_1924, E.core_arithmetic_eq_zero_lem_48, E.core_arithmetic_eq_lem_25296⟩
theorem core_arithmetic_exists_lem_52 (h : MatrixLinearNs1734 B α) : IsMatrixMatrixExistsPred24 B.factorial α := ⟨_, B.factorial_pos, le_rfl, fun i j =>
  Nat.dvd_factorial (α i j).den_pos ((CoreArithmeticNs186.norm_le_lem_130 B _ (MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1⟩
theorem submodule_eq_lem_242 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear B) : ∃ s : Sc, (∀ j, s.convex_measure_le_lem_54 j = F^[j] B) ∧ (∀ j, F (s.convex_measure_le_lem_54 j) = s.convex_measure_le_lem_54 (j + 1)) ∧
    ∀ i j k, k ≤ 9 * i → A k (s.convex_measure_le_lem_54 j) ≤ s.convex_measure_le_lem_54 (i + j) := ⟨coreArithmeticDef_1832 g b, fun _ => rfl, fun j => ((coreArithmeticDef_1832 g b).computable_eq_lem_30 j).symm, fun i j _ h =>
  (core_arithmetic_le_lem_2526 g h _).trans_eq (Function.iterate_add_apply F i j B).symm⟩

theorem artin_galois_eq_lem_2130 : IsPolynomialRingsEqPred234 := fun matrix_linear_le_of_matrix_lem_2 gp iso matrix_eq_lem_1402 val_iff_lem_392 polynomial_rings_eq_lem_4330 polynomial_rings_eq_lem_5442 matrix_linear_eq_lem_3232 artin_galois_eq_lem_1990 F g D R Q ⟨t, Z⟩ B hB M L => by
  have lv : ∀ {M b}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → CoreArithmeticNs3740.ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 M) b := fun p d i => ⟨(polynomial_rings_prop_lem_952 p d).1, (polynomial_rings_prop_lem_952 p d).2.1, (polynomial_rings_prop_lem_952 p d).2.2.trans i⟩
  have schemesCurvesDef_666 : ∀ b, B ≤ b → ∀ {M k k' f V}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → k + k' ≤ b → D.ArtinGaloisNs1316 M k f → CoreArithmeticCalculusNs M k' V →
      (∀ y, ArtinGaloisNs1088 t (F b) y ∧ V y ≠ 0 → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun b hb M k k' f V p d i IsCoreArithmeticLePred110 a v h =>
    (schemes_curves_eq_zero_of_diff_on_diff_lem matrix_linear_le_of_matrix_lem_2 a.1.1 v.1.1.1 ((Z b (le_trans hB hb)).1 _ _ IsCoreArithmeticLePred110 _ (lv p d i) (core_arithmetic_iff_lem_556.2 (witt_subspace_eq_lem_688 a v.1)) fun l y m e s =>
      mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => h y ⟨⟨l, m, e, s⟩, n⟩))).resolve_right fun n => v.2.elim fun y m => m.2 (n y m.1)
  obtain ⟨w, em, submoduleDef_176⟩ := (Z B hB).2 M L
  obtain ⟨s₀, e₀, h_step_hyp_18568, -⟩ := submodule_eq_lem_242 g (le_trans Q.sd.1 hB)
  have b₀ : ∀ j, B ≤ s₀.convex_measure_le_lem_54 j := fun j => (e₀ 0).ge.trans s₀.up
  obtain ⟨r, z, u, v, li, sp, k, n, p⟩ := submoduleDef_176 (F (s₀.convex_measure_le_lem_54 3)) ((b₀ _).trans_eq (h_step_hyp_18568 3).symm)
  have E := em r z li sp
  refine ⟨w, r, z, core_arithmetic_eq_lem_16332 E (((e₀ 1).ge.trans s₀.up).trans_eq (e₀ 99)), fun B' hB' y cm => ?_⟩
  obtain ⟨s, e, mvpoly_poly_ideal_mem_lem_34, polynomialRingsDef_692⟩ := submodule_eq_lem_242 g (le_trans Q.sd.1 (le_trans hB hB'))
  have matrixLinearDef_1370 : ∀ j, s₀.convex_measure_le_lem_54 j ≤ s.convex_measure_le_lem_54 j := fun j => (e₀ j).trans_le ((g.mono.iterate j hB').trans_eq (e j).symm)
  have b : ∀ j, B ≤ s.convex_measure_le_lem_54 j := fun j => (b₀ j).trans (matrixLinearDef_1370 j)
  have IsCoreArithmeticEqPred2272 : R ≤ B' := le_trans hB hB'
  obtain ⟨α, a1, a2, N⟩ := artin_galois_eq_lem_1990 D B' y ⟨le_trans Q.sd.1 IsCoreArithmeticEqPred2272, ⟨Q.sd.2.1.1.trans IsCoreArithmeticEqPred2272, fun i j k => (Q.sd.2.1.2 i j k).trans (Nat.cast_le.2 IsCoreArithmeticEqPred2272)⟩,
    fun i => polynomial_rings_le_lem_1476 (Q.sd.2.2 i) IsCoreArithmeticEqPred2272⟩ cm
  have : CoreArithmeticNs1070 s (A 20 B') 3 := ⟨(core_arithmetic_le_lem_2526 g (n := 3) (by omega) B').trans_eq (e 3).symm⟩
  obtain ⟨q, j, q0, ql, ideal_zmod_eventually_lem, hs⟩ := polynomial_rings_eq_lem_5442 D α _ N.1.1 (core_arithmetic_exists_lem_52 a1) (core_arithmetic_exists_lem_52 a2)
  have mv : ∀ {x}, ArtinGaloisNs1088 t (F (s.convex_measure_le_lem_54 17)) x → ArtinGaloisNs1088 t (s.convex_measure_le_lem_54 21) x ∧ ArtinGaloisNs1088 t (s.convex_measure_le_lem_54 21) (coreArithmeticDef_224 α x) := fun h => by
    rw [mvpoly_poly_ideal_mem_lem_34] at h
    exact ⟨h.mono s.up, h.matrix_linear_eq_lem_120 gp N.1.1 N.2.1 (core_arithmetic_exists_lem_52 a1) (core_arithmetic_exists_lem_52 a2) (absDef s _ _) (absDef s _ _)⟩
  have : CoreArithmeticNs1070 s q 5 := ⟨ql.trans (absDef s _ _)⟩
  have n₀ : CoreArithmeticNs1070 s₀ D.n 0 := ⟨Q.sd.2.1.1.trans (le_trans hB (b₀ 0))⟩
  have m₀ : CoreArithmeticNs1070 s₀ M 0 := ⟨L.2.2.trans (b₀ 0)⟩
  have : CoreArithmeticNs1070 s D.n 0 := ⟨n₀.le.trans (matrixLinearDef_1370 0)⟩
  have : CoreArithmeticNs1070 s (deriv_eq_zero_lem D) 0 := ⟨finrank_submodule_le_lem_8.trans (absDef s _ _)⟩
  have : CoreArithmeticNs1070 s M 0 := ⟨m₀.le.trans (matrixLinearDef_1370 0)⟩
  have L₁ : ConvexMeasureSitesNs (M * q) (s.convex_measure_le_lem_54 6) := ⟨mul_pos L.1 q0, L.2.1.mul_right q, absDef s _ _⟩
  obtain ⟨w₁, em₁, h_step_hyp_24880⟩ := (Z _ (le_trans hB (b 6))).2 _ L₁
  obtain ⟨r₁, z₁, u₁, v₁, h_step_hyp_42098, h_step_hyp_20440, k₁, n₁, p₁⟩ := h_step_hyp_24880 (s.convex_measure_le_lem_54 21) s.up
  obtain ⟨r', z', u', v', h_eq_hyp_3382, h_exists_hyp_290, k', n', p'⟩ := submoduleDef_176 (s.convex_measure_le_lem_54 21) (b 21)
  have E₁ := em₁ _ _ h_step_hyp_42098 h_step_hyp_20440
  have E' := em _ _ h_eq_hyp_3382 h_exists_hyp_290
  replace n : CoreArithmeticCalculusNs M u v := ⟨core_arithmetic_iff_lem_556.1 n.1, n.2⟩
  replace n' : CoreArithmeticCalculusNs M u' v' := ⟨core_arithmetic_iff_lem_556.1 n'.1, n'.2⟩
  replace n₁ : CoreArithmeticCalculusNs (M * q) u₁ v₁ := ⟨core_arithmetic_iff_lem_556.1 n₁.1, n₁.2⟩
  replace p : ∀ x, ArtinGaloisNs1088 t (F (s₀.convex_measure_le_lem_54 3)) x → v x ≠ 0 → PolynomialRingsNs402 (s.convex_measure_le_lem_54 22) (z x) := fun x ⟨l, c⟩ h =>
    polynomial_rings_eq_lem_360 (p l x c.1 c.2.1 c.2.2 h) (by rw [h_step_hyp_18568, h_step_hyp_18568]; exact (matrixLinearDef_1370 _).trans s.up)
  replace p' : ∀ x, ArtinGaloisNs1088 t (s.convex_measure_le_lem_54 21) x → v' x ≠ 0 → PolynomialRingsNs402 (s.convex_measure_le_lem_54 22) (z' x) := fun x ⟨l, c⟩ h => polynomial_rings_eq_lem_360 (p' l x c.1 c.2.1 c.2.2 h) (mvpoly_poly_ideal_mem_lem_34 21).le
  replace p₁ : ∀ x, ArtinGaloisNs1088 t (s.convex_measure_le_lem_54 21) x → v₁ x ≠ 0 → PolynomialRingsNs402 (s.convex_measure_le_lem_54 22) (z₁ x) := fun x ⟨l, c⟩ h => polynomial_rings_eq_lem_360 (p₁ l x c.1 c.2.1 c.2.2 h) (mvpoly_poly_ideal_mem_lem_34 21).le
  clear em em₁ submoduleDef_176 h_step_hyp_24880 Z h_step_hyp_42098 h_step_hyp_20440 li
  have f₀ : ∀ {x}, x ≤ F B → CoreArithmeticNs1070 s₀ x 1 ∧ CoreArithmeticNs1070 s x 1 := fun h => ⟨⟨h.trans (e₀ 1).ge⟩, ⟨(h.trans (e₀ 1).ge).trans (matrixLinearDef_1370 1)⟩⟩
  obtain ⟨⟨_, _⟩, ⟨-, _⟩, ⟨-, _⟩, ⟨_, -⟩, _, _⟩ := And.intro (f₀ (le_of_add_le_left E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right
    E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right E'.pos.2.2.2.2)) (And.intro (f₀ k) (f₀ k'))))
  have : CoreArithmeticNs1070 s w₁ 7 := ⟨(le_of_add_le_left E₁.pos.2.2.2.2).trans (mvpoly_poly_ideal_mem_lem_34 6).le⟩
  have : CoreArithmeticNs1070 s r₁ 7 := ⟨(le_of_add_le_right E₁.pos.2.2.2.2).trans (mvpoly_poly_ideal_mem_lem_34 6).le⟩
  have : CoreArithmeticNs1070 s u₁ 7 := ⟨k₁.trans (mvpoly_poly_ideal_mem_lem_34 6).le⟩
  have matrixDef_332 : ∀ x ∈ D.X, coreArithmeticDef_224 α x ∈ D.X := N.1.1.2.2.2
  have hy : y ∈ D.X := cm.1.1
  have core_arithmetic_eq_zero_lem_70 : ∀ x ∈ D.X, ConvexMeasureNs1122 (z' (coreArithmeticDef_224 α x)) (j x ^ w • z' (coreArithmeticDef_224 α x)) := fun x hx => ⟨_, pow_ne_zero _ (ideal_zmod_eventually_lem x hx), rfl⟩
  obtain ⟨core_arithmetic_eq_lem_10620, fx⟩ := matrix_linear_eq_lem_3232 D M w r' z' (fun x => j x ^ w • z' (coreArithmeticDef_224 α x)) _ _ _ _ z₁ _ α y hy E' E₁ N (dvd_mul_right _ _) ⟨fun i => (hs M w _ (E'.polynomial_rings_iff_lem_218 i)).1, fun k f h => by
    obtain ⟨G, g1, g2⟩ := (hs _ _ f h).2
    obtain ⟨C, hC⟩ := (matrix_linear_lt_lem_442 E' (mul_pos L₁.1 q0) ((dvd_mul_right _ _).mul_right _)).2 k G g1
    refine ⟨C, fun x hx => ?_⟩
    rw [g2 x hx, norm_mul, norm_smul, mul_pow, norm_pow, norm_pow, ← pow_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC _ (matrixDef_332 x hx)) (by positivity)⟩ core_arithmetic_eq_zero_lem_70
  obtain ⟨nz, ind, -⟩ := val_iff_lem_392 D _ _ _ _ L₁.1 L₁.2.1 (Nat.add_pos_left E₁.pos.2.2.2.1 _) core_arithmetic_eq_lem_10620
  have V : CoreArithmeticCalculusNs (M * q) (u₁ + (u' + u')) fun x => v₁ x * (v' x * (j x ^ u' * v' (coreArithmeticDef_224 α x))) :=
    n₁.mul matrix_linear_le_of_matrix_lem_2 (CoreArithmeticCalculusNs.mul matrix_linear_le_of_matrix_lem_2 ⟨witt_subspace_eq_lem_1516 n'.1 (dvd_mul_right _ _), n'.2⟩ ⟨(hs M u' _ n'.1).1, n'.2.elim fun x m =>
      have c : coreArithmeticDef_224 α⁻¹ x ∈ D.X := (det_eq_lem_346 N.1.1).2.2.2 x m.1
      ⟨_, c, mul_ne_zero (pow_ne_zero _ (ideal_zmod_eventually_lem _ c)) (by
        rw [← matrix_linear_eq_of_matrix_lem_776, artinGaloisDef_752 N.1.1, show coreArithmeticDef_224 1 x = x from (congrArg (· *ᵥ x) PureShimura.L.matrix_eq_lem_870).trans (one_mulVec x)]; exact m.2)⟩⟩)
  have supp_coeff_eq_lem_16 := polynomial_rings_eq_lem_4330 D (D.core_arithmetic_eq_of_matrix_lem_476 (M * q)) _ _ _ (s.convex_measure_le_lem_54 9) (s.convex_measure_le_lem_54 14) (s.convex_measure_le_lem_54 23) {x | ArtinGaloisNs1088 t (F (s.convex_measure_le_lem_54 17)) x ∧ v₁ x * (v' x * (j x ^ u' * v' (coreArithmeticDef_224 α x))) ≠ 0}
    (fun _ h => h.1.convex_measure_mem_lem_12) (s.abs_lt_lem_418 _) (absDef s _ _) s.up (absDef s _ _) (fun i => core_arithmetic_iff_lem_556.2 (core_arithmetic_eq_lem_10620.1 i))
    (fun k n f c d => (Q.dim (s.convex_measure_le_lem_54 8) (le_trans hB (b 8)) _ k n f (lv L₁.1 L₁.2.1 (absDef s _ _)) c d).trans_eq (by rw [mvpoly_poly_ideal_mem_lem_34])) ind
    (fun x h => have c := right_ne_zero_of_mul h.2
      polynomial_rings_eq_lem_360 (polynomial_rings_eq_lem_2316 (s.abs_lt_lem_418 22) (nz x h.1.convex_measure_mem_lem_12) (p₁ x (mv h.1).1 (left_ne_zero_of_mul h.2)) (p' x (mv h.1).1 (left_ne_zero_of_mul c))
        (polynomial_rings_eq_lem_6634 (p' _ (mv h.1).2 (right_ne_zero_of_mul (right_ne_zero_of_mul c))) (core_arithmetic_eq_zero_lem_70 x h.1.convex_measure_mem_lem_12))) (polynomialRingsDef_692 1 22 1 (by omega)))
    fun i hi f c h => have : CoreArithmeticNs1070 s i 14 := ⟨hi⟩
      schemesCurvesDef_666 (s.convex_measure_le_lem_54 17) (b 17) L₁.1 L₁.2.1 (absDef s _ _) (absDef s _ _) (core_arithmetic_iff_lem_556.1 c) V h
  have ay : PolynomialRingsNs402 (s.convex_measure_le_lem_54 26) (z' y) := polynomial_rings_eq_lem_360 (polynomial_rings_prop_lem_1014 (s.abs_lt_lem_418 24) (absDef s _ _) (absDef s _ _) iso (P.matrix_linear_eq_lem_5486 supp_coeff_eq_lem_16 (polynomialRingsDef_692 1 23 1 (by omega))) (prod_ne_zero_lem_6 E₁ hy) (prod_ne_zero_lem_6 E' hy)
    fun c₁ c witt_subspace_eq_lem_336 q => ⟨polynomial_rings_eq_lem_2314 hy (polynomial_rings_eq_lem_1606 witt_subspace_eq_lem_336 q (IsConvexMeasureExistsPred2 (mvpolyPolyIdealDef_138 (core_arithmetic_eq_zero_lem_70 y hy)) (N.2.2.1.symm ▸ q))), fx c₁ c witt_subspace_eq_lem_336 q⟩) (polynomialRingsDef_692 2 24 16 (by omega))
  clear supp_coeff_eq_lem_16 fx core_arithmetic_eq_lem_10620 V nz ind
  choose L₀ hL using fun i => h_exists_hyp_290.2 _ (E.polynomial_rings_iff_lem_218 i)
  replace hL : ∀ x ∈ D.X, z x = of L₀ *ᵥ z' x := fun x hx => funext fun i => hL i x hx
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := matrix_ne_zero_lem_58 (S := {x | ArtinGaloisNs1088 t (F (s₀.convex_measure_le_lem_54 3)) x ∧ v x * v' x ≠ 0}) (s.abs_lt_lem_418 22) (absDef s _ _) (absDef s _ _)
    (fun x h => ⟨p x h.1 (left_ne_zero_of_mul h.2), p' x (h.1.mono (by rw [h_step_hyp_18568]; exact (matrixLinearDef_1370 _).trans s.up)) (right_ne_zero_of_mul h.2)⟩)
    (fun h => prod_ne_zero_lem_6 E hy (by rw [hL y hy, h, zero_mulVec])) fun x h => hL x h.1.convex_measure_mem_lem_12
  have scheme_eq_lem_284 : ∀ i, D.ArtinGaloisNs1316 M w fun x => (T *ᵥ z' x) i := fun i => sum_mem_lem_544 Finset.univ fun l _ => sum_mem_lem_1720 (T i l) (E'.polynomial_rings_iff_lem_218 l)
  obtain ⟨τ, hτ⟩ := matrix_eq_lem_1402 D _ _ w r (fun x => T *ᵥ z' x) z (polynomial_rings_prop_lem_952 L.1 L.2.1) (fun i => ⟨core_arithmetic_iff_lem_556.2 (scheme_eq_lem_284 i), core_arithmetic_iff_lem_556.2 (E.polynomial_rings_iff_lem_218 i)⟩)
    ⟨E.pos.2.2.2.1, fun i f h => MatrixLinearNs1676.CoreArithmeticNs2332.abs_le_of_matrix_lem_4 (E.int 3 i f three_pos h)⟩ fun x hx i l => sub_eq_zero.1
      (schemesCurvesDef_666 (s₀.convex_measure_le_lem_54 3) (b₀ 3) L.1 L.2.1 (absDef s₀ _ _) (absDef s₀ _ _) (core_arithmetic_le_lem_4718 (witt_subspace_eq_lem_688 (scheme_eq_lem_284 i) (E.polynomial_rings_iff_lem_218 l)) (witt_subspace_eq_lem_688 (scheme_eq_lem_284 l) (E.polynomial_rings_iff_lem_218 i))) (n.mul matrix_linear_le_of_matrix_lem_2 n')
        (fun x h => sub_eq_zero.2 (matrix_linear_le_lem_2088 x h i l)) x hx)
  have pa : ConvexMeasureNs1122 (z y) (T *ᵥ z' y) := ⟨τ, fun h => t1 (Matrix.ext fun i => Fintype.linearIndependent_iff.1 h_eq_hyp_3382 (T i) (funext fun x => by
    have := congrFun (hτ x x.2) i
    rw [h, zero_smul] at this
    exact (Finset.sum_apply _ _ _).trans this)), hτ y hy⟩
  exact polynomial_rings_eq_lem_360 (polynomial_rings_eq_lem_6634 (polynomial_rings_eq_of_matrix_lem_14 (s.abs_lt_lem_418 26) (absDef s _ _) (fun i => polynomial_rings_le_lem_1476 (t2 i) ((polynomialRingsDef_692 1 22 4 (by omega)).trans s.up)) ay (suppCoeffSumDef_2 pa (prod_ne_zero_lem_6 E hy))) (mvpolyPolyIdealDef_138 pa))
    (((polynomialRingsDef_692 1 26 1 (by omega)).trans s.up).trans_eq (e 99))

end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
