import Proofs.MatrixLinear.QMatrixLinearEqPart2
import Proofs.ArtinGalois.MatrixLinearNs2068NcardSuppEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K PureShimura.L Filter Topology
open PolynomialRingsNs1684 (PolynomialRingsNs232 val_iff_lem_8 ConvexMeasureSitesNs matrixMatrixDef_106)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ}

open MvPolynomial hiding funext in
theorem polynomial_rings_eq_lem_7060 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) (IsMatrixSumEqPred2 : ArtinGaloisNs2080.IsMvpolyPolyAbsExistsPred12) (c2 : F.ArtinGaloisNs674) : IsMvpolyPolyDerivExistsPred := by
  intro D C k M κ f i _ w m h3 a y q n
  classical
  have b := (C.base M m h3).1
  obtain ⟨k', linear_recurrence_eq_lem_476, w'⟩ := b.full
  obtain ⟨T, t⟩ := (polynomial_rings_exists_lem_730 D 1 M m).1
  have : ∀ z ∈ D.X, ¬ MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ M z) (C.θ M y) → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous 1 ∧ eval (C.θ M z) P = 0 ∧
      eval (C.θ M y) P ≠ 0 := fun z c d => by
    obtain ⟨l, e⟩ := Function.ne_iff.1 (b.model.ne z c)
    obtain ⟨j, e'⟩ := Function.ne_iff.1 (show C.θ M y ≠ (C.θ M y l / C.θ M z l) • C.θ M z from fun u =>
      d ⟨_, left_ne_zero_of_smul (u ▸ b.model.ne y q), u⟩)
    exact ⟨.C (C.θ M z l) * X j - .C (C.θ M z j) * X l, ((isHomogeneous_X _ j).C_mul _).sub ((isHomogeneous_X _ l).C_mul _),
      by simp [mul_comm], fun u => e' (by
        simp only [map_sub, map_mul, eval_C, eval_X] at u
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e]
        linear_combination u)⟩
  choose! P p1 p2 core_arithmetic_ne_zero_lem_70 using this
  obtain ⟨j, g, g1, g2, coreArithmeticDef_2204⟩ : ∃ j g, D.ArtinGaloisNs1316 M (k * j) g ∧ g y ≠ 0 ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ ∉ D.core_arithmetic_eq_of_matrix_lem_476 M → g (arithmeticAction γ y) = 0 := by
    have u := mvpoly_poly_weighted_homog_eq_lem_16 ((w' _ _).2 ⟨_, IsHomogeneous.prod (T.filter fun β => mvpoly_poly_eq_lem_4 β y ∈ D.X ∧
      ¬ MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ M (mvpoly_poly_eq_lem_4 β y)) (C.θ M y)) (fun β => P (mvpoly_poly_eq_lem_4 β y)) (fun _ => 1) fun β c => (Finset.mem_filter.1 c).2.elim
        (p1 _), fun _ _ => rfl⟩) k
    refine ⟨_, _, mul_comm _ k ▸ u, pow_ne_zero _ ((map_prod _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun β c =>
      (Finset.mem_filter.1 c).2.elim (core_arithmetic_ne_zero_lem_70 _))), fun γ c d => ?_⟩
    obtain ⟨β, e, δ, e', r⟩ := t _ (matrix_linear_mem_lem_924 c)
    have v : arithmeticAction γ y = arithmeticAction δ (mvpoly_poly_eq_lem_4 β y) := by rw [← core_arithmetic_eq_lem_4192, r, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192]
    have v' : mvpoly_poly_eq_lem_4 β y = arithmeticAction (δ⁻¹ * γ) y := by rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, v, ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248]
    have x := CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (core_arithmetic_iff_lem_334.1 (mul_mem (inv_mem (core_arithmetic_le_lem_6248 h3 e')) c)).1 q
    have z : mvpoly_poly_eq_lem_4 β y ∈ D.X ∧ ¬ MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ M (mvpoly_poly_eq_lem_4 β y)) (C.θ M y) := v' ▸ ⟨x, fun o => by
      obtain ⟨ε, o, o'⟩ := (b.sep _ x y q).1 o
      exact d ((mul_mem_cancel_left (inv_mem e')).1 ((mul_mem_cancel_left o).1 (PureShimura.MatrixLinearNs826.MatrixLinearNs2068.ncard_supp_eq_zero_of_lin_indep_lem c2 (mul_mem (core_arithmetic_le_lem_6248 h3 o)
        (mul_mem (inv_mem (core_arithmetic_le_lem_6248 h3 e')) c)) q ((CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950 _ _ _).trans o'.symm) ▸ one_mem _)))⟩
    rw [v]
    exact ((u.2 δ e' _ z.1).trans (mul_eq_zero_of_right _ ((congrArg (· ^ k) ((map_prod _ _ _).trans
      (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨e, z⟩) (z.elim (p2 _))))).trans (zero_pow w.1.ne'))))
  have mvpolyPolyDef_720 := witt_subspace_eq_lem_1516 (polynomial_rings_le_lem_340 w i) h3
  have a1 := mul_add k κ j ▸ witt_subspace_eq_lem_688 a (mvpoly_poly_weighted_homog_eq_lem_16 mvpolyPolyDef_720 j)
  have a2 := mul_add k κ j ▸ witt_subspace_eq_lem_688 (mvpoly_poly_weighted_homog_eq_lem_16 mvpolyPolyDef_720 κ) g1
  obtain ⟨S, s1, -⟩ := polynomial_rings_iff_lem_234 cn sl m a1
  have n0 := mul_ne_zero (pow_ne_zero κ n) g2
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (S.image fun F => (F ⟨y, q⟩ - f y * C.θ 3 y i ^ j) /
    (C.θ 3 y i ^ κ * g y)))
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ G, D.ArtinGaloisNs1316 M (k * (κ + j)) G → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ ∉ D.core_arithmetic_eq_of_matrix_lem_476 M → cont_measurable_norm_eq_lem (k * (κ + j)) (submoduleDef_162 γ) G y ≠ G y) →
      ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ), (∀ x ∈ D.X, C.θ 3 x i ≠ 0 →
        P.eval₂ (eval (MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i x)) (G x / C.θ 3 x i ^ (κ + j)) = 0) ∧
      P.derivative.eval₂ (eval (MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i y)) (G y / C.θ 3 y i ^ (κ + j)) ≠ 0 := fun G a h => by
    obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := polynomial_rings_iff_lem_234 cn sl m a
    obtain ⟨P, -, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := IsMatrixSumEqPred2 D 3 k _ _ _ S w witt_subspace_eq_lem_2272
    have e : ∀ x : D.X, C.θ 3 x i ≠ 0 → P.map (eval (MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i x)) =
        ∏ F ∈ S, (.X - .C (F x / C.θ 3 x i ^ (κ + j))) := fun x u => Polynomial.funext fun Y => by
      refine mul_left_cancel₀ (pow_ne_zero S.card (pow_ne_zero (κ + j) u)) (Eq.trans ?_ ((core_arithmetic_ne_zero_lem_70 x (C.θ 3 x i ^ (κ + j) * Y)).trans ?_))
      · rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, ← p1]
        refine Finset.sum_congr rfl fun l o => ?_
        rw [show eval (C.θ 3 x) (P.coeff l) = _ from (congrArg (eval · _) (funext fun c =>
          (mul_div_cancel₀ _ u).symm)).trans (polynomial_rings_eq_of_mvpoly_poly_lem_1266 (p2 l) (C.θ 3 x i) (MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i x)),
          ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 o), pow_mul]
        ring
      · rw [Polynomial.eval_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun F _ => by simp [mul_sub, mul_div_cancel₀ _ (pow_ne_zero (κ + j) u)]
    refine ⟨P, fun x o u => by
      rw [← Polynomial.eval_map, e ⟨x, o⟩ u, Polynomial.eval_prod]; exact Finset.prod_eq_zero s2 (by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _), ?_⟩
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e ⟨y, q⟩ n, ← Finset.mul_prod_erase S _ s2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
    refine ((congrArg _ (mul_eq_zero_of_left (sub_self _) _)).trans (add_zero _)).trans_ne
      (Finset.prod_ne_zero_iff.2 fun F o u => ?_)
    obtain ⟨γ, c, rfl⟩ := (s1 F).1 (Finset.mem_of_mem_erase o)
    refine h γ c (fun d => Finset.ne_of_mem_erase o (funext fun x => ?_))
      ((div_left_inj' (pow_ne_zero _ n)).1 (sub_eq_zero.1 u).symm)
    show cont_measurable_norm_eq_lem _ _ G x = G x
    rw [cont_measurable_norm_eq_lem, core_arithmetic_eq_lem_4192, a.2 γ d _ x.2, matrix_eq_lem_2290, mul_div_cancel_left₀ _ (pow_ne_zero _ (matrix_eq_lem_2290 γ ▸ (polynomial_rings_ne_zero_lem_182 cn (matrix_linear_mem_lem_924 d) x.2).1))]
  have a3 : ∀ d : ℂ, D.ArtinGaloisNs1316 M (k * (κ + j)) fun x => d * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x) := fun d =>
    ⟨(CoreArithmeticNs3660 D).add_mem ((CoreArithmeticNs3660 D).smul_mem a1.1 d) ((CoreArithmeticNs3660 D).smul_mem a2.1 c), fun γ o x u => by
      linear_combination d * a1.2 γ o x u + c * a2.2 γ o x u⟩
  refine ⟨j, fun b x => cond b 1 0 * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x), fun x _ => by simp, fun b =>
    ⟨a3 _, matrix_linear_eventually_of_submodule_lem_4 _ (a3 _) fun γ o u z => hc ?_⟩⟩
  simp only [cont_measurable_norm_eq_lem, core_arithmetic_eq_lem_4192, coreArithmeticDef_2204 γ o u, mul_zero, add_zero] at z
  cases b
  · exact Finset.mem_insert.2 (.inl ((mul_eq_zero.1 (by simpa only [cond, zero_mul, zero_div, zero_add] using z.symm)).resolve_right n0))
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, (s1 _).2 ⟨γ, o, rfl⟩, (div_eq_iff n0).2 ?_⟩)
    simp only [cond, one_mul, ← core_arithmetic_eq_lem_4192] at z
    exact sub_eq_of_eq_add' z

variable [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P : ArtinGaloisNs1088 e}
theorem matrix_lt_lem_108 (h : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (M : ℕ) : CoreArithmeticNs3162 M P.a P P.y P.E := ⟨h, 1, core_arithmetic_mem_lem_1244, 1, Nat.coprime_one_left p, 1, complex_analytic_ne_zero_lem_18,
  (matrix_linear_ne_zero_lem_240 _).symm, by rw [convex_measure_eq_lem_3208], by rw [K.matrix_mem_lem_142, Matrix.mul_one]⟩
theorem polynomial_rings_eq_lem_464 {b γ} (h2 : 2 < p) (B : ComplexAnalyticNs18 P b γ) : SchemesCurvesNs922 P 1 := by
  obtain ⟨h, m, -, f, -, c, x, a, -⟩ := B.2.1
  obtain ⟨m', i, -⟩ := polynomial_rings_mem_lem_516 e.hH.1 m
  have u : ∀ {g g' : CoreArithmeticNs1920 e.s.N e.w.V}, g.map e.w.V.subtype = g'.map e.w.V.subtype → g = g' :=
    fun h => map_injective e.w.V.subtype_injective h
  refine ⟨isUnit_one, c, _, of fun i j => ⟨_, MatrixLinearNs1452.matrix_linear_mem_lem_2114 (e.IsCoreArithmeticEqPred2 h2) m i j⟩, ⟨IsUnit.of_mul_eq_one (of fun i j =>
    ⟨_, MatrixLinearNs1452.matrix_linear_mem_lem_2114 (e.IsCoreArithmeticEqPred2 h2) m' i j⟩) (u (Matrix.map_mul.trans (((map_mul e.K.subtype.mapMatrix h h⁻¹).symm.trans (by
      rw [i, map_one])).trans (map_one e.w.V.subtype.mapMatrix).symm))), fun z => u ?_⟩, fun i j c => Subtype.ext
        ((congrArg e.K.subtype (f i j c)).trans (map_zero _)), (one_mul (h.map e.K.subtype)).symm ▸ a⟩
  rw [Matrix.map_mul, Matrix.map_mul, ← CoreArithmeticNs2402.matrix_sum_eq_lem_132, ← CoreArithmeticNs2402.matrix_sum_eq_lem_132, ← CoreArithmeticNs2402.linear_recurrence_eq_lem_50]
  exact (CoreArithmeticNs2402.polynomial_rings_prop_lem_392 (Λ := ⊤) ⟨(core_arithmetic_exists_lem_1322 e.hH.1 _).matrix_linear_prop_lem_1686 m, fun _ _ _ => trivial⟩ e.K.subtype).1.2 _
theorem abs_sum_eq_lem_10 {j M E κ m : ℕ} {k k' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {α β f y} (l : ConvexMeasureSitesNs p M) (a : α ∈ CoreArithmeticNs1650 D j M k) (b : β ∈ CoreArithmeticNs1650 D j M k')
    (u : k * k' = 1) (h : p ^ (j + j) ≤ E) (q : y ∈ D.X) (s : matrix_linear_le_lem_4 C e.v κ f (mvpoly_poly_eq_lem_4 α (mvpoly_poly_eq_lem_4 β y)) ≤ p ^ ((E * κ : ℝ) - m / E)) :
    ∃ (α : CoreArithmeticNs1920 D.n ℚ) (j : ℕ), D.Hom D α ∧ p ^ j ≤ E ∧ PolynomialRingsNs1684.CoreArithmeticNs3878 (p ^ j) α ∧ PolynomialRingsNs1684.Eqv p M α 1 ∧
      e.v.ν (f (PolynomialRingsNs1684.submoduleMatrixMatrixDef_2 α *ᵥ y)) ≤ val_iff_lem_8 C e.v (PolynomialRingsNs1684.submoduleMatrixMatrixDef_2 α *ᵥ y) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E) :=
  have c := complex_analytic_prop_lem_10 a.1 b.1
  ⟨α * β, j + j, c.2.1, h, pow_add p j j ▸ artin_galois_eq_lem_7850 c, polynomial_rings_prop_of_abs_lem_30 l.1 (norm_le_lem_270.2 fun r => by
    rw [matrix_eq_lem_1392, convex_measure_eq_lem_3208, ← u]
    exact (norm_le_lem_270.1 a.2 r).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 b.2 r) (norm_nonneg _) (core_arithmetic_exists_lem_394 combinatorics_graph_prop_lem_2 a.1) ((norm_le_lem_270.1 b.2 r).symm.core_arithmetic_eq_lem_12460 (norm_le_lem_1184 r M)
      (core_arithmetic_exists_lem_394 combinatorics_graph_prop_lem_2 b.1))), (div_le_iff₀' (pow_pos (fin_place_log_lt_lem e.v (c.2.1.2 y q)).1 κ)).1 (core_arithmetic_eq_lem_9512 α β y ▸ s :)⟩

theorem nat_deg_exists_lem (alg : ArtinGaloisStruct436) (matrixDef_896 : MvpolyPolyCoeffStruct26) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) : IsPolynomialRingsEqPred596 := fun red supp_coeff_eq_lem_16 _ _ matrix_linear_le_of_matrix_lem_2 matrixMatrixDef_222 matrixLinearDef_580 pr pos nb IsPolynomialRingsIffPred48 ho matrix_linear_eq_zero_lem_412 D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨n₁, h, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨n₂, -, supp_coeff_eq_lem_16⟩ := supp_coeff_eq_lem_16 D C g IsCoreArithmeticExistsPred526
  obtain ⟨n₃, -, pos⟩ := pos D C g IsCoreArithmeticExistsPred526
  obtain ⟨n₄, -, nb⟩ := nb D C g IsCoreArithmeticExistsPred526
  obtain ⟨h_le_hyp_5288, -, IsPolynomialRingsIffPred48⟩ := IsPolynomialRingsIffPred48 D C g IsCoreArithmeticExistsPred526
  obtain ⟨n, -, ho⟩ := ho D C g IsCoreArithmeticExistsPred526
  refine ⟨4 * D.n ^ 2 + (2 + 2 * n) + (4 + n₁ + n₂ + n₃ + n₄ + h_le_hyp_5288), by omega,
    fun p _ e o c c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a c0 c1 core_arithmetic_prop_lem_288 G A B w mvpolyPolyIdealDef_138 hb => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  have h3 : 3 < p := by omega
  obtain ⟨h, m, -, -, mk⟩ := B.2.1
  obtain ⟨h_step_hyp_61374, d⟩ := supp_coeff_eq_lem_16 p e o (by omega) Λ P h b 1 mk ⟨_, (polynomial_rings_mem_lem_516 e.hH.1 m).1, (polynomial_rings_mem_lem_516 e.hH.1 m).2.1.symm⟩ (one_mem _) (by
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one])
  have artin_galois_eq_lem_252 := (nb P h_step_hyp_61374).1
  rw [d, show e.C 1 = 1 from map_one e.K.subtype.mapMatrix] at artin_galois_eq_lem_252
  obtain ⟨v₁, u₁⟩ := artin_galois_eq_lem_252 (polynomial_rings_eq_lem_464 (by omega) B)
  obtain ⟨V, V', v₂, v₃, g₃, tensorLiouvilleDef_56, u₃, mv, IsMvpolyPolyCardExistsPred10⟩ := core_arithmetic_prop_lem_288.ArtinGaloisNs2444 N P h b h₁ Q Λ h_step_hyp_61374 Δ mk mvpolyPolyIdealDef_138.y.1 (d.symm ▸ (artin_galois_mem_lem_520 w).2) mvpolyPolyIdealDef_138.y.2
  obtain ⟨k, h_eq_hyp_874, g₄, u₄⟩ := mvpolyPolyIdealDef_138.on
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 combinatorics_graph_prop_lem_2.one_lt
  have p0 := one_pos.trans p1'
  have matrix_linear_eq_lem_1198 := pow_pos combinatorics_graph_prop_lem_2.pos (N + 1) (M₀ := ℕ) (a := p)
  obtain ⟨r, abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ : ∃ r, 0 < r ∧ c₀ * p ^ (N + 1) ≤ r ∧ c₁ ≤ r ∧ r * (a + 1) = c₀ * c₁ * (a + 1) * p ^ (N + 1) :=
    ⟨c₀ * p ^ (N + 1) * c₁, by positivity, Nat.le_mul_of_pos_right _ c1, Nat.le_mul_of_pos_left _ (by positivity), by ring⟩
  have le : ∀ s : ℝ, 0 < s → s ≤ r → (p : ℝ) ^ (-1 / s) ≤ p ^ (-1 / r : ℝ) := fun s a b => Real.rpow_le_rpow_of_exponent_le
    p1'.le (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le a b)
  have on : ∀ {P : ArtinGaloisNs1088 e} {Δ : ArtinGaloisNs88 Λ P} {ρ U v g}, Δ.ArtinGaloisNs2186 ρ U v g → ρ ≤ p ^ (-1 / r : ℝ) → Δ.ArtinGaloisNs2186 (p ^ (-1 / r : ℝ)) U v g :=
    fun u l => ⟨u.1, u.2.1, fun i => (u.2.2.1 i).trans l, Real.rpow_lt_one_of_one_lt_of_neg p1' (div_neg_of_neg_of_pos
      neg_one_lt_zero (Nat.cast_pos.2 abelianHeightsDef_526)), u.2.2.2.2⟩
  replace u₁ := on u₁ (by positivity)
  replace tensorLiouvilleDef_56 := on tensorLiouvilleDef_56 (le _ (by positivity) (by exact_mod_cast r1))
  replace u₃ := on u₃ (le _ (by positivity) (by exact_mod_cast r1))
  replace u₄ := on u₄ (le _ (by positivity) (by exact_mod_cast r2))
  have ρ := le 1 one_pos (Nat.one_le_cast.2 abelianHeightsDef_526)
  rw [div_one, Real.rpow_neg_one] at ρ
  have a₁ := matrix_lt_lem_108 (P := P) (B.1.symm ▸ core_arithmetic_mem_lem_1244)
  rw [B.1] at a₁
  have a₄ := matrix_lt_lem_108 k
  have wittSubspaceDef_592 := abelian_heights_eq_lem_404 G.1
  obtain ⟨x, x1, ω, β₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := matrix_linear_eq_zero_lem_412 D p U t P.y (2 * N) Z.y _ k h3 G fun M l => by
    have cl := fun U y o => (matrixDef_896 D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 _).1
      (alg D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 U y o).1.1
    have artin_galois_le_lem_2234 : ∀ S : Set (IsPolynomialRingsEqPred490 D.n ℝ), S ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) S := fun S z a => ⟨1, one_mem _, z, a, (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 z).symm⟩
    obtain ⟨x, F, a₂⟩ := (p1 M _ P _ _ l (a₁ M)).2.1 V tensorLiouvilleDef_56.1 tensorLiouvilleDef_56.2.2.2.2.2.2.1
    obtain ⟨x', F', a₃⟩ := (p1 M _ Z _ _ l (a₄ M)).2.1 V' (((red _ _).2 ((red _ _).2 u₄.1).1).2.1 _ (.inl u₃.1))
      u₃.2.2.2.2.2.2.1
    obtain ⟨α, h_le_hyp_4946, rfl, h_step_hyp_37622⟩ := (p1 M _ V x F l a₂).2.2 _ V' _ x' F' mv a₃
    have s₂ := (p2 _ _ ((nb P h_step_hyp_61374).2 _ V v₂ 1 tensorLiouvilleDef_56).1).1 M _ _ _ a₂
    have q := (IsPolynomialRingsIffPred48 p e o (by omega) M _ Λ P h_step_hyp_61374 _ P v₁ 1 _ _ V v₂ 1 x F l ρ u₁ (a₁ M) tensorLiouvilleDef_56 a₂).1 _ (cl U _ wittSubspaceDef_592)
    simp only [inv_one, Matrix.one_mul, mul_one] at q s₂ h_le_hyp_4946
    obtain ⟨δ, h_step_hyp_59176, abelianHeightsDef_210⟩ := matrix_linear_le_of_matrix_lem_2 D _ F x s₂ Λ M U _ wittSubspaceDef_592 (q fun Z w l d => d.2.mono fun z a =>
      artin_galois_le_lem_2234 _ ((matrixLinearDef_580 D _ U t _ Λ _ (complex_analytic_eq_lem_80 B G A)).1 ⟨_, complex_analytic_eq_lem_994 l z, a⟩))
    have s₃ := complex_analytic_eq_lem_962 s₂ h_le_hyp_4946.1 h_step_hyp_37622
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := complex_analytic_eq_lem_634 D D _ U _ (core_arithmetic_eq_lem_7758 (complex_analytic_prop_lem_10 h_le_hyp_4946.1 (matrix_linear_mem_lem_924 h_step_hyp_59176))) wittSubspaceDef_592
    obtain ⟨ε, h_eq_hyp_8616, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ((IsPolynomialRingsIffPred48 p e o (by omega) M _ Λ Q Δ _ V' v₃ g₃ _ F' Z h_eq_hyp_874 g₄ _ _ l ρ u₃ a₃ u₄ (a₄ M)).1 _ (cl _ _ core_arithmetic_le_lem_4728)
      (fun W w l' t => (matrixMatrixDef_222 D _ F' _ s₃ Λ _ (polynomial_rings_mem_lem_516 e.hH.1 u₃.2.2.2.2.1).1 (matrix_linear_eq_lem_4890 s₃ ((p2 _ _ ((nb Q Δ).2 _ V' v₃ g₃ u₃).1).1
        M _ _ _ a₃)).2 W w l' t).mono fun z ⟨W, c, d⟩ => artin_galois_le_lem_2234 _ (core_arithmetic_le_lem_2850.le ((abelianHeightsDef_210 ⟨W, c, matrix_eq_lem_2598 d (core_arithmetic_eq_lem_25606 h_le_hyp_4946.1) (by
          rw [← h_step_hyp_37622, Matrix.mul_assoc, ← K.matrix_eq_lem_2252, core_arithmetic_eq_lem_13728 h_le_hyp_4946.1, K.matrix_mem_lem_142, Matrix.mul_one])⟩).imp fun z a => ⟨a.1,
            (core_arithmetic_eq_lem_9512 _ _ z).trans (by rw [core_arithmetic_eq_lem_4192, a.2, ← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_13728 h_le_hyp_4946.1, matrix_linear_ne_zero_lem_240])⟩))) 0 (fun _ => Z.y)
      (fun _ a => (a rfl).elim) ⟨by simp [sum_eq_zero_lem_176], .of_forall fun z => by
        rw [smul_zero]; exact (p2 _ _ ((nb Q Δ).2 _ Z h_eq_hyp_874 g₄ u₄).1).1 M _ _ _ (a₄ M)⟩).self_of_nhds
    obtain ⟨z, matrix_linear_mem_lem_616, rfl⟩ := core_arithmetic_le_lem_2850.ge matrix_linear_mem_lem_1776
    exact ⟨z, matrix_linear_mem_lem_616, _, has_sum_eq_lem_32 combinatorics_graph_prop_lem_2 h_le_hyp_4946 h_eq_hyp_8616 h_step_hyp_59176, by rw [matrix_linear_ne_zero_lem_38, mul_assoc, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192]; rfl⟩
  have linear_recurrence_eq_lem_486 := core_arithmetic_mem_lem_1310 h3 k.1
  refine ⟨x, x1, ω, _, Z.E * coeff_deg_sum_mem_lem β₀, matrix_mem_lem_130 (coprime_exists_lem_14 h3 k) (coprime_lt_lem_4 mvpoly_poly_eq_lem_1986.1 (polynomial_rings_prop_of_abs_lem_30 three_pos (norm_le_lem_270.2 fun q => by
    rw [convex_measure_eq_lem_3208]; exact (norm_le_lem_270.1 mvpoly_poly_eq_lem_1986.2 q).trans (norm_le_lem_270.1 k.2.1 q)))), polynomial_rings_eq_lem_3516, ⟨β₀, mvpoly_poly_eq_lem_1986.1, polynomial_rings_eq_lem_4406, by
      rw [inv_eq_right_inv (B := matrix_linear_prop_lem_860 p β₀⁻¹ * Z.a) (by rw [mul_assoc, ← mul_assoc (matrix_linear_prop_lem_860 p β₀), core_arithmetic_eq_lem_19198 mvpoly_poly_eq_lem_1986.1, one_mul, linear_recurrence_eq_lem_486]),
        ← mul_assoc, core_arithmetic_eq_lem_19198 mvpoly_poly_eq_lem_1986.1, one_mul], rfl⟩, fun M l => ⟨(polynomial_rings_exists_lem_690 M l).1, fun E hE => ?_⟩⟩
  obtain ⟨⟨abelianHeightsDef_260, -⟩, β, h_le_hyp_11092, h_le_hyp_1686⟩ := polynomial_rings_exists_lem_690 M l
  have core_arithmetic_le_lem_5742 := CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (core_arithmetic_iff_lem_334.1 abelianHeightsDef_260).1 x1.1
  generalize arithmeticAction (ω M) x = z at h_le_hyp_1686 core_arithmetic_le_lem_5742
  rw [← matrix_linear_le_lem_238] at hE
  have t1 := Nat.le_mul_of_pos_right r a.succ_pos
  have t2 := (Nat.le_mul_of_pos_left _ c0).trans r1
  have matrix_linear_le_lem_2088 : ∀ i j, i ≤ (N + 1) * j → p ^ i ≤ (r * (a + 1)) ^ j := fun i j h =>
    (Nat.pow_le_pow_right combinatorics_graph_prop_lem_2.pos h).trans ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (t2.trans t1) j))
  have matrix_linear_lt_lem_352 := fun i h => (Nat.pow_le_pow_right (i := i) (abelianHeightsDef_526.trans_le t1) h).trans hE
  have e1 := (matrix_linear_le_lem_2088 (2 * N + 2 * N) 4 (by omega)).trans (matrix_linear_lt_lem_352 4 (by omega))
  have e2 : (2 * (a + 1) : ℝ) ≤ E := by
    exact_mod_cast (Nat.mul_le_mul_right _ ((combinatorics_graph_prop_lem_2.two_le.trans (Nat.le_self_pow N.succ_ne_zero p)).trans t2)).trans
      ((pow_one _).symm.trans_le (matrix_linear_lt_lem_352 1 (by omega)))
  have matrix_linear_eq_lem_9940 : ∀ i m : ℕ, i ≤ p ^ (2 * (2 * N) * D.n ^ 2) → (m / E * i : ℝ) ≤ m / (r ^ 2 * p ^ (n * (2 * N + 1))) := fun i m h => by
    rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_of_le_one_right m.cast_nonneg (div_le_one_of_le₀ ?_ E.cast_nonneg)
    exact_mod_cast (Nat.mul_le_mul (h.trans (matrix_linear_le_lem_2088 _ (4 * D.n ^ 2) (by nlinarith))) (Nat.mul_le_mul (Nat.pow_le_pow_left t1 2)
      (matrix_linear_le_lem_2088 _ (2 * n) (by nlinarith)))).trans (by rw [← pow_add, ← pow_add]; exact matrix_linear_lt_lem_352 _ (by omega))
  have a0 := a.cast_nonneg (α := ℝ)
  refine ⟨fun κ m f F or => ?_, fun κ m f F or => ?_⟩
  · obtain ⟨α, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := mv
    obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ P Q h_step_hyp_61374 Δ r _ a P V V' Z v₁ v₂ v₃ h_eq_hyp_874 1 1 g₃ g₄ _ _ _ _ l abelianHeightsDef_526 hb u₁ tensorLiouvilleDef_56 u₃ u₄
      ⟨α⁻¹, core_arithmetic_eq_lem_25606 a1, by rw [a2, ← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 a1, matrix_linear_ne_zero_lem_240], by rw [a3, ← mul_assoc, core_arithmetic_eq_lem_19636 a1, one_mul], by
        rw [← polynomial_rings_le_lem_1128, Matrix.mul_assoc, ← K.matrix_eq_lem_2252, core_arithmetic_eq_lem_13728 a1, K.matrix_mem_lem_142, Matrix.mul_one]⟩
      (fun i j => by rw [inv_one, one_mul]; exact (IsMvpolyPolyCardExistsPred10 i j).1) (a₁ M) (a₄ M) κ f m F or
    refine abs_sum_eq_lem_10 l c1 h_le_hyp_11092 (by rw [one_mul, linear_recurrence_eq_lem_486]) e1 core_arithmetic_le_lem_5742 ((h_le_hyp_1686 ▸ c2 :).trans (Real.rpow_le_rpow_of_exponent_le p1'.le ?_))
    have := matrix_linear_eq_lem_9940 1 m (pow_pos combinatorics_graph_prop_lem_2.pos _)
    rw [Nat.cast_one, mul_one] at this
    nlinarith [κ.cast_nonneg (α := ℝ)]
  have h_card_le_hyp_254 : β⁻¹ ∈ CoreArithmeticNs1650 D (2 * N) M Z.a⁻¹ := ⟨core_arithmetic_eq_lem_25606 h_le_hyp_11092.1, norm_le_lem_270.2 fun q => core_arithmetic_prop_lem_1190 (norm_le_lem_270.1 h_le_hyp_11092.2 q) (norm_nonneg _)
    (core_arithmetic_eq_lem_19636 h_le_hyp_11092.1) (core_arithmetic_mem_lem_406 h3 k.1) (core_arithmetic_exists_lem_394 combinatorics_graph_prop_lem_2 (core_arithmetic_eq_lem_25606 h_le_hyp_11092.1)) (K.core_arithmetic_mem_lem_518 (coprime_exists_lem_14 h3 k))⟩
  obtain ⟨i, Ψ, i0, core_arithmetic_le_lem_4728, polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14⟩ := pr D C p e.v _ a M κ f _ l hb F ⟨_, h_card_le_hyp_254⟩
  obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ Q P Δ h_step_hyp_61374 r _ a Z V' V P h_eq_hyp_874 v₃ v₂ v₁ g₄ g₃ 1 1 _ _ _ _ l abelianHeightsDef_526 hb u₄ u₃ tensorLiouvilleDef_56 u₁ mv
    (fun i j => by rw [mul_one]; exact (IsMvpolyPolyCardExistsPred10 i j).2) (a₄ M) (a₁ M) _ Ψ m polynomial_rings_eq_lem_7434 (((norm_abs_exists_lem_14 _ (h_le_hyp_1686 ▸ h_le_hyp_11092.1.2.1.2 z core_arithmetic_le_lem_5742)).1 _ h_card_le_hyp_254).2 m (by
      rwa [h_le_hyp_1686, ← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 h_le_hyp_11092.1, matrix_linear_ne_zero_lem_240]))
  obtain ⟨β'', d1, d2⟩ := (norm_abs_exists_lem_14 (mvpoly_poly_eq_lem_4 β' P.y) (c1.1.2.1.2 _ wittSubspaceDef_592.1)).2
  refine abs_sum_eq_lem_10 l d1 c1 (by rw [inv_one, mul_one, linear_recurrence_eq_lem_486]) e1 wittSubspaceDef_592.1 (le_of_pow_le_pow_left₀ i0.ne' (by positivity)
    ((d2.trans (mul_le_mul_of_nonneg_left c2 (by positivity))).trans ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  push_cast
  nlinarith [matrix_linear_eq_lem_9940 i m core_arithmetic_le_lem_4728, mul_le_mul_of_nonneg_right e2 (mul_nonneg κ.cast_nonneg i.cast_nonneg)]

end PureShimura.CoreArithmeticNs1968.Q
