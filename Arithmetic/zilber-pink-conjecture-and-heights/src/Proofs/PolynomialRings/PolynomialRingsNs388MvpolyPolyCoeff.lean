import Proofs.PolynomialRings.PolynomialRingsNs882MatrixEq1302
import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1934
import Proofs.PolynomialRings.MatrixLinearNs434MvpolyPolyCard

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs388
open PureShimura PureShimuraBounds.K Matrix MvPolynomial Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs826 (CoreArithmeticNs3204 CoreArithmeticNs812 ComplexAnalyticNs18 polynomialRingsDef_184)
open MatrixLinearNs826.MatrixLinearNs1220 (matrix_linear_eq_lem_4650 matrix_linear_eq_lem_10238 core_arithmetic_exists_lem_526)
open MatrixLinearNs826.K (matrix_eq_lem_332 matrix_eq_lem_2272 ideal_iff_lem_122 matrix_linear_mem_lem_54 det_eq_lem_310)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {c : CoreArithmeticNs3204 D} {F : ℕ → ℕ} {k a r s w d M R B Z : ℕ} {u u' θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {β β' : CoreArithmeticNs1920 D.n ℚ}

theorem IsMvpolyPolyCoeffNeZeroPred (p : 0 < a) (t : ℂ) : ∀ᶠ z in 𝓝 t, z ^ a = t ^ a → z = t := by
  have f : ({z | z ^ a = t ^ a} \ {t}).Finite :=
    (Polynomial.nthRoots a (t ^ a)).finite_toSet.subset fun z h => (Polynomial.mem_nthRoots p).2 h.1
  filter_upwards [f.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with z h e
  exact by_contra fun n => h ⟨e, n⟩
theorem matrixDef_726 (p : 0 < a) (x : Fin r → ℂ) : ‖x‖ ^ a ≤ ‖fun I : Fin a → Fin r => ∏ l, x (I l)‖ := by
  cases isEmpty_or_nonempty (Fin r)
  · rw [Subsingleton.elim x 0, norm_zero, zero_pow p.ne']; exact norm_nonneg _
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖x i‖
  refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) a).trans
    (le_of_eq_of_le ?_ (norm_le_pi_norm _ fun _ => i))
  simp
theorem nat_deg_le_lem_164 (z : 2 ≤ Z) : PolynomialRingsNs410 Z Complex.I :=
  ⟨.X ^ 2 + .C 1, (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero, Polynomial.natDegree_X_pow_add_C.trans_le z, fun i => by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem prod_eq_lem_434 (z : ContainsSpecialLinear Z) (l : a ≤ Z) {x : Fin r → ℂ} (h : PolynomialRingsNs402 Z x) : PolynomialRingsNs402 (A 1 Z) fun I : Fin a → Fin r => ∏ l, x (I l) := by
  obtain ⟨n, t, t0, h⟩ := h
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  refine ⟨fun e => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun e fun _ => i), t ^ a, pow_ne_zero _ t0, fun I => ?_⟩
  have := PolynomialRingsNs274.prod_le_of_card_lem_2 (s := Finset.univ) (f := fun l => t * x (I l)) (by simpa using l) fun l _ => h _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact matrix_linear_le_lem_554 this (PolynomialRingsNs274.mvpoly_poly_le_lem_174 z)
theorem polynomial_rings_eq_lem_6634 {x : Fin r → ℂ} {σ : ℂ ≃+* ℂ} (f : SchemesCurvesNs450 Z σ) (h : PolynomialRingsNs402 Z x) : ConvexMeasureNs1122 (σ ∘ x) x :=
  let ⟨t, t0, h⟩ := h.2
  ⟨σ t / t, div_ne_zero ((map_ne_zero σ).2 t0) t0, funext fun i => show x i = σ t / t * σ (x i) by
    rw [div_mul_eq_mul_div, ← map_mul, f _ (h i), mul_div_cancel_left₀ _ t0]⟩
theorem artin_galois_le_lem_2234 {σ : ℂ ≃+* ℂ} (z : ContainsSpecialLinear Z) (l : r ≤ Z) (f : SchemesCurvesNs450 Z σ) (h : IsArtinGaloisEqPred1512 Z fun p => ∃ y ∈ D.X, ConvexMeasureNs1122 (u y) p) : IsArtinGaloisExistsPred446 σ u := fun y m =>
  have e := fun τ f => (CoreArithmeticNs186.artin_galois_eq_lem_6632 _ Z _ z ((Fintype.card_fin r).trans_le l) h).2.2 τ f _ ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
  ⟨(e σ f).imp fun x ⟨a, t, t0, b⟩ => ⟨a, t⁻¹, inv_ne_zero t0, by rw [b, inv_smul_smul₀ t0]⟩,
    (e σ.symm fun v a => σ.symm_apply_eq.2 (f v a).symm).imp fun x ⟨a, t, t0, b⟩ => ⟨a, σ t, (map_ne_zero σ).2 t0,
      funext fun i => (σ.symm_apply_eq.1 (congrFun b i)).trans (map_mul σ _ _)⟩⟩
theorem den (h : MatrixLinearNs1734 Z β) (i j) : (β i j).den ∣ Z.factorial :=
  Nat.dvd_factorial (β i j).den_pos ((CoreArithmeticNs186.norm_le_lem_130 Z _ (MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
theorem polynomial_rings_prop_lem_628 (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) {y} (z : ContainsSpecialLinear Z) (n : D.n ≤ Z) (h : D.MatrixLinearNs62 D β) (q : MatrixLinearNs1734 Z β) (c : CoreArithmeticNs782 D Z y) :
    CoreArithmeticNs782 D (A 1 Z) (submoduleMatrixMatrixDef_2 β *ᵥ y) := by
  obtain ⟨-, -, a, b, -⟩ := complex_analytic_eq_lem_634 D D _ _ y h (L.abelian_heights_eq_lem_404 (core_arithmetic_le_lem_6338 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩).2.2.2.2.1)
  exact ⟨((abs_subset_lem D).2.1 _ (h.2.2.2 y c.1.1)).2 ((congrArg (D.finrankDef_12 · _) b).trans (a.trans (((abs_subset_lem D).2.1 y c.1.1).1 c.1))),
    PolynomialRingsNs882.matrix_linear_eq_lem_120 z n (fun x => MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
theorem polynomial_rings_eq_lem_540 (m : 3 ∣ M) (b : ComplexAnalyticNs18 M k θ) : AbelianHeightsNs490 D k θ := ⟨b.2.1, fun j f h =>
  let ⟨_, p, e⟩ := b.2.2.2.2 j f (PolynomialRingsNs1568.K.witt_subspace_eq_lem_1516 h m)
  (PolynomialRingsNs882.hb p).imp fun _ h y hy => (congrArg _ (e y hy)).trans_le (h _)⟩
theorem polynomial_rings_eq_lem_306 (p : 0 < a) (h : AbelianHeightsNs490 D k u) : AbelianHeightsNs490 D (k * a * 1) (prodDef_104 D a u) := ⟨mul_pos (mul_pos h.1 p) one_pos, fun j f m => by
  rw [mul_one, mul_assoc] at m
  obtain ⟨C, e⟩ := h.2 _ f m
  refine ⟨|C|, fun y hy => (e y hy).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (matrixDef_726 p _) j⟩
theorem polynomial_rings_le_lem_752 (y) : polynomialRingsDef_184 D β k θ y = fun i => (D.detDef_26 ((submoduleMatrixMatrixDef_2 β).map Complex.ofReal) y ^ k)⁻¹ * θ (submoduleMatrixMatrixDef_2 β *ᵥ y) i :=
  funext fun _ => div_eq_inv_mul _ _
theorem absMeasurableDef (g : PolynomialRingsNs712 F) (t : IsCardLePred126 F^[3]) (q : CoreArithmeticNs842 F D R) (b : R ≤ B) (l : ConvexMeasureSitesNs M B) {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin s → ℂ} (e : w = k * a)
    (z : w + s + 1 + r ^ a ≤ B) (bs : ComplexAnalyticNs18 M w η) (v : Val F D B η) (polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 M k (u · i)) (matrixLinearDef_510 : AbelianHeightsNs490 D k u) (v' : Val F^[2] D B u) :
    CoreArithmeticNs1462 D (PolynomialRingsNs410 (F^[27] B)) 1 η (prodDef_104 D a u) := by
  subst e
  have f : F ≤ F^[3] := polynomial_rings_le_lem_860 g (j := 1) (by omega)
  refine (t D R (q.mono f le_rfl) B b M _ _ η 1 _ _ l (by simpa using z) (matrix_linear_exists_lem_1514 bs) (v.mono f le_rfl) (fun I => ?_)
    (polynomial_rings_eq_lem_306 (Nat.pos_of_mul_pos_left bs.2.1) matrixLinearDef_510) fun B' b' y c => ?_).mono fun x h =>
      matrix_linear_le_lem_554 h (congrFun (Function.iterate_mul F 3 9) B).ge
  · have := PolynomialRingsNs1568.K.sum_prod_mem_lem_230 Finset.univ (F := fun l y => u y (I l)) (a := fun _ => k) fun l _ => polynomial_rings_iff_lem_218 _
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, ← mul_one (k * a)] at this
  have o : B ≤ F^[2] B' := le_trans b' (polynomial_rings_le_lem_860 g (j := 0) (by omega) B')
  exact (prod_eq_lem_434 (le_trans q.sd.1 (b.trans o)) (le_trans ((Nat.le_mul_of_pos_left a matrixLinearDef_510.1).trans (by omega)) o) (v' B' b' y c)).mono
    ((PolynomialRingsNs882.CombinatoricsGraphNs6 g le_rfl).trans_eq (Function.iterate_succ_apply' F 2 B').symm)

section
variable (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (K) (h : D.MatrixLinearNs62 D β) (h' : D.MatrixLinearNs62 D β') (i : β * β' = 1) (a₁ : ∀ i j, (β i j).den ∣ d)
  (a₂ : ∀ i j, (β' i j).den ∣ d)
include cn hc ce K h h' i a₁ a₂
open PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 in
theorem polynomial_rings_eq_lem_612 {f} (m : D.ArtinGaloisNs1316 M k f) : D.ArtinGaloisNs1316 (M * (d * d)) k (MatrixLinearNs826.idealIdealDef D (submoduleMatrixMatrixDef_2 β) k f) := by
  refine ⟨MatrixLinearNs826.K.core_arithmetic_mem_lem_978 cn hc ce K.toComplexAnalyticNs30 (matrix_linear_mem_lem_54 h) m.1, fun γ g y hy => ?_⟩
  obtain ⟨δ, g', e⟩ := MatrixLinearNs434.val_lt_lem_128 h.2.2.1 ((Set.image_subset_iff.2 h.2.2.2).antisymm fun y m => ⟨_, h'.2.2.2 y m,
    show submoduleMatrixMatrixDef_2 β *ᵥ submoduleMatrixMatrixDef_2 β' *ᵥ y = y by rw [mulVec_mulVec, ← matrix_eq_lem_2850, i, matrix_eq_lem_870, one_mulVec]⟩) i (mul_eq_one_comm.1 i) a₁ a₂ g
  have : CombinatoricsGraphNs1064.idealIdealDef D γ k (MatrixLinearNs826.idealIdealDef D (submoduleMatrixMatrixDef_2 β) k f) y = MatrixLinearNs826.idealIdealDef D (submoduleMatrixMatrixDef_2 β) k f y := by
    rw [matrix_eq_lem_332, matrix_eq_lem_2272 cn _ (det_eq_lem_310 cn g) hy, ← e, ← matrix_eq_lem_2272 cn _ (matrix_linear_mem_lem_54 h) hy, ← matrix_eq_lem_332]
    exact congrArg (· / _) (core_arithmetic_exists_lem_526 cn m g' (h.2.2.2 y hy))
  exact ((div_eq_iff (pow_ne_zero k (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 g) hy).1)).1 this).trans (mul_comm _ _)
open PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 in
theorem polynomial_rings_eq_lem_2144 (lv : PureShimura.F.CanonicalHeights) (dg : IsNormExistsPred70) (p : 0 < d) (m : AbelianHeightsNs490 D k θ) : AbelianHeightsNs490 D k (polynomialRingsDef_184 D β k θ) := ⟨m.1, fun j f polynomial_rings_iff_lem_218 => by
  have i' := mul_eq_one_comm.1 i
  refine ((dg D k _ θ m).2 _ _ j _ (CoreArithmeticNs3740.J.polynomial_rings_prop_lem_952 lv (by positivity)) (CoreArithmeticNs3740.J.matrix_linear_lt_lem_86 (polynomial_rings_eq_lem_612 K cn hc ce h' h i' a₂ a₁ polynomial_rings_iff_lem_218))).imp fun C e y hy => ?_
  have e₁ : f y = MatrixLinearNs826.idealIdealDef D (submoduleMatrixMatrixDef_2 β) (k * j) (MatrixLinearNs826.idealIdealDef D (submoduleMatrixMatrixDef_2 β') (k * j) f) y := by
    rw [matrix_eq_lem_2272 cn _ (matrix_linear_mem_lem_54 h) hy, ← matrix_eq_lem_2850, i', matrix_eq_lem_870, ideal_iff_lem_122 cn hy]
  refine le_of_eq_of_le (congrArg _ (e₁.trans (div_eq_inv_mul _ _))) ?_
  rw [show polynomialRingsDef_184 D β k θ y = (D.detDef_26 ((submoduleMatrixMatrixDef_2 β).map Complex.ofReal) y ^ k)⁻¹ • θ (submoduleMatrixMatrixDef_2 β *ᵥ y) from polynomial_rings_le_lem_752 y, norm_smul, mul_pow, norm_mul, pow_mul, ← inv_pow, norm_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (e _ (h.2.2.2 y hy)) (by positivity)⟩
end

variable (det_deriv_eq_lem_6 : MatrixLinearNs826.IsBijIffPred)
include det_deriv_eq_lem_6
theorem polynomial_rings_eq_of_mvpoly_poly_lem_792 {t : ℂ} (h : K.CombinatoricsGraphNs80 c k u (t • u)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous 1) (f : P.map (c.σ : ℂ →+* ℂ) = P) :
    K.J c k (fun y => eval (u y) P) (t • fun y => eval (u y) P) := by
  have := (det_deriv_eq_lem_6 D K c).2.2.2.2.1 _ _ _ _ _ P h p
  rw [mul_one, f] at this
  exact matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 this (fun _ _ => rfl) fun x _ => (PolynomialRingsNs882.hom p t (u x)).trans (by rw [pow_one]; rfl)
theorem matrix_linear_exists_of_poly_lem (it : MatrixLinearNs826.IsDiffAnalyticSubmoduleNeZeroPred) {τ : ℂ} (p : 0 < a) (t0 : τ ≠ 0) (h : K.CombinatoricsGraphNs80 c k u u') (n : u c.y' ≠ 0) (ho : ∀ i, D.ComplexAnalyticNs154 (u · i))
    (v : K.CombinatoricsGraphNs80 c (k * a) (prodDef_104 D a u) (τ • prodDef_104 D a u)) : ∃ t : ℂ, t ≠ 0 ∧ K.CombinatoricsGraphNs80 c k u (t • u) := by
  obtain ⟨o, n⟩ := Function.ne_iff.1 n
  have m := c.ok.2.1
  have J := (det_deriv_eq_lem_6 D K c).2.2.2.1
  have e : ∀ I, ∀ᶠ x in 𝓝[D.X] c.y', prodDef_104 D a u' x I = τ * prodDef_104 D a u x I := fun I => by
    have := (det_deriv_eq_lem_6 D K c).2.2.2.2.1 _ k a u u' (∏ l, X (I l)) h (by
      simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _)
    simp only [map_prod, map_X, eval_X] at this
    exact ((J _ _ _ this).2.2.2.1 _).1 (v I)
  have matrix_linear_eq_lem_2250 := ((it D _).2.1 _ m ((it D _).1.1 (ho o) _ m)).1
  have nz := Tendsto.eventually_ne matrix_linear_eq_lem_2250 n
  have e0 : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = τ := (e fun _ => o).mp (nz.mono fun x z w => by
    simp only [prodDef_104, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w
    rw [div_pow, w, mul_div_cancel_right₀ _ (pow_ne_zero _ z)])
  have e1 := e0.self_of_nhdsWithin m
  have q : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = (u' c.y' o / u c.y' o) ^ a → u' x o / u x o = u' c.y' o / u c.y' o :=
    Tendsto.eventually (((it D _).2.1 _ m (J _ _ _ (h o)).2.1).1.div matrix_linear_eq_lem_2250 n) (IsMvpolyPolyCoeffNeZeroPred p _)
  generalize u' c.y' o / u c.y' o = t at e1 q
  have t1 : t ≠ 0 := fun z => t0 (by rw [← e1, z, zero_pow p.ne'])
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 p
  refine ⟨t, t1, fun i => ((J _ _ _ (h i)).2.2.2.1 _).2 ?_⟩
  filter_upwards [e (Fin.cons i fun _ => o), e0, nz, q] with x w polynomial_rings_lt_lem_158 z q
  simp only [prodDef_104, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (div_eq_iff z).1 (q (polynomial_rings_lt_lem_158.trans e1.symm))] at w
  exact mul_right_cancel₀ (pow_ne_zero b (mul_ne_zero t1 z)) (w.trans (by rw [← e1]; show _ = t * u x i * _; ring))

theorem polynomial_rings_prop_lem_1746 (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244)
    (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (el : MatrixLinearNs826.IsAbsExistsPred82) (it : MatrixLinearNs826.IsDiffAnalyticSubmoduleNeZeroPred) (polynomial_rings_prop_lem_664 : MatrixLinearNs826.IsCardExistsPred114) (pf : MatrixLinearNs826.MatrixLinearNs1980) (one : IsExpExistsPred2) (dg : IsNormExistsPred70) (artin_galois_eq_lem_1990 : CoreArithmeticNs1860 (A 20))
    (g : PolynomialRingsNs712 F) (convexMeasureDef_126 : IsCardLePred126 F^[3]) (ac : IsPolynomialRingsExistsPred286 F) (co : IsDiffAbsExistsPred F) : IsPolynomialRingsEqPred586 F := fun D R Q H K Y matrix_linear_le_lem_2338 B hB N L σ f => by
  obtain ⟨s, e, mvpoly_poly_ideal_mem_lem_34⟩ : ∃ s : Sc, (∀ j, s.convex_measure_le_lem_54 j = F^[j] B) ∧ ∀ i j, F^[i] (s.convex_measure_le_lem_54 j) = s.convex_measure_le_lem_54 (i + j) :=
    ⟨coreArithmeticDef_1832 g (le_trans Q.sd.1 hB), fun _ => rfl, fun i j => (Function.iterate_add_apply F i j B).symm⟩
  replace f : ∀ j ≤ 99 * 99, SchemesCurvesNs450 (s.convex_measure_le_lem_54 j) σ := fun j l z h =>
    f z (matrix_linear_le_lem_554 h ((s.up l).trans_eq ((e _).trans (congrFun (Function.iterate_mul F 99 99) B))))
  have b : ∀ j, B ≤ s.convex_measure_le_lem_54 j := fun j => (e 0).ge.trans s.up
  have b' : ∀ j, R ≤ s.convex_measure_le_lem_54 j := fun j => le_trans hB (b j)
  have f2 : F ≤ F^[2] := polynomial_rings_le_lem_860 g (j := 1) (by omega)
  obtain ⟨c, cm⟩ : ∃ c, CoreArithmeticNs782 D (s.convex_measure_le_lem_54 1) c := by_contra fun n => one_ne_zero (Q.core_arithmetic_eq_lem_9302 B hB (D.core_arithmetic_eq_of_matrix_lem_476 3) 0 (Nat.zero_le _) (fun _ => 1)
    ⟨le_rfl, by simp, (Subgroup.relIndex_self _).trans_le (L.1.trans_le L.2.2)⟩ (CoreArithmeticNs3740.J.core_arithmetic_iff_lem_556.2 ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).one_mem, fun _ _ _ _ =>
      ((mul_one _).trans (pow_zero _)).symm⟩) (fun y h => (n ⟨y, h.mono (e 1).ge⟩).elim) _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  obtain ⟨α, a1, a2, norm_sum_eq_lem_28⟩ := artin_galois_eq_lem_1990 D _ c (matrix_linear_eq_lem_12628 Q.sd (b' 1)) cm
  replace a1 := core_arithmetic_le_of_matrix_lem_48 a1 ((core_arithmetic_le_lem_2526 g (n := 3) (by omega) _).trans_eq (mvpoly_poly_ideal_mem_lem_34 3 1))
  replace a2 := core_arithmetic_le_of_matrix_lem_48 a2 ((core_arithmetic_le_lem_2526 g (n := 3) (by omega) _).trans_eq (mvpoly_poly_ideal_mem_lem_34 3 1))
  have h := norm_sum_eq_lem_28.1.1
  have h' := ((el D).2.1 α norm_sum_eq_lem_28.1).1.1
  have i : α * α⁻¹ = 1 := mul_nonsing_inv α (Ne.isUnit fun z => (matrix_linear_mem_lem_54 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _))))
  have : CoreArithmeticNs1070 s N 0 := ⟨L.2.2.trans (b 0)⟩
  have L' : ConvexMeasureSitesNs (N * ((s.convex_measure_le_lem_54 (3 + 1)).factorial * (s.convex_measure_le_lem_54 (3 + 1)).factorial)) (s.convex_measure_le_lem_54 7) :=
    ⟨mul_pos L.1 (by positivity), L.2.1.mul_right _, absDef s _ _⟩
  obtain ⟨w, r, η, wd, sz, ⟨bs, -⟩, v⟩ := H _ (b' 7) _ _ L' (s.convex_measure_le_lem_54 1).factorial_pos (absDef s _ _)
  replace sz := sz.trans_eq (mvpoly_poly_ideal_mem_lem_34 1 7)
  have polynomial_rings_eq_of_mvpoly_poly_lem_1356 : ∀ {k a t} {u : _ → Fin t → ℂ}, w = k * a → t ≤ F B → (∀ i, D.ArtinGaloisNs1316 _ k (u · i)) → AbelianHeightsNs490 D k u → Val F^[2] D (s.convex_measure_le_lem_54 11) u →
      CoreArithmeticNs1462 D (fun z => σ z = z) 1 η (prodDef_104 D a u) := fun {k a t u} matrix_linear_eq_lem_13958 l polynomial_rings_iff_lem_218 matrixLinearDef_510 v' =>
    have : CoreArithmeticNs1070 s (w + r) 8 := ⟨sz⟩
    have : CoreArithmeticNs1070 s t 1 := ⟨l.trans (e 1).ge⟩
    have : CoreArithmeticNs1070 s a 8 := ⟨((Nat.le_mul_of_pos_left a matrixLinearDef_510.1).trans matrix_linear_eq_lem_13958.ge).trans (le_of_add_le_left sz)⟩
    (absMeasurableDef g convexMeasureDef_126 Q (b' 11) (core_arithmetic_le_lem_6596 L' s.up) matrix_linear_eq_lem_13958 (absDef s _ _) bs (v.mono le_rfl s.up) polynomial_rings_iff_lem_218 matrixLinearDef_510 v').mono fun z h =>
      f _ (by omega) z (matrix_linear_le_lem_554 h (mvpoly_poly_ideal_mem_lem_34 27 11).le)
  have lm : ∀ M, 3 ∣ M → M ∣ N → ConvexMeasureSitesNs M B := fun M m n => ⟨Nat.pos_of_dvd_of_pos n L.1, m, (Nat.le_of_dvd L.1 n).trans L.2.2⟩
  have pm : ∀ M, 3 ∣ M → M ∣ N → ∃ a, w = Y.w M * a ∧ CoreArithmeticNs1462 D (fun z => σ z = z) 1 η (prodDef_104 D a (Y.η M)) := fun M m n =>
    have y := matrix_linear_le_lem_2338 B hB M (lm M m n)
    have z := (Y.bs M (lm M m n).1 m).2
    ((Nat.dvd_factorial z.2.1 ((le_of_add_le_left y.1).trans (e 1).ge)).trans wd).imp fun a matrix_linear_eq_lem_13958 => ⟨matrix_linear_eq_lem_13958, polynomial_rings_eq_of_mvpoly_poly_lem_1356 matrix_linear_eq_lem_13958 (le_of_add_le_right y.1)
      (fun i => PolynomialRingsNs1568.K.witt_subspace_eq_lem_1516 (z.2.2.1 i) (n.mul_right _)) (polynomial_rings_eq_lem_540 m z) (y.2.mono f2 (b 11))⟩
  have polynomial_rings_eq_lem_3516 := (Y.bs 3 three_pos dvd_rfl).2
  have h_val_hyp_172 := matrix_linear_le_lem_2338 B hB 3 (lm 3 dvd_rfl L.2.1)
  obtain ⟨ε, matrix_linear_eq_lem_2184, -⟩ := tensor_liouville_eq_lem D
  obtain ⟨a, rfl, core_arithmetic_ne_zero_lem_70⟩ := pm 3 dvd_rfl L.2.1
  have T := one D K _ _ _ polynomial_rings_eq_lem_3516 σ ε α _ a r η c cm.1.1 norm_sum_eq_lem_28 matrix_linear_eq_lem_2184 L'.1 L'.2.1 bs (f 0 (by omega) _ (nat_deg_le_lem_164 (le_trans (by decide) (s.abs_lt_lem_418 0))))
    (fun i => f 1 (by omega) _ (MatrixLinearNs2644.coeff_ne_zero_lem_18 Complex.ofRealHom (cm.2 (i, ()))))
    (polynomial_rings_eq_lem_6634 (f _ (by omega)) ((v _ le_rfl c (cm.mono s.up)).mono (mvpoly_poly_ideal_mem_lem_34 1 7).le))
    (artin_galois_le_lem_2234 (s.abs_lt_lem_418 _) ((le_of_add_le_right sz).trans s.up) (f _ (by omega))
      (matrix_iff_lem_174 (co D R Q _ (b' _) _ _ _ η (core_arithmetic_le_lem_6596 L' s.up) sz bs (v.mono le_rfl s.up)) (mvpoly_poly_ideal_mem_lem_34 9 _).le)) core_arithmetic_ne_zero_lem_70
    (polynomial_rings_eq_of_mvpoly_poly_lem_1356 rfl (le_of_add_le_right h_val_hyp_172.1) (fun j => polynomial_rings_eq_lem_612 K cn hc ce h h' i (den a1) (den a2) (PolynomialRingsNs1568.K.witt_subspace_eq_lem_1516 (polynomial_rings_eq_lem_3516.2.2.1 j) L.2.1))
      (polynomial_rings_eq_lem_2144 K cn hc ce h h' i (den a1) (den a2) lv dg (Nat.factorial_pos _) (polynomial_rings_eq_lem_540 dvd_rfl polynomial_rings_eq_lem_3516)) fun B' o y c => by
        rw [polynomial_rings_le_lem_752]
        exact PolynomialRingsNs882.matrix_eq_lem_1302 (h_val_hyp_172.2 _ (((b 11).trans o).trans (abs_eq_lem_1510 g _)) _ ((polynomial_rings_prop_lem_628 core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 abs_subset_lem (le_trans (s.abs_lt_lem_418 11) o)
          (Q.sd.2.1.1.trans ((b' 11).trans o)) h (core_arithmetic_le_of_matrix_lem_48 a1 (le_trans s.up o)) c).mono (PolynomialRingsNs882.CombinatoricsGraphNs6 g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (MatrixLinearNs826.K.IsAbsPropPred42 cn (matrix_linear_mem_lem_54 h) c.1.1).1)))
  suffices tac_step_4 : ∀ d : CoreArithmeticNs3204 D, d.σ = σ → _ → ArtinGaloisNs636 K Y N d from fun y m => (T y m).imp (.imp fun d u => ⟨u.1, u.2.1, tac_step_4 d u.1 u.2.2⟩)
    (.imp fun d u => ⟨u.1, u.2.1, tac_step_4 d u.1 u.2.2⟩)
  rintro d rfl ⟨prop_fld_68, t, t0, j⟩
  refine ⟨prop_fld_68, fun M m n => ?_⟩
  obtain ⟨a', matrix_linear_eq_lem_13958, t₀, P, n0, hP⟩ := pm M m n
  obtain ⟨⟨j', coreArithmeticDef_1900⟩, z⟩ := Y.bs M (lm M m n).1 m
  have y := matrix_linear_le_lem_2338 B hB M (lm M m n)
  have rk : ∀ i, MatrixLinearNs826.PolynomialRingsNs2058 D (Y.w 3 * j') (Y.η M · i) := fun i => coreArithmeticDef_1900 ▸ (MatrixLinearNs826.MatrixLinearNs1220.artinGaloisDef_56 cn polynomialRingsDef_692 primeDef_258 (lm M m n).1 (z.2.2.1 i) (one_mem _)).2
  choose u' hu using fun i => (polynomial_rings_prop_lem_664 D K _ _ _ d.ok.1 ((pf D K _ _ _ polynomial_rings_eq_lem_3516 _ d.ok.1 j').1 _ (rk i))).1 d rfl
  rw [← coreArithmeticDef_1900] at hu
  rw [matrix_linear_eq_lem_13958] at j
  refine (matrix_linear_exists_of_poly_lem det_deriv_eq_lem_6 it (a := a') (τ := d.σ t₀ * t / t₀) (u' := fun y i => u' i y) (Nat.pos_of_mul_pos_left (bs.2.1.trans_eq matrix_linear_eq_lem_13958))
    (div_ne_zero (mul_ne_zero ((map_ne_zero _).2 n0) t0) n0) hu ((dg D _ _ _ (polynomial_rings_eq_lem_540 m z)).1 _ d.ok.2.1) (fun i => (z.2.2.1 i).1.1)
    fun I => matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (matrix_linear_eq_lem_10238 det_deriv_eq_lem_6 (polynomial_rings_eq_of_mvpoly_poly_lem_792 det_deriv_eq_lem_6 j (hP I).1 (MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans ((hP I).2.1 μ))) t₀)
      (fun x m => ((hP I).2.2 x m).symm) fun x m => ?_).imp fun t' mvpolyPolyDef_950 => ⟨mvpolyPolyDef_950.1, fun γ hγ i => ?_⟩
  · show d.σ t₀ * (t * eval (η x) (P I)) = d.σ t₀ * t / t₀ * prodDef_104 D a' (Y.η M) x I
    rw [(hP I).2.2 x m]; field_simp
  obtain ⟨G, g1, g2⟩ := ac D R Q _ (b' 1) M _ _ _ (core_arithmetic_le_lem_6596 (lm M m n) (b 1)) (y.1.trans (e 1).ge) (matrix_linear_exists_lem_1514 z) (y.2.mono le_rfl (b 1)) γ hγ
  have ev : ∀ x ∈ D.X, eval (Y.η M x) (∑ l, C (G i l) * X l) = CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w M) (Y.η M · i) x := fun x m => by
    rw [g2 x m]; simp [mulVec, dotProduct]
  refine matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (polynomial_rings_eq_of_mvpoly_poly_lem_792 det_deriv_eq_lem_6 mvpolyPolyDef_950.2 (IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X ℂ l).C_mul _) ?_) ev fun x m => congrArg (t' * ·) (ev x m)
  simp only [map_sum, map_mul, map_C, map_X]
  exact Finset.sum_congr rfl fun l _ => congrArg (C · * _) (f _ (by omega) _ (matrix_linear_le_lem_554 (g1 i l) (mvpoly_poly_ideal_mem_lem_34 9 1).le))

end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs388
