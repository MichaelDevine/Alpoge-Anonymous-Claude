import Proofs.PolynomialRings.OptimalSubvarietiesPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
namespace N
theorem matrix_linear_prop_of_matrix_lem_276 {T U : ℂ → ArtinGaloisNs1088 (g + r)} (hT : IsTensorLiouvilleMemPred8 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, AnalyticAt ℂ S fun i j => T t i j) (combinatoricsGraphDef_120 : ∀ t, U t = T t + IsMatrixCoeffMatrixEqZeroPred g (Matrix.of (S (T t)))) :
    ComplexAnalyticNs154 (artinGaloisDef_934 U) := fun p => by
  simp only [artinGaloisDef_934, combinatoricsGraphDef_120, Matrix.add_apply, IsMatrixCoeffMatrixEqZeroPred, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm p.1 = i, finSumFinEquiv.symm p.2 = j
  refine (hT.1 p).fun_add ?_
  rcases i with i | i <;> rcases j with j | j
  iterate 3 exact differentiableOn_const (0 : ℂ)
  exact fun t h => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((h1 t h).comp_of_eq (analytic_eq_lem_24 hT t h) rfl) i)
    j).differentiableAt.differentiableWithinAt
theorem matrix_linear_le_lem_464 (l : coreArithmeticDef_1042) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {p : ArtinGaloisNs1088 (g + r)} (hp : p ∈ absDef_574 g r) :
    (submoduleMatrixSubmoduleDef ℂ 𝔲).map (artin_galois_exists_lem_268 ℂ g r) ≤ submodule_abs_mem_lem_20 (subsetEqualIndicator g 𝔲) p := by
  rintro _ ⟨S, d1, rfl⟩
  obtain ⟨-, m1, -, log_sum_prod_exists_lem⟩ := ((l.val_fld_3830 g r).2.2 p hp).2.2.2.2.2 𝔲 hu
  obtain ⟨𝒬, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := l.val_fld_1842 g r _ _ m1
  refine core_arithmetic_exists_lem_182 _ fun P hP => ?_
  rw [funext fun t : ℂ => witt_subspace_eq_lem_336 P hP (p + t • artin_galois_exists_lem_268 ℂ g r S) (log_sum_prod_exists_lem.ge ⟨_, Submodule.smul_mem _ t d1, by rw [← map_smul]; rfl⟩),
    deriv_const]
theorem matrix_linear_eventually_lem_14 {T : ℂ → ArtinGaloisNs1088 (g + r)} (hT : IsTensorLiouvilleMemPred8 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h : AnalyticAt ℂ S (T 0)) {P : ArtinGaloisNs1088 (g + r) → Prop} (h' : ∀ᶠ p in 𝓝[absDef_574 g r] (T 0), P p) :
    ∀ᶠ t in 𝓝 0, (AnalyticAt ℂ S fun i j => T t i j) ∧ P (T t) :=
  have c := (analytic_eq_lem_24 hT 0 (mem_ball_self one_pos)).continuousAt
  (c.eventually h.eventually_analyticAt).and (((tendsto_nhdsWithin_iff (f := T)).2
    ⟨c, eventually_of_mem (ball_mem_nhds _ one_pos) hT.2⟩).eventually h')
end N
open N

theorem matrix_linear_eq_lem_14004 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (ju : IsMatrixLinearExistsPred444) (idealSubmoduleDef : IsComplexAnalyticEqPred252) : IsTensorLiouvilleExistsPred44 := fun g =>
    ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_284 g) (ju g)) (idealSubmoduleDef g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, idealSubmoduleDef⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.val_fld_2866 g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := s1 _ hp
  obtain ⟨witt_subspace_eq_lem_2272, -, -, S, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := s2 Z _ IsConvexMeasureExistsPred82
  obtain ⟨T, hT, e0, r1, -, r2, matrix_linear_le_lem_238⟩ := polynomial_rings_exists_lem_758 l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ submoduleMatrixSubmoduleDef ℂ 𝔲 ∧ p + IsMatrixCoeffMatrixEqZeroPred g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (matrix_linear_eventually_lem_14 hT₁ witt_subspace_eq_lem_3180 witt_subspace_le_lem_560)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact matrix_linear_mem_lem_1500 _ hp)⟩
  rw [e0] at hp witt_subspace_eq_lem_2272 t2 ⊢
  have m := fun T h => ((l.val_fld_3830 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, combinatoricsGraphDef_120⟩ : ∃ U : ℂ → ArtinGaloisNs1088 (g + r), ∀ t, U t = T t + IsMatrixCoeffMatrixEqZeroPred g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, combinatoricsGraphDef_120 t⟩
  have a3 := matrix_linear_prop_of_matrix_lem_276 hT (fun t h => (r1 t h).2.1) combinatoricsGraphDef_120
  have polynomial_rings_le_lem_1128 := a1 0 z0
  have w := fun T T' h h' => ((l.val_fld_546 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.val_fld_6416 g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((idealSubmoduleDef r 𝔲 D V hV _ hp).1 _ polynomial_rings_le_lem_1128.1 ((D.sep _ hp _ polynomial_rings_le_lem_1128.1).2 (artin_galois_mem_lem_1248 _ polynomial_rings_le_lem_1128))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (witt_subspace_eq_lem_2272 polynomial_rings_le_lem_1128) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [combinatoricsGraphDef_120]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 => finrank_prop_of_submodule_lem_4 G hT.1 a3 (r2 _ h2) (U := submodule_abs_mem_lem_20 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (matrix_linear_le_lem_238 _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp polynomial_rings_le_lem_1128, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact matrix_linear_mem_lem_1500 _ (hT.2 t ht)
  rw [((l.val_fld_546 g r _ _ mvpoly_poly_eq_lem_1986).2.2.2.1 _ ((m _ polynomial_rings_le_lem_1128.1).1.matrix_linear_prop_lem_2132 l)).2.2.1]
  exact ⟨artin_galois_mem_lem_614 l h mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406, mvpoly_poly_submodule_exists_lem_26 le_sup_right _ (matrix_linear_le_lem_464 l D.symm polynomial_rings_le_lem_1128.1 (artin_galois_mem_of_submodule_lem_22 h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [combinatoricsGraphDef_120, add_sub_cancel_left]; rfl⟩))⟩
end OptimalSubvarieties
