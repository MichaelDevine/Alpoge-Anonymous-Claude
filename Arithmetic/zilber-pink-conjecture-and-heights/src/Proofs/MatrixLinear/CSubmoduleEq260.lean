import Proofs.PolynomialRings.CArtinGaloisEqPart2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem submodule_eq_lem_260 (T : ArtinGaloisNs1088 (g + r)) : tensorLiouvilleDef_70 ⊥ T = submoduleDef_14 T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem convex_measure_eq_lem_7214 (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) (s S : ArtinGaloisNs1088 r) : IsConvexMeasureExistsPred2 τ v (S + s) = IsConvexMeasureExistsPred2 τ v s + IsMatrixCoeffMatrixEqZeroPred g S := by
  ext i j
  simp only [IsConvexMeasureExistsPred2, IsMatrixCoeffMatrixEqZeroPred, reindex_apply, submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp
  ring
theorem matrix_linear_mem_lem_1160 (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) : tau_2 (IsConvexMeasureExistsPred2 τ v s) = τ := by ext i j; simp [tau_2, IsConvexMeasureExistsPred2]
theorem submodule_abs_eq_lem_4 {U : Sub r} (h : ∀ S ∈ U, S.IsSymm) {S : ArtinGaloisNs1088 r} (m : S ∈ submoduleMatrixSubmoduleDef ℂ U) : S.IsSymm := by
  induction m using Submodule.span_induction with
  | mem x hx => obtain ⟨A, a, rfl⟩ := hx; exact (h A a).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem abs_prod_exists_lem_2 : PolynomialRingsNs660 (0 : AbelianHeightsNs14 g ℚ) := by simp [PolynomialRingsNs660]
def complex_analytic_eq_lem_4 (S : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : ℂ := (fun j => (suppCoeffDef o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (suppCoeffDef o j : ℂ)) / 2
theorem supp_abs_ne_lem {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) :
    co M T ≠ 0 := fun e => let ⟨c, hc⟩ := (coreArithmeticDef_2492.off T h).2 none; hc (congrFun e _)
theorem matrix_linear_eq_lem_4970 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → ArtinGaloisNs1088 (g + r)} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (m : Φ w ∈ absDef_574 g r) (M : ℕ) (k : tensorLiouvilleDef_74 g r M) :
    AnalyticAt ℂ (fun w => co M (Φ w) k) w :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of T') k) (f := fun w i j => Φ w i j)
    (((mvpoly_poly_eq_lem_1986 g r).1 _ m).2.2.1 _) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j)
theorem matrix_linear_eq_lem_7618 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {M : ℕ} {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) (c : MatrixLinearNs1568 g M) :
    co M T (none, c) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c := (((mvpoly_poly_eq_lem_1986 g r).1 T h).2.2.2 M (none, c)).2

variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042)
include l
theorem matrix_linear_mem_lem_2646 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm) :
    T + IsMatrixCoeffMatrixEqZeroPred g S ∈ absDef_574 g r ∧ ∀ M k, co M (T + IsMatrixCoeffMatrixEqZeroPred g S) k = ex (complex_analytic_eq_lem_4 S k.1) * co M T k := by
  obtain ⟨-, a, -, e⟩ := (l.val_fld_1226 g r).1 T h
  obtain ⟨m, e1, e2, matrix_linear_eq_lem_9940, -⟩ := (l.val_fld_1226 g r).2.1 (tau_2 T) h.2 (polynomial_rings_eq_lem_2610 T) _ (a.add hS)
  rw [e]
  refine ⟨m, fun M k => ?_⟩
  rw [(((mvpoly_poly_eq_lem_1986 g r).1 T h).2.2.2 M k).1, (((mvpoly_poly_eq_lem_1986 g r).1 _ m).2.2.2 M k).1, e1, e2, matrix_linear_eq_lem_9940,
    add_mulVec, dotProduct_add, add_div, artin_galois_eq_lem_10166, complex_analytic_eq_lem_4]
  ring
theorem polynomial_rings_ne_zero_lem_164 {A : AbelianHeightsNs14 (g + r) ℚ} : IsTensorLiouvilleExistsPred10 A ↔ ∃ c a v S, PolynomialRingsNs660 a ∧ S.IsSymm ∧ A = linearRecurrenceDef c a v S :=
  ⟨fun ⟨a, c, h⟩ => ⟨-c, ((l.val_fld_388 g r).2.1 ℚ A (-c)).1 ⟨a, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => let ⟨a, b⟩ := ((l.val_fld_388 g r).2.1 ℚ A c).2 h; ⟨a, _, b⟩⟩
theorem matrix_linear_mem_lem_1944 (b : MatrixLinearNs2262 g r ℚ) {c : MatrixLinearNs1734 r ℚ} (h : c.IsSymm) : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 b c) :=
  (((l.val_fld_346 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem matrix_linear_eq_lem_4008 {α : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    finrankDef_12 (submoduleDef_14 (artinGaloisDef_1512 α T)) (artinGaloisDef_1512 α T) = finrankDef_12 (submoduleDef_14 T) T ∧ ∀ T', ConvexMeasureNs1540 (submoduleDef_14 T) T' → ConvexMeasureNs1540 (submoduleDef_14 (artinGaloisDef_1512 α T)) (artinGaloisDef_1512 α T') := by
  have := ((l.val_fld_1450 g r α h).2.2.2 _ _ ((l.val_fld_1450 g r α h).2.2.1 ⊥ T hT)).2.2
  rw [submodule_eq_lem_260, submodule_eq_lem_260] at this
  exact ⟨(this T hT).2.2.2, fun T' a => (this T' a.1).2.1 a⟩
include G
theorem matrix_linear_eq_lem_11750 (b : MatrixLinearNs2262 g r ℚ) {c : MatrixLinearNs1734 r ℚ} (h : c.IsSymm) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : MatrixLinearNs2262 g r ℝ) {s : ArtinGaloisNs1088 r}
    (hs : s.IsSymm) : artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c) (IsConvexMeasureExistsPred2 τ v s) = IsConvexMeasureExistsPred2 τ (v + submoduleMatrixMatrixDef_2 b) (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) v)) := by
  rw [((l.val_fld_1226 g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h, ((G.f.val_fld_4024 g).2.2.1 τ).1,
    show toR (1 : AbelianHeightsNs14 g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul]
theorem sum_mem_of_ideal_lem_10 : ∃ 𝔯 : Lie (g + r), ∀ T ∈ absDef_574 g r, ArtinGaloisNs1668 𝔯 T ∧ (∀ T' ∈ absDef_574 g r, tau_2 T' = tau_2 T → T' ∈ submoduleAbsDef 𝔯 T) ∧
    finrankDef_12 (𝔯 ⊓ submoduleDef_14 T) T + sd (tau_2 T) ≤ finrankDef_12 (submoduleDef_14 T) T := by
  obtain ⟨𝔭, hp, h_step_hyp_14842⟩ := (l.val_fld_3830 g r).2.1
  refine ⟨mk true ⊥ (submoduleAbsDef_2 𝔭) (core_arithmetic_eq_lem_192 𝔭), fun T hT => ?_⟩
  have am := ((l.val_fld_3830 g r).2.2 T hT).1
  have h7 := (l.val_fld_4914 g r T hT).2.2.1
  obtain ⟨det_eq_lem_342, -, -, a7⟩ := h7 𝔭 (fun A h => (hp A).1 h)
    (𝔭.le_normalizer ((hp _).2 ((polynomial_rings_ne_zero_lem_164 l).2 ⟨1, 0, 0, 0, abs_prod_exists_lem_2, isSymm_zero, rfl⟩)))
  obtain ⟨mem, e0, e1, e2⟩ := (l.val_fld_388 g r).2.2.2 true ⊥ (submoduleAbsDef_2 𝔭) (core_arithmetic_eq_lem_192 𝔭)
    ⟨fun A h => (LieSubalgebra.mem_bot A).1 h ▸ abs_prod_exists_lem_2, det_eq_lem_342.2.1,
      fun a h v _ => by rw [(LieSubalgebra.mem_bot a).1 h, Matrix.zero_mul]; exact zero_mem _, det_eq_lem_342.2.2.2⟩
  generalize mk true ⊥ (submoduleAbsDef_2 𝔭) (core_arithmetic_eq_lem_192 𝔭) = 𝔯 at *
  have par : ∀ A ∈ 𝔯, IsTensorLiouvilleExistsPred10 A := fun A h =>
    let ⟨c, _, a, ha, v, _, S, hS, e⟩ := (mem A).1 h
    (polynomial_rings_ne_zero_lem_164 l).2 ⟨c, a, v, S, (LieSubalgebra.mem_bot a).1 ha ▸ abs_prod_exists_lem_2, det_eq_lem_342.2.1 S hS, e⟩
  have matrix_linear_prop_lem_2132 : submoduleDef_14 T ≤ 𝔯.normalizer := fun A h => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, ha, hS, rfl⟩ := (polynomial_rings_ne_zero_lem_164 l).1 (am.2.1 A h)
    obtain ⟨c', -, a', ha', v', -, S', hS', rfl⟩ := (mem B).1 hB
    obtain rfl := (LieSubalgebra.mem_bot a').1 ha'
    obtain ⟨-, -, -, IsMatrixSumEqPred2, matrix_linear_le_of_matrix_lem_2⟩ := (l.val_fld_388 g r).1 ℚ c c' 0 a 0 v v' S S'
    exact (mem _).2 ⟨0, fun _ => rfl, _, by simp, _,
      Submodule.subset_span ((hp _).2 ((polynomial_rings_ne_zero_lem_164 l).2 ⟨0, 0, _, 0, abs_prod_exists_lem_2, isSymm_zero, rfl⟩)), _,
      Submodule.subset_span ((hp _).2 ((polynomial_rings_ne_zero_lem_164 l).2 ⟨0, 0, 0, _, abs_prod_exists_lem_2,
        (IsMatrixSumEqPred2.add (hS.smul _)).sub ((det_eq_lem_342.2.1 S' hS').smul _), rfl⟩)), matrix_linear_le_of_matrix_lem_2 ha abs_prod_exists_lem_2⟩
  have N := (((l.val_fld_3830 g r).2.2 T hT).2.2.2.1 𝔯 par).2 matrix_linear_prop_lem_2132
  have w : IsConvexMeasureLtPred g r ∈ 𝔯 := (mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (h7 𝔯 par (𝔯.le_normalizer w)).2.2.2 N
  obtain ⟨N', add⟩ := ((l.val_fld_546 g r 𝔯 T N).2.2.2.1 _ (am.matrix_linear_prop_lem_2132 l)).2.2.2.2 matrix_linear_prop_lem_2132
  have w' : IsConvexMeasureLtPred g r ∈ 𝔯 ⊔ submoduleDef_14 T := (le_sup_left : 𝔯 ≤ _) w
  obtain ⟨norm_abs_exists_lem_4, -, coreArithmeticDef_1900, sum_eq_lem_1946⟩ := h7 _ N'.2.1 (LieSubalgebra.le_normalizer _ w')
  refine ⟨N, fun T' h e => ?_, ?_⟩
  · have := (h_step_hyp_14842 T hT).2.1.ge h
    rw [(a7 ((h_step_hyp_14842 T hT).1.matrix_linear_prop_lem_2132 l)).2.1] at this
    rw [mvpoly_poly_eq_lem_1986, e1, e2]
    exact ⟨h, ⟨h.2, by rw [e, sub_self]; exact zero_mem _⟩, this.2.2⟩
  · have s := ((G.f.val_fld_6634 g _).2.1 _ (((l.val_fld_4914 g r T hT).2.1 _ _ _ norm_abs_exists_lem_4).1.1
      (coreArithmeticDef_1900 w' ▸ am.up le_sup_right N'.2.1)).1).2.2.2.2.1
    have m1 : submoduleAbsDef_2 𝔯 ≤ submoduleAbsDef_2 (𝔯 ⊔ submoduleDef_14 T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have log_sum_prod_exists_lem : core_arithmetic_eq_lem_192 𝔯 ≤ core_arithmetic_eq_lem_192 (𝔯 ⊔ submoduleDef_14 T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have z : MatrixLinearNs2372.finrankDef_12 (⊥ : Lie g) (tau_2 T) = 0 := by
      rw [MatrixLinearNs2372.finrankDef_12, show matrixLinearDef_666 (⊥ : Lie g) = ⊥ by simp [submoduleDef_216], bot_inf_eq, finrank_bot]
    have := Submodule.finrank_mono m1
    have := Submodule.finrank_mono log_sum_prod_exists_lem
    have := (sum_eq_lem_1946 N').2.2
    rw [e0, z] at polynomial_rings_eq_lem_4406
    omega

theorem matrix_linear_eq_lem_1136 (k : CoreArithmeticStruct312) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (val_lt_lem_128 : IsTensorLiouvilleMemPred4) (gc : IsComplexAnalyticExistsPred40) : IsDiffOnDiffNormExistsPred := by
  intro g r M c 𝒯 hg T hT
  obtain ⟨𝔯, h_mem_hyp_280⟩ := sum_mem_of_ideal_lem_10 G l (g := g) (r := r)
  have x0 := supp_abs_ne_lem (coreArithmeticDef_2492 g r M c 𝒯 hg) hT
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have IsTensorLiouvilleLePred := polynomial_rings_eq_lem_6862 F.AlgebraicNumbers (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T))
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (polynomialRingsDef_528 F.AlgebraicNumbers (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T))) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  have le := (h_mem_hyp_280 T hT).2.2
  let Y : Lie (g + r) × IsMultiplicativeSpectrumPoint g → Set (ArtinGaloisNs1088 (g + r)) := fun p =>
    {x | ConvexMeasureNs1540 p.1 x ∧ tau_2 x = arithmeticAction p.2.1 (tau_2 T) ∧ co M x c₀ ≠ 0}
  refine (Nat.le_sub_iff_add_le (by omega)).1 (k.val_fld_3522 _ _ _ ((fun p => (fun x i => co M x (j i) / co M x c₀) '' Y p) ''
    {p | ∃ x ∈ Y p, finrankDef_12 (𝔯 ⊓ p.1) x ≤ finrankDef_12 (submoduleDef_14 T) T - sd (tau_2 T)}) IsTensorLiouvilleLePred ((Set.to_countable _).image _) ?_ fun t ht => ?_)
  · rintro _ ⟨p, ⟨x, hx, d⟩, rfl⟩
    obtain ⟨n, s, -⟩ := h_mem_hyp_280 x hx.1.1
    obtain ⟨n', e, -⟩ := (l.val_fld_546 g r 𝔯 x n).2.2.2.1 _ (hx.1.matrix_linear_prop_lem_2132 l)
    obtain ⟨D, Φ, Ξ, h⟩ := l.val_fld_3120 g r _ x n'
    refine ⟨_, d, {w ∈ D | Φ w ∈ Y p}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 (fun a b => h.matrix_linear_eq_lem_6810 a b w hw.1) hw.2.1.1 M _).div
        (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 (fun a b => h.matrix_linear_eq_lem_6810 a b w hw.1) hw.2.1.1 M _) hw.2.2.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h.op.2.2.2.2.ge (e.ge ⟨s y hy.1.1 (hy.2.1.trans hx.2.1.symm), hx.1.artin_galois_iff_lem_678.2 hy.1⟩)
      exact ⟨w, ⟨hw, hy⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw.2, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.val_fld_6430 _ IsTensorLiouvilleLePred).1 _ _ t hj ht
    obtain ⟨x, u, mk, -, hx, par⟩ := gc g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ (fx _ ((le_sup_left : F.AlgebraicNumbers ≤ _) (artin_galois_mem_lem_34 hg.polynomial_rings_prop_lem_952.1))) T hT
    obtain ⟨γ, -, hγ⟩ := hg.base.sep (tau_2 T) hT.2 (tau_2 x) hx.2 (matrix_linear_eq_lem_12252
      (polynomial_rings_eq_lem_1118 ((G.f.val_fld_3636 g M 𝒯 hg.polynomial_rings_prop_lem_952).2.2.2.1 _ hT.2) fx) (par.imp fun s h => ⟨h.1, funext fun i => by
        rw [← matrix_linear_eq_lem_7618 mvpoly_poly_eq_lem_1986 hx, h.2, Pi.smul_apply, Pi.smul_apply, matrix_linear_eq_lem_7618 mvpoly_poly_eq_lem_1986 hT]; rfl⟩))
    have m : x ∈ Y (submoduleDef_14 x, γ) := ⟨((l.val_fld_3830 g r).2.2 x hx).1, hγ, by
      obtain ⟨s, s0, e⟩ := par
      rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)⟩
    have e1 := (val_lt_lem_128 g r σ T x u ⊥ mk fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).1
    have e2 := (G.conj g σ _ _ _ mk.pure).1
    have matrix_linear_eq_lem_9940 := (h_mem_hyp_280 x hx).2.2
    rw [submodule_eq_lem_260, submodule_eq_lem_260] at e1
    exact ⟨_, ⟨_, ⟨x, m, by dsimp only; omega⟩, rfl⟩, x, m, funext fun i => by
      rw [← hσ, map_div₀]; exact mvpoly_poly_iff_lem_160 par _ _⟩

theorem core_arithmetic_eq_lem_13912 (k : CoreArithmeticStruct312) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (mvpolyPolyIdealDef_142 : IsDiffOnDiffNormExistsPred) : IsAbsMemPred40 := by
  intro g r M c 𝒯 hg 𝔥 T a
  obtain ⟨v₀, s₀, IsMatrixSumEqPred2, hw⟩ := (l.val_fld_4914 g r T a.1).1
  obtain ⟨m₁, -, mul⟩ := (l.val_fld_5166 g r T a.1).2.2.2 _ (matrix_linear_mem_lem_1944 l v₀ IsMatrixSumEqPred2)
  have pβ := matrix_linear_mem_lem_1944 l (-v₀) IsMatrixSumEqPred2.neg
  have e := mul _ pβ
  rw [(((l.val_fld_346 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show combinatorics_graph_eq_lem_20 (1 * 1) _ _ = combinatorics_graph_eq_lem_20 1 (0 : MatrixLinearNs2262 g r ℚ) 0 by simp [matrixLinearDef_962],
    ((l.val_fld_346 g r).1 ℚ).2.1, ((G.f.val_fld_4024 _).2.2.1 T).1] at e
  generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.val_fld_3830 g r).2.2 T₁ m₁).1
  obtain ⟨det_eq_lem_342, -, eq, -⟩ := (l.val_fld_4914 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨a0, a1, a2⟩ := ((l.val_fld_4914 g r T₁ m₁).2.1 _ _ _ det_eq_lem_342).1.1 (eq hw ▸ am)
  have up := (matrix_linear_eq_lem_4008 l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, witt_subspace_eq_lem_2858, -⟩ := (l.val_fld_1226 g r).1 T₁ m₁
  rw [← e1, matrix_linear_eq_lem_11750 G l _ IsMatrixSumEqPred2.neg (τ := tau_2 T₁) m₁.2 _ witt_subspace_eq_lem_2858] at e
  have := map_mem_closure (f := fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r =>
      IsConvexMeasureExistsPred2 p.1 (p.2.1 + submoduleMatrixMatrixDef_2 (-v₀)) (p.2.2 + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (-s₀) + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (-v₀)) p.2.1)))
    (t := {T' ∈ submoduleAbsDef 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.AlgebraicNumbers}) (x := (tau_2 T₁, polynomial_rings_eq_lem_2610 T₁, matrixLinearDef_1370 T₁))
    (s := {x ∈ IsAbsExistsPred6 (tensorLiouvilleDef_20 (submoduleDef_14 T₁)) | CombinatoricsGraphNs366 x} ×ˢ (submoduleMatrixMatrixDef_2 '' submoduleAbsDef_2 (submoduleDef_14 T₁)) ×ˢ {s ∈ submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_192 (submoduleDef_14 T₁)) | ∀ i j, s i j ∈ IsPolynomialRingsLePred180})
    ((l.val_fld_1226 g r).2.2.2.2.2.1.comp (f := fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => (_, _, _))
      (continuous_fst.prodMk (Continuous.prodMk (by fun_prop)
        (continuous_snd.snd.add (Continuous.matrix_map (by unfold matrixLinearDef_962; fun_prop) continuous_ofReal))))) ?_ ?_
  · rwa [← e] at this
  · rw [closure_prod_eq, closure_prod_eq]
    refine ⟨G.f.val_fld_824 g _ _ a0, polynomial_rings_mem_of_cont_submodule_lem (Z := submoduleMatrixMatrixDef_2 '' submoduleAbsDef_2 (submoduleDef_14 T₁)) Rat.denseRange_cast ⟨0, zero_mem _, by ext; simp [submoduleMatrixMatrixDef_2]⟩ ?_ ?_ a1,
      polynomial_rings_mem_of_cont_submodule_lem (Z := {s ∈ submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_192 (submoduleDef_14 T₁)) | ∀ i j, s i j ∈ IsPolynomialRingsLePred180}) log_ne_zero_lem_18 ⟨zero_mem _, fun i j => by simpa using polynomial_rings_mem_lem_432 0⟩
        (fun x h y h' => ⟨add_mem h.1 h'.1, fun i j => polynomial_rings_mem_lem_398 (h.2 i j) (h'.2 i j)⟩) ?_ a2⟩
    · rintro _ ⟨x, h, rfl⟩ _ ⟨y, h', rfl⟩
      exact ⟨x + y, add_mem h h', by ext; simp [submoduleMatrixMatrixDef_2]⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨y, h, rfl⟩
      exact ⟨q • y, Submodule.smul_mem _ q h, by ext; simp [submoduleMatrixMatrixDef_2]⟩
    · rintro z hz _ ⟨y, h, rfl⟩
      exact ⟨Submodule.smul_mem _ z (Submodule.subset_span ⟨y, h, rfl⟩), fun i j =>
        show z * (y i j : ℂ) ∈ IsPolynomialRingsLePred180 from mul_comm (y i j : ℂ) z ▸ polynomial_rings_mem_lem_110 _ hz⟩
  rintro ⟨τ, _, s⟩ ⟨⟨hτ, cm⟩, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, hs, matrix_linear_eq_lem_13958⟩
  dsimp only at hτ cm hs matrix_linear_eq_lem_13958 ⊢
  have combinatoricsGraphDef_494 := submodule_abs_eq_lem_4 det_eq_lem_342.2.1 hs
  obtain ⟨m₂, -, e2, matrix_linear_eq_lem_9940, -⟩ := (l.val_fld_1226 g r).2.1 τ cm.1 (submoduleMatrixMatrixDef_2 v) s combinatoricsGraphDef_494
  constructor
  · rw [← matrix_linear_eq_lem_11750 G l _ IsMatrixSumEqPred2.neg cm.1 _ combinatoricsGraphDef_494]
    refine a.artin_galois_iff_lem_678.2 ((up _ (eq hw ▸ ((l.val_fld_4914 g r _ m₂).2.1 _ _ _ det_eq_lem_342).1.2 ?_)).up (a.matrix_linear_le_lem_1848 l) a.2.1)
    rw [matrix_linear_mem_lem_1160, e2, matrix_linear_eq_lem_9940]
    exact ⟨(((G.f.val_fld_6634 g _).2.1 _ a0).2.2.2.1 τ).1 hτ, Submodule.subset_span ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, hs⟩
  obtain ⟨m₃, -, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, -⟩ := (l.val_fld_1226 g r).2.1 τ cm.1 0 0 isSymm_zero
  have core_arithmetic_prop_of_abs_lem_10 := ((G.f.val_fld_4196 g).2.2.2.2 τ cm.1).1
  have t0 : CoreArithmeticNs1322 (MatrixLinearNs2372.submoduleDef_14 τ) (⊥ : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) ⊥ := ⟨core_arithmetic_prop_of_abs_lem_10.2.1, by simp, by simp, by simp [matrixLinearDef_962]⟩
  obtain ⟨mem, linear_recurrence_eq_lem_96, f1, f2⟩ := (l.val_fld_388 g r).2.2.2 true _ _ _ t0
  have a3 := ((l.val_fld_4914 g r _ m₃).2.1 _ _ _ t0).1.2 (by rw [matrix_linear_mem_lem_1160, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]; exact ⟨core_arithmetic_prop_of_abs_lem_10, zero_mem _, zero_mem _⟩)
  have d := (((l.val_fld_4914 g r _ m₃).2.2.1 _ a3.2.1 (LieSubalgebra.le_normalizer _
    ((mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2 (a3.matrix_linear_prop_lem_2132 l)).2.2
  rw [linear_recurrence_eq_lem_96, f1, f2, matrix_linear_mem_lem_1160, finrank_bot, finrank_bot, show MatrixLinearNs2372.finrankDef_12 (MatrixLinearNs2372.submoduleDef_14 τ) τ = 0 from (G.f.val_fld_3580 g).2 τ cm] at d
  have d1 := finrank_submodule_le_lem_6 (a3.matrix_linear_le_lem_1848 l) (IsConvexMeasureExistsPred2 τ 0 0)
  have d2 := (matrix_linear_eq_lem_4008 l (matrix_linear_mem_lem_1944 l v isSymm_zero) m₃).1
  rw [matrix_linear_eq_lem_11750 G l _ isSymm_zero cm.1 _ isSymm_zero, zero_add, show 0 + matrixMatrixDef_14 _ = 0 by simp [matrixLinearDef_962, matrixMatrixDef_14, submoduleMatrixMatrixDef_2]] at d2
  have m₄ := ((l.val_fld_1226 g r).2.1 τ cm.1 (submoduleMatrixMatrixDef_2 v) 0 isSymm_zero).1
  have d3 := (matrix_linear_eq_lem_4008 l pβ m₄).1
  have h_eq_hyp_8108 := ((l.val_fld_5166 g r _ m₄).2.2.2 _ pβ).1
  rw [matrix_linear_eq_lem_11750 G l _ IsMatrixSumEqPred2.neg cm.1 _ isSymm_zero, zero_add] at d3 h_eq_hyp_8108
  have core_arithmetic_le_lem_3474 := mvpolyPolyIdealDef_142 g r M c 𝒯 hg _ h_eq_hyp_8108
  rw [matrix_linear_mem_lem_1160, show polynomialRingsDef_528 F.AlgebraicNumbers (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) = F.AlgebraicNumbers from sup_eq_left.2 (Subfield.closure_le.2 (by
    rintro _ ⟨c₀, c, rfl⟩; exact (G.f.val_fld_5190 g M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4).2 τ cm c₀ c))] at core_arithmetic_le_lem_3474
  have hc : ∀ o, ex (complex_analytic_eq_lem_4 s o) ∈ F.AlgebraicNumbers := fun o => by
    have := polynomial_rings_mem_lem_110 2⁻¹ (sum_mem_lem_1468 .univ fun i => polynomial_rings_mem_lem_110 (suppCoeffDef o i) (sum_mem_lem_1468 .univ fun j => polynomial_rings_mem_lem_110 (suppCoeffDef o j) (matrix_linear_eq_lem_13958 i j)))
    convert this using 1
    simp only [IsPolynomialRingsLePred180, Set.mem_setOf_eq, complex_analytic_eq_lem_4, dotProduct, mulVec, div_eq_inv_mul, mul_comm (s _ _)]
    simp
  intro c₀ i
  rw [convex_measure_eq_lem_7214, (matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 h_eq_hyp_8108 combinatoricsGraphDef_494).2, (matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 h_eq_hyp_8108 combinatoricsGraphDef_494).2, mul_div_mul_comm]
  exact mul_mem (div_mem (hc _) (hc _)) ((artin_galois_iff_lem_814 k.hRK (supp_abs_ne_lem (coreArithmeticDef_2492 g r M c 𝒯 hg) h_eq_hyp_8108)).1 (by omega) _ _)

end OptimalSubvarieties.C
