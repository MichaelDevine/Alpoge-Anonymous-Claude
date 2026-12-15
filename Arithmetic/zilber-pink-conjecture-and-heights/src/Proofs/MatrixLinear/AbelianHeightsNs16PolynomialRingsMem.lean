import Proofs.PolynomialRings.AbelianHeightsNs16PolynomialRingsEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AbelianHeightsNs16
open Matrix Complex Set Filter Topology MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 AbelianHeightsNs314)
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 CombinatoricsGraphNs30)
variable {D : PolynomialRingsNs280} {Λ Γ : Subgroup (matrixLinearDef_768 D.n)} {W : Set (IsPolynomialRingsEqPred490 D.n ℝ)}

theorem polynomial_rings_mem_lem_546 {n : ℕ} (Γ : Subgroup (matrixLinearDef_768 n)) (W : Set (IsPolynomialRingsEqPred490 n ℝ)) : W ⊆ abelian_heights_le_lem_94 Γ W := fun x u =>
  ⟨1, one_mem _, x, u, (core_arithmetic_eq_lem_248 x).symm⟩
theorem matrix_linear_eq_lem_8302 (le : Λ ≤ Γ) (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : abelian_heights_le_lem_94 Γ (abelian_heights_le_lem_94 Λ W) = abelian_heights_le_lem_94 Γ W :=
  Subset.antisymm (fun _ ⟨γ, u, _, ⟨δ, v, x, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u (le v), x, w, by rw [core_arithmetic_eq_lem_24950, ← e, e']⟩)
    fun _ ⟨γ, u, x, w, e⟩ => ⟨γ, u, x, polynomial_rings_mem_lem_546 _ _ w, e⟩

theorem polynomial_rings_eq_lem_4332 : IsComplexAnalyticEqPred42 := fun lv core_arithmetic_le_lem_6338 nu mvpolyPolyIdealDef_138 cn D M κ _ θ 𝒯 m0 abelian_heights_eq_lem_2914 B Λ U y f N => by
  have le : Λ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv (f.1 u))
  obtain ⟨s, c, sp⟩ := mvpolyPolyIdealDef_138 D Λ le
  have K := (nu D).2 Λ le
  refine ⟨(c _).2 ⟨linear_recurrence_iff_lem_94.2 ⟨fun _ ⟨γ, g, x, v, e⟩ => e ▸ polynomial_rings_mem_lem_578 lv (le g) v.1, fun q hq n => by_contra fun z => n ?_⟩,
    matrix_linear_eq_lem_8302 le_rfl _⟩, ⟨y, polynomial_rings_mem_lem_546 _ _ (matrix_linear_mem_lem_1500 N)⟩, fun Y Z y' z' u => ?_⟩
  · have := f.2
    obtain ⟨k, w⟩ := B.full
    obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := sp q hq ((range fun a : D.core_arithmetic_eq_of_matrix_lem_476 M ⧸ Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M) => arithmeticAction a.out⁻¹.1 q) ∩
      {t | q ∉ abelian_heights_le_lem_94 Λ {t}}) (fun _ ⟨⟨a, e⟩, _⟩ => e ▸ polynomial_rings_mem_lem_578 lv a.out⁻¹.2 hq) ((finite_range _).inter_of_left _)
      fun ⟨γ, a, t, v, e⟩ => v.2 ⟨γ, a, t, rfl, e⟩
    obtain ⟨j, -, l, -⟩ := id g1
    have matrix_linear_le_lem_562 := (finrankDef_12 D).pow_mem (s g1) k
    obtain ⟨r, abelianHeightsDef_526, x, hx, e⟩ := cn D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 B k j Λ U y _ matrix_linear_le_lem_562 w f (matrix_linear_eq_lem_7852 l k) N
      (Sum.elim (θ q) fun _ => (g ^ k) q) (fun R hR => by_contra fun ne => z ⟨_, mvpoly_poly_mem_lem_102
        (θ := fun x => Sum.elim (θ x) fun _ : Unit => (g ^ k) x) (Sum.rec B.artin_galois_prop_lem_1672 fun _ => matrix_linear_le_lem_562) R, ne,
        fun _ ⟨γ, a, t, v, e⟩ => hR _ ⟨_, pow_ne_zero k (K.mvpoly_poly_matrix_exists_lem_12 ⟨γ, a⟩ v.1), t, v,
          e ▸ polynomial_rings_eq_lem_5048 w f.1 (matrix_linear_eq_lem_7852 l k) a v.1⟩⟩) (B.model.ne q hq) (B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 q hq)
    have artin_galois_eq_lem_10278 : g x ≠ 0 := fun v => pow_ne_zero k g2 ((e (.inr ())).trans (by simp [v, w.1.ne']))
    obtain ⟨γ, a, rfl⟩ := (B.sep x hx.1 q hq).1 ⟨r, abelianHeightsDef_526, funext fun i => by simpa using e (.inl i)⟩
    obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M)) ⟨γ, a⟩
    have i : ρ.1.1⁻¹ ∈ Λ := Λ.inv_mem ρ.2
    by_contra n
    refine mul_ne_zero (pow_ne_zero j (K.mvpoly_poly_matrix_exists_lem_12 ⟨_, i⟩ hx.1)) artin_galois_eq_lem_10278 ((l _ i x hx.1).symm.trans (coreArithmeticDef_2204 _ ⟨⟨(⟨γ, a⟩ : D.core_arithmetic_eq_of_matrix_lem_476 M), ?_⟩,
      fun ⟨δ, d, _, rfl, e⟩ => n ⟨_, mul_mem d i, x, hx, e.trans (core_arithmetic_eq_lem_24950 _ _ x).symm⟩⟩))
    simp only [hρ, _root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]
  · have k : ∀ Y, MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Λ) Y → ¬ abelian_heights_le_lem_94 Λ (D.submoduleAbsDef U y) ⊆ Y → ∃ f, D.ComplexAnalyticNs154 f ∧
        (∃ x ∈ D.submoduleAbsDef U y, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y a n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, linear_recurrence_eq_lem_228⟩ := (linear_recurrence_iff_lem_94.1 a).2 x t.1 fun b => n (artin_galois_eq_lem_3646.1 ((c Y).1 a).2 γ v x b)
      exact ⟨f, f1.1, ⟨x, t, f2⟩, linear_recurrence_eq_lem_228⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, linear_recurrence_eq_lem_228⟩ := k Y y' fun c => n (.inl c)
    obtain ⟨f', h_log_le_hyp_674, ⟨x', t', h_log_le_hyp_206⟩, h_log_le_hyp_36⟩ := k Z z' fun c => n (.inr c)
    exact ((core_arithmetic_le_lem_6338 D U y N).2.2.2.2.2.2.2.1 f f' f1 h_log_le_hyp_674 fun x v => mul_eq_zero.2
      ((u (polynomial_rings_mem_lem_546 _ _ v)).imp (linear_recurrence_eq_lem_228 _) (h_log_le_hyp_36 _))).elim (fun v => f2 (v x t)) fun v => h_log_le_hyp_206 (v x' t')

theorem submodule_iff_lem_198 {a b : ℕ} {U : MatrixLinearNs1520 a} {V : Submodule ℝ (IsPolynomialRingsEqPred490 b ℝ)} (A : Matrix (Fin b) (Fin a) ℝ) (h : ∀ x ∈ U, A *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ V)
    {y} (u : y ∈ matrixLinearDef_666 U) : A *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap A.mulVecLin)).2 (forall_mem_image.2 h) u
theorem matrix_linear_exists_lem_634 {U y} (h : D.ConvexMeasureNs1540 U y) : D.ArtinGaloisNs1668 U y ∧ IsAbsExistsPred6 D.L D.y₀ U = D.submoduleAbsDef U y :=
  ⟨L.abelian_heights_eq_lem_404 h, Set.ext fun _ => and_congr_right fun _ => ((matrixLinearDef_666 U).sub_mem_iff_left h.2.2).symm⟩
theorem matrix_linear_exists_lem_714 (lv : F.CanonicalHeights) {γ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) {U} (h : D.Sub U) :
    ∃ U', D.Sub U' ∧ arithmeticAction γ '' IsAbsExistsPred6 D.L D.y₀ U = IsAbsExistsPred6 D.L D.y₀ U' := by
  have e : submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ γ) = artinGaloisDef_1108 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ matrixLinearDef_666 (U.map (artinGaloisDef_1108 ℚ γ).mulVecLin) ↔ ∃ y ∈ matrixLinearDef_666 U, arithmeticAction γ y = x := fun x => by
    rw [L.submodule_mem_lem_98, e]
    rfl
  refine ⟨U.map (artinGaloisDef_1108 ℚ γ).mulVecLin, ?_, Subset.antisymm (forall_mem_image.2 fun y u =>
    ⟨polynomial_rings_mem_lem_578 lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_11240 (polynomial_rings_eq_lem_90 lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (matrix_linear_eq_lem_4446 γ y)).mp (polynomial_rings_mem_lem_578 lv (inv_mem g) u.1), v⟩, rfl⟩
theorem matrix_linear_eq_lem_14052 {γ} (n : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) :
    arithmeticAction γ '' abelian_heights_le_lem_94 Λ W = abelian_heights_le_lem_94 Λ (arithmeticAction γ '' W) := Subset.antisymm (by
  rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
  exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]⟩) (by
  rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, inv_inv]; exact matrix_linear_eq_lem_4446 γ⁻¹ _⟩)
theorem complex_analytic_prop_lem_118 (le : Λ ≤ Γ) (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : WittSubspaceNs904 D.L D.y₀ Γ S ↔ ∃ S', WittSubspaceNs904 D.L D.y₀ Λ S' ∧ S = abelian_heights_le_lem_94 Γ S' :=
  ⟨fun ⟨U, a, b, e⟩ => ⟨_, ⟨U, a, b, rfl⟩, e.trans (matrix_linear_eq_lem_8302 le _).symm⟩,
    fun ⟨_, ⟨U, a, b, e⟩, e'⟩ => ⟨U, a, b, (e'.trans (congrArg _ e)).trans (matrix_linear_eq_lem_8302 le _)⟩⟩

theorem matrix_linear_le_lem_1054 (G : Subgroup (matrixLinearDef_768 D.n)) (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : MatrixLinearNs2372.F.IsAbsExistsPred10 (fun γ : G => arithmeticAction γ.1) ⊤ W = abelian_heights_le_lem_94 G W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, u⟩ => ⟨γ.1, γ.2, u⟩, fun ⟨γ, g, u⟩ => ⟨⟨γ, g⟩, trivial, u⟩⟩
structure ArtinGaloisNs206 (D : PolynomialRingsNs280) {κ : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (Γ Λ : Subgroup (matrixLinearDef_768 D.n)) : Prop where
  g1 : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1
  core_arithmetic_le_lem_1308 : D.core_arithmetic_eq_of_matrix_lem_476 3 ≤ D.core_arithmetic_eq_of_matrix_lem_476 1
  le : Λ ≤ Γ
  core_arithmetic_eq_lem_11026 : Λ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3
  nm : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
  c : CombinatoricsGraphNs30 (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => arithmeticAction γ.1) (Λ.subgroupOf _) D.X (matrixMatrixDef_114 D Λ) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ)
  c' : CombinatoricsGraphNs30 (fun γ : Γ => arithmeticAction γ.1) (Λ.subgroupOf _) D.X (matrixMatrixDef_114 D Λ) (matrixMatrixDef_114 D Γ)
  n0 : MatrixLinearNs2372.F.ArtinGaloisStruct628 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ)
  n : MatrixLinearNs2372.F.ArtinGaloisStruct628 D.X (matrixMatrixDef_114 D Λ)
  gen : CoreArithmeticNs192.PolynomialRingsNs1144.GeneralPosition D.X (matrixMatrixDef_114 D Λ)
  sp : ∀ U y, D.ArtinGaloisNs1668 U y → MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Λ) (abelian_heights_le_lem_94 Λ (D.submoduleAbsDef U y))
  e : Closed2 D.L D.y₀ Γ = MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Γ)
theorem matrix_linear_eq_lem_7804 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (lv : F.CanonicalHeights) (matrixDef_896 : MvpolyPolyCoeffStruct26) (primeDef_258 : IsMatrixLinearLtPred70) (ho : IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (polynomial_rings_iff_lem_218 : MvpolyPolyCoeffStruct60)
    (sp : IsPolynomialRingsExistsPred454) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) :
    ∃ Λ, ArtinGaloisNs206 D θ Γ Λ := by
  obtain ⟨g1, Λ, le, f1, linear_recurrence_eq_lem_228, nm⟩ := (primeDef_258 D).2 Γ ar
  have core_arithmetic_le_lem_1308 := ((primeDef_258 D).1 3 three_pos).1
  have cl := (mvpolyPolyIdealDef_138 D Λ f1.1).2.1
  have up : ∀ {G}, Λ ≤ G → ∀ W, MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W ∧ abelian_heights_le_lem_94 G W = W ↔
      MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Λ) W ∧ MatrixLinearNs2372.F.IsAbsExistsPred10 (fun γ : G => arithmeticAction γ.1) ⊤ W = W := fun {G} l W => by
    rw [matrix_linear_le_lem_1054]
    exact and_congr_left fun e => ((cl W).trans (and_iff_left (artin_galois_eq_lem_3646.2 fun γ u => artin_galois_eq_lem_3646.1 e γ (l u)))).symm
  have IsNormLePred22 : ∀ {G 𝓕}, G ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 → Λ ≤ G → (∀ W, MatrixLinearNs2372.F.Closed2 D.X 𝓕 W ↔ MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W ∧ abelian_heights_le_lem_94 G W = W) →
      CombinatoricsGraphNs30 (fun γ : G => arithmeticAction γ.1) (Λ.subgroupOf G) D.X (matrixMatrixDef_114 D Λ) 𝓕 := fun {G 𝓕} a l e =>
    ⟨fun x u => ⟨core_arithmetic_eq_lem_248 x, fun γ _ => ⟨polynomial_rings_mem_lem_578 lv (a γ.2) u, fun δ _ => core_arithmetic_eq_lem_24950 _ _ x⟩⟩,
      ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩,
      linear_recurrence_iff_lem_94.2 ⟨empty_subset _, fun _ _ _ => ⟨_, norm_mem_lem_18 1, one_ne_zero, nofun⟩⟩, fun Y Z y z =>
      linear_recurrence_iff_lem_94.2 ⟨union_subset (linear_recurrence_iff_lem_94.1 y).1 (linear_recurrence_iff_lem_94.1 z).1, fun x u n =>
        let ⟨_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, matrix_linear_eq_lem_12938⟩ := (linear_recurrence_iff_lem_94.1 z).2 x u fun v => n (.inr v)
        ⟨_, coeff_mem_lem_128 mvpoly_poly_eq_lem_1986 c1, mul_ne_zero polynomial_rings_eq_lem_4406 c2, fun σ v => mul_eq_zero.2 (v.imp (polynomial_rings_eq_lem_3516 σ) (matrix_linear_eq_lem_12938 σ))⟩⟩, fun W h γ => by
      obtain ⟨h1, h2⟩ := linear_recurrence_iff_lem_94.1 ((cl W).1 h).1
      refine (cl _).2 ⟨linear_recurrence_iff_lem_94.2 ⟨forall_mem_image.2 fun x u => polynomial_rings_mem_lem_578 lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (matrix_linear_eq_lem_14052 nm (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h2 _ (polynomial_rings_mem_lem_578 lv (a γ⁻¹.2) u) fun v => n ⟨_, v, matrix_linear_eq_lem_4446 γ.1⁻¹ x⟩
      exact ⟨_, matrix_linear_mem_lem_348 ho (polynomial_rings_eq_lem_90 lv (a γ⁻¹.2)) mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, forall_mem_image.2 fun y v =>
        (congrArg f (matrix_linear_eq_lem_4446 γ.1 y)).trans (polynomial_rings_eq_lem_3516 y v)⟩,
      fun W h s u => artin_galois_eq_lem_3646.1 ((cl W).1 h).2 s.1 u, fun W => (e W).trans (up l W)⟩
  have c := IsNormLePred22 core_arithmetic_le_lem_1308 linear_recurrence_eq_lem_228.1 (matrixDef_896 D 3 _ θ 𝒯 three_pos dvd_rfl B)
  have n0 := (tensorKronecker _ _ _ θ 𝒯 B.model).1
  have n := c.polynomial_rings_prop_lem_686 n0.wf n0.bdd
  exact ⟨Λ, g1, core_arithmetic_le_lem_1308, le, linear_recurrence_eq_lem_228.1, nm, c, IsNormLePred22 g1 le (mvpolyPolyIdealDef_138 D Γ g1).2.1, n0, n, c.gen n1 n (CoreArithmeticNs192.PolynomialRingsNs1144.polynomial_rings_prop_lem_1614 p2 B.model),
    fun U y => sp D 3 _ θ 𝒯 three_pos dvd_rfl B Λ U y linear_recurrence_eq_lem_228, funext fun W => propext (polynomial_rings_iff_lem_218 D Γ g1 W)⟩

theorem matrix_linear_le_lem_32 : IsComplexAnalyticEqPred10 := fun n1 polynomial_rings_not_lem_24 artin_galois_le_lem_2710 tensorKronecker p2 lv core_arithmetic_le_lem_6338 _ al matrixDef_896 primeDef_258 ho mvpolyPolyIdealDef_138 polynomial_rings_iff_lem_218 sp => by
  suffices h : ∀ (D : PolynomialRingsNs280) r (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) 𝒯 Γ, D.Base 3 θ 𝒯 → SchemesCurvesGaloisNs D.L D.y₀ Γ → WellDefined D.L D.y₀ Γ ∧
      (MatrixLinearNs2372.F.IsAbsEqPred30 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) D.PolynomialRingsNs272 → (∀ V, Subvariety D.L D.y₀ Γ V → {W | Optimal D.L D.y₀ Γ V W}.Finite) ∧
        AtypFinite D.L D.y₀ Γ) from
    ⟨fun b n L J Γ m a => let ⟨r, θ, 𝒯, B⟩ := b ⟨n, L, J, m⟩ 3 three_pos dvd_rfl; (h _ r θ 𝒯 Γ B a).1,
      fun b n L J Γ m a => let ⟨r, θ, 𝒯, B, o⟩ := b ⟨n, L, J, m⟩; (h _ r θ 𝒯 Γ B a).imp_right fun u => u o⟩
  intro D r θ 𝒯 Γ B ar
  obtain ⟨Λ, g1, core_arithmetic_le_lem_1308, le, core_arithmetic_eq_lem_11026, nm, c, c', n0, n, gen, sp, e⟩ := matrix_linear_eq_lem_7804 n1 tensorKronecker p2 lv matrixDef_896 primeDef_258 ho mvpolyPolyIdealDef_138 polynomial_rings_iff_lem_218 sp B ar
  have mv : ∀ S, WittSubspaceNs904 D.L D.y₀ Λ S → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, WittSubspaceNs904 D.L D.y₀ Λ (arithmeticAction γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := matrix_linear_exists_lem_714 lv g a
    exact ⟨U', a', e ▸ b.image _, (matrix_linear_eq_lem_14052 nm g _).trans (congrArg _ e)⟩
  have nb : ∀ p ∈ D.X, D.ArtinGaloisNs1668 ⊥ p := fun p u => ⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl,
    fun x v => by
      rw [(Submodule.mem_bot ℚ).1 v, show matrix_linear_prop_of_prime_lem_26 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
      exact zero_mem _⟩
  have : Countable (MatrixLinearNs1520 D.n) := Function.Surjective.countable
    (f := fun s : Finset (IsPolynomialRingsEqPred490 D.n ℚ) => Submodule.span ℚ (s : Set (IsPolynomialRingsEqPred490 D.n ℚ))) fun U => IsNoetherian.noetherian U
  have witt_subspace_eq_lem_2272 : MatrixLinearNs2372.F.IsAbsExistsPred300 D.X (matrixMatrixDef_114 D Λ) (WittSubspaceNs904 D.L D.y₀ Λ) := CoreArithmeticNs192.PolynomialRingsNs1144.submodule_lt_lem gen
    ((countable_range fun U => abelian_heights_le_lem_94 Λ (IsAbsExistsPred6 D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
      obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_exists_lem_634 ⟨b.1, a, b.2⟩
      rw [linear_recurrence_eq_lem_500]
      exact sp U x linear_recurrence_eq_lem_486) fun p u => by
      obtain ⟨-, a, b⟩ := (core_arithmetic_le_lem_6338 D ⊥ p (nb p u)).2.2.2.2.1
      refine ⟨abelian_heights_le_lem_94 Λ (IsAbsExistsPred6 D.L D.y₀ (D.submoduleDef_14 p)), ⟨⟨_, a, ⟨p, u, b⟩, rfl⟩, polynomial_rings_mem_lem_546 _ _ ⟨u, b⟩⟩, ?_⟩
      rintro _ ⟨⟨U, a, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨U', a', e'⟩ := matrix_linear_exists_lem_714 lv (g1 (le v)) a
      obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono
        (show D.submoduleDef_14 p ≤ U' from sInf_le ⟨a', (e'.le ⟨x, t, e.symm⟩).2⟩)) t'.2⟩
      exact ⟨δ * γ, mul_mem v' v, z, w, (core_arithmetic_eq_lem_24950 _ _ z).symm⟩
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := artin_galois_le_lem_2710 _ _ (fun γ : Γ => arithmeticAction γ.1) ⊤ D.X (matrixMatrixDef_114 D Λ) (matrixMatrixDef_114 D Γ) _ (WittSubspaceNs904 D.L D.y₀ Γ) n c'.act c'.polynomial_rings_eq_lem_4466
    c'.cl (fun S h γ _ => mv S h _ (g1 γ.2)) (fun S => by simpa only [matrix_linear_le_lem_1054] using complex_analytic_prop_lem_118 le S) witt_subspace_eq_lem_2272
  have op := fun o => polynomial_rings_eq_lem_2634 (c.opt n1 n (fun S h γ _ => mv S h _ (core_arithmetic_le_lem_1308 γ.2)) (fun S => by simpa only [matrix_linear_le_lem_1054] using complex_analytic_prop_lem_118 core_arithmetic_eq_lem_11026 S) witt_subspace_eq_lem_2272 o)
  unfold WellDefined AtypFinite Atypical Optimal defect dim chains_2 Subvariety
  rw [e]
  refine ⟨⟨fun y u => ?_, core_arithmetic_exists_lem_1208.1, ?_, core_arithmetic_exists_lem_1208.2⟩, fun o => ⟨op o, polynomial_rings_not_lem_24 _ _ _ _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_1208 (op o)⟩⟩
  · have := core_arithmetic_exists_lem_182 _ (sp ⊥ y (nb y u))
    rw [matrix_linear_le_lem_1054, matrix_linear_eq_lem_8302 le, show abelian_heights_le_lem_94 Γ (D.submoduleAbsDef ⊥ y) = {x | ∃ γ ∈ Γ, x = arithmeticAction γ y} from Set.ext fun _ =>
      ⟨fun ⟨γ, g, x, v, w⟩ => ⟨γ, g, sub_eq_zero.1 ((one_mulVec _).symm.trans (submodule_iff_lem_198 (V := ⊥) 1 (fun _ t => by
        rw [(Submodule.mem_bot ℚ).1 t, one_mulVec]; exact funext fun _ => Rat.cast_zero) v.2)) ▸ w⟩,
        fun ⟨γ, g, w⟩ => ⟨γ, g, y, matrix_linear_mem_lem_1500 (nb y u), w⟩⟩] at this
    exact this
  · have t : matrixLinearDef_666 (⊤ : MatrixLinearNs1520 D.n) = ⊤ := eq_top_iff.2 ((Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_mono
      (range_subset_iff.2 fun i => ⟨Pi.single i 1, trivial, funext fun j => by
        simp [matrix_linear_prop_of_prime_lem_26, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)))
    obtain ⟨a, b⟩ := al D 3 _ θ 𝒯 three_pos dvd_rfl B ⊤ _ ⟨ArtinGaloisStruct12 D, fun _ _ _ _ => trivial, fun _ _ => t.ge trivial⟩
    rw [show D.submoduleAbsDef ⊤ D.y₀ = D.X from sep_eq_self_iff_mem_true.2 fun _ _ => t.ge trivial,
      artin_galois_eq_lem_3646.2 fun γ g x => polynomial_rings_mem_lem_578 lv g] at a b
    have := ((n1 _ _ _ n0).2.2.2.2 _ a).1
    rw [b, PolynomialRingsNs280.finrankDef_12, t, top_inf_eq, CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_eq_lem_6090 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_18 c.act subset_rfl), ← matrix_linear_ne_zero_lem_334] at this
    exact this

end PureShimura.AbelianHeightsNs16
