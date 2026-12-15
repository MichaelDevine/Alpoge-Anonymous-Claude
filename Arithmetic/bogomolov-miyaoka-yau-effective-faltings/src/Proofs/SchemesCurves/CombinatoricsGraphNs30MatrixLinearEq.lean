import Proofs.MatrixLinear.CoreArithmeticNs2522CoreArithmeticNs2934
import Proofs.MatrixLinear.CoreArithmeticNs2522MvpolyPolyEq
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExistsPart5
import Proofs.MatrixLinear.CoreArithmeticNs2522SchemesCurvesExistsPart2

section

open ExplicitBounds.AbelianVariety ExplicitBounds.WittSubspaceNs492 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CombinatoricsGraphNs30

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : CombinatoricsGraphNs30 g k C Γ)

private theorem matrix_linear_eq_lem_3130 {F : MatrixStruct42 (Fin g) → ℂ} (h : X.CoreArithmeticNs218 F) :
    MatrixLinearNs1424 X.Ω (X.map.comp (IsSchemesCurvesIffPred g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, convex_measure_exists_lem_240⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, matrix_linear_eq_lem_13950, matrix_linear_eq_lem_10492,
      smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (convex_measure_exists_lem_240 _ hl) (16 • a), complex_analytic_prop_lem_48, complex_analytic_prop_lem_48, smul_add,
    matrix_linear_eq_lem_13300, matrix_linear_eq_lem_7806]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure MatrixLinearNs1238 (Y : PolynomialRingsNs1366 g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (wittSubspaceDef_998 a) = 0
  prop_fld_1796 : ∀ σ (a a' : WittSubspaceStruct296 (Fin g)), Y.action σ a = a' ↔
    X.action σ (X.map (wittSubspaceDef_998 a)) = X.map (wittSubspaceDef_998 a')

theorem matrix_linear_exists_lem_1302 {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, wittSubspaceDef_998 a = x :=
  schemes_curves_exists_lem_90 n₀ (schemes_curves_iff_lem_120.2 (X.integral _ h))

theorem convex_measure_exists_lem_198 : ∃ Y, X.MatrixLinearNs1238 Y := by
  let π := X.map.comp (IsSchemesCurvesIffPred g)
  have up (l) (hl : l ∈ submoduleMatrixPrimeDef (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := complex_analytic_iff_lem_10.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) :
    ∃ n : ℕ, n ≠ 0 ∧ X.map (n • wittSubspaceDef_998 a) = 0 ∧ X.map (n • wittSubspaceDef_998 b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := complex_analytic_ne_zero_lem_14 a
    obtain ⟨n, n₀, hn⟩ := complex_analytic_ne_zero_lem_14 b
    have e {c} {m : ℕ} (h : m • c ∈ submoduleMatrixPrimeDef (Fin g)) :
      X.map ((k * m) • wittSubspaceDef_998 c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], core_arithmetic_eq_zero_lem_350 (e hm) (dvd_mul_right _ _),
      core_arithmetic_eq_zero_lem_350 (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.matrix_linear_exists_lem_1302 n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ :=
    AbelianHeightsNs338.schemes_curves_eq_lem_2436 ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action)
    (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : WittSubspaceStruct296 (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have core_arithmetic_exists_lem_1016 {σ n a a'} (h : ConvexMeasureNs1152 (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • wittSubspaceDef_998 a)) = X.map ((n : ℝ)⁻¹ • wittSubspaceDef_998 a') := by
    simpa [π, IsSchemesCurvesIffPred, core_arithmetic_lt_lem_550] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.absDef_314, X.ne_zero, fun a h =>
    complex_analytic_iff_lem_10.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := core_arithmetic_exists_lem_1016 h
    replace h' := core_arithmetic_exists_lem_1016 h'
    rw [← core_arithmetic_exists_lem_126 n₀ (wittSubspaceDef_998 a), ← mul_smul] at ha
    rw [← core_arithmetic_exists_lem_126 n₀ (wittSubspaceDef_998 b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← core_arithmetic_eq_lem_8998,
      ← core_arithmetic_eq_lem_8998, ← core_arithmetic_exists_lem_126 n₀ (wittSubspaceDef_998 a),
      ← core_arithmetic_exists_lem_126 n₀ (wittSubspaceDef_998 b), ← core_arithmetic_exists_lem_126 n₀ (wittSubspaceDef_998 a'),
        ← core_arithmetic_exists_lem_126 n₀ (wittSubspaceDef_998 b')]
    generalize (_ : ℝ) • wittSubspaceDef_998 a = x, (_ : ℝ) • wittSubspaceDef_998 b = y,
      (_ : ℝ) • wittSubspaceDef_998 a' = x', (_ : ℝ) • wittSubspaceDef_998 b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) :
      X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := CombinatoricsGraphNs30.core_arithmetic_exists_lem_1272 (show X.map (U x - x') = 0 by
      rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((core_arithmetic_iff_lem_664 (hU y hb).1 _).2 hb)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := CombinatoricsGraphNs30.core_arithmetic_exists_lem_1272 ((core_arithmetic_iff_lem_664 h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, core_arithmetic_eq_lem_16490] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, core_arithmetic_eq_lem_17964, matrix_linear_eq_lem_13300,
      matrix_linear_eq_lem_7806] at e hu core_arithmetic_eq_lem_15176 ⊢
    refine ((congrArg (fun t => σ.1 (wittSubspaceDef_304 t)) (by
      push_cast; ring)).trans e).trans (core_arithmetic_eq_lem_5658 (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu,
      ← core_arithmetic_eq_lem_15176]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.core_arithmetic_exists_lem_1184 σ 0
    refine ⟨16, by
      norm_num, _, fun z => ?_, _, X.matrix_linear_eq_lem_3130 (core_arithmetic_eq_lem_11064 0), X.matrix_linear_eq_lem_3130 hF, fun a =>
        ?_⟩
    · obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (X.absDef_314.complex_analytic_ne_zero_lem_2 (m := 2) (by decide) (by decide) 0)
      have e : matrixDef_680 (0 : CoreArithmeticStruct10 (Fin g) (16 * k)) = 0 := by
        ext <;> simp [matrixDef_680]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • matrixDef_680 b)
      rw [core_arithmetic_exists_lem_126 (by norm_num), matrix_linear_prop_lem_16, e, ite_eq_left (show TorusFourierNs6 _ _ from fun l _ =>
        ⟨0, by
        simp [wittSubspaceDef_82]⟩),
        core_arithmetic_eq_lem_23008] at this
      exact hb (by simp [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, core_arithmetic_exists_lem_126 N₀] using c N _ _ N₀ (by
      rwa [sq, mul_smul, core_arithmetic_exists_lem_126 N₀]) (core_arithmetic_exists_lem_1016 h)

noncomputable def tensorLiouvilleDef_6 {t : ℕ} (t₀ : t ≠ 0) : CombinatoricsGraphNs30 g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  absDef_314 := X.absDef_314
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (core_arithmetic_exists_lem_126 t₀ a)⟩
  integral a h :=
    X.integral a (by
      rw [← core_arithmetic_exists_lem_126 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (core_arithmetic_exists_lem_126 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← core_arithmetic_exists_lem_126 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U =>
      Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)),
        (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : PolynomialRingsNs1366 g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.MatrixLinearNs1238 Y)
include h

theorem MatrixLinearNs1238.matrix_linear_iff_lem_532 {F : MatrixStruct42 (Fin g) → ℂ} :
    MatrixLinearNs1424 Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.tensorLiouvilleDef_6 t₀).CoreArithmeticNs218 F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : complex_analytic_prop_lem_48 ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      complex_analytic_prop_lem_48 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [complex_analytic_prop_lem_48, complex_analytic_prop_lem_48, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946]
    congr 2
    push_cast
    ring
  rw [MatrixLinearNs1424, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using matrix_linear_eq_lem_756 (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (core_arithmetic_exists_lem_126 t₀ _))).trans ((h.mem_iff l).1 hl)))
        _)⟩
  · have := matrix_linear_eq_lem_756 k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a =>
      congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.matrix_linear_exists_lem_1302 one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : wittSubspaceDef_998 b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← core_arithmetic_exists_lem_126 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem MatrixLinearNs1238.matrix_linear_eq_of_submodule_lem_32 {ι : Type} {ψ : ι → MatrixStruct42 (Fin g) → ℂ}
    (form : ∀ i, MatrixLinearNs1424 Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (matrix_linear_eq_zero_of_matrix_sum_lem : ∀ F, MatrixLinearNs1424 Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, CoreArithmeticNs1308 σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.tensorLiouvilleDef_6 t₀).SchemesCurvesNs554 fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.matrix_linear_iff_lem_532 t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (core_arithmetic_iff_lem_664 e _).2 ha
    obtain ⟨x, hx⟩ := X.matrix_linear_exists_lem_1302 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.matrix_linear_exists_lem_1302 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : MatrixStruct42 (Fin g)} {x} (hx : wittSubspaceDef_998 x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = wittSubspaceDef_998 (n • x) := by
      rw [core_arithmetic_lt_lem_812, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, core_arithmetic_lt_lem_812, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : ConvexMeasureNs1152 (Y.action σ) n (n • x) (n • x') := by
      rw [ConvexMeasureNs1152, smul_comm, smul_comm _ n, core_arithmetic_eq_lem_6752 n₀, core_arithmetic_eq_lem_6752 n₀, h.prop_fld_1796, hx,
        hx']
      exact e
    obtain ⟨y, hy⟩ := Y.polynomial_rings_exists_lem_268 σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.core_arithmetic_mem_of_norm_lem (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.core_arithmetic_eq_lem_9014 hl (move.core_arithmetic_mem_lem_36 n₀ mem)
    beta_reduce
    rw [value hx, value hx', PolynomialRingsNs1366.core_arithmetic_eq_lem_3816 (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (wittSubspaceDef_998 (n • x')), complex_analytic_prop_lem_48, matrix_linear_eq_zero_lem_906,
        matrix_linear_eq_lem_5772, core_arithmetic_eq_lem_14402, ← core_arithmetic_eq_lem_11608, hz,
      core_arithmetic_eq_lem_5658 (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), matrix_linear_ne_zero_lem_794, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (matrix_linear_eq_zero_of_matrix_sum_lem _ ((h.matrix_linear_iff_lem_532 t₀).2 (core_arithmetic_eq_lem_11064 b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.tensorLiouvilleDef_6 t₀).matrix_linear_prop_lem_16 b) ▸ this

end CoreArithmeticNs2522.CombinatoricsGraphNs30

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry Matrix

variable {K : schemesCurvesDef_174} [NumberField K] {A : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g k : ℕ}
    {ι : Type} {F : SchemesCurvesNs684 A e g}
  {X : CombinatoricsGraphNs30 g k (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462))) (schemesCurvesDef_498 (e '' K))}

theorem SchemesCurvesNs684.AbelianHeightsNs8.schemes_curves_eq_lem_3604 (cover : F.AbelianHeightsNs8 X) {σ : schemesCurvesDef_498 (e '' K)}
    {s : primeDef_36 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : SchemesCurvesStruct194 A, n • P = 0 →
      s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = y :=
    schemes_curves_eq_lem_2704 (A := AbelianHeightsNs338.matrixDef_248 A)
      (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl n₀ hy
  refine SchemesCurvesGaloisNs2.ext ?_
  conv_rhs => rw [← h P (inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl
    ((map_nsmul (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl) n P).trans
      (hy.trans (map_zero (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl)).symm)))]
  rw [cover.2]
  change schemesCurvesDef_142 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_142 e ≫ P.schemesCurvesDef = schemesCurvesDef_142 e ≫ schemesCurvesDef_142
    (s.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) ≫ P.schemesCurvesDef
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (schemesCurvesDef_142 · ≫ P.schemesCurvesDef) (RingHom.ext hs)

theorem SchemesCurvesNs684.AbelianHeightsNs8.surj_exists_lem_12 [Fintype ι] (cover : F.AbelianHeightsNs8 X) {ψ : ι →
    MatrixStruct42 (Fin g) → ℂ}
    (s : X.SchemesCurvesNs554 ψ) :
      ∃ (B : SchemesCurvesStruct128 K) (c : WittSubspaceNs1084 B.X ι) (u : MatrixStruct42 (Fin g) →+ SchemesCurvesGaloisNs2 B
      (e.comp (algebraMap K ArtinGaloisStruct462))),
      Isomorphic A B ∧ Function.Surjective u ∧ ∀ a,
        c.SchemesCurvesNs414 (u a).schemesCurvesDef (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.matrix_linear_exists_lem_94
  have core_arithmetic_prop_lem_1492 (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ :=
      polynomial_rings_exists_lem_532 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.matrix_linear_eq_lem_2868
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).core_arithmetic_eq_lem_7988 n₀ (fun y =>
        cover.schemes_curves_eq_lem_3604 (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) core_arithmetic_prop_lem_1492
  obtain ⟨B, c, u, hu⟩ := tor.surj_exists_lem_12 K fun σ hσ =>
    h.schemes_curves_exists_lem_314 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : schemesCurvesDef_674 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_eq_lem_102 tor).trans (by simp)
  obtain ⟨F'⟩ := ((matrix_linear_eq_lem_10028 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.schemes_curves_eq_lem_3046 tor (w := F'.exp) ⟨F'.val_fld_6328.1, F'.val_fld_6328.2, F'.val_fld_6328.3, F'.val_fld_6328.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (matrixDef_640 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom,
      core_arithmetic_eq_lem_21912.schemes_curves_prop_lem_950 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_7670 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.schemes_curves_eq_lem_2074 (g := γ) hσ (hQ'.trans ha') _).2 (h.artin_galois_eq_lem_36 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (SchemesCurvesGaloisNs2.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change schemesCurvesDef_142 (σ : ℂ →+* ℂ) ≫ schemesCurvesDef_142 e ≫ Q.schemesCurvesDef = schemesCurvesDef_142 e ≫ schemesCurvesDef_142
      (γ.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) ≫ Q.schemesCurvesDef
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (schemesCurvesDef_142 · ≫ Q.schemesCurvesDef) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).schemes_curves_eq_lem_2854.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem schemes_curves_eq_lem_2510 : IsSubmodulePrimeExistsPred2 := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := matrix_linear_exists_lem_208 A e
  obtain ⟨Y, law⟩ := X.convex_measure_exists_lem_198
  have fix {σ : schemesCurvesDef_498 (e '' K)} {s : primeDef_36 K} (hs : ∀ z,
    σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : SchemesCurvesStruct194 A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) :
        Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.prop_fld_1796 σ a a).2 (cover.schemes_curves_eq_lem_3604 hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← core_arithmetic_lt_lem_812, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ =>
    (schemes_curves_mem_lem_170 (schemes_curves_finite_lem_40 matrix_eq_lem_1900
      (AbelianHeightsNs338.matrixDef_248 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := artin_galois_eq_lem_2418 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : primeDef_36 K :=
      ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow
        (Int.natCast_dvd_natCast.1
        ((SchemesCurvesPointsNs4.artin_galois_iff_lem_444 ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form matrix_linear_eq_zero_of_matrix_sum_lem fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, combinatorics_graph_eq_lem_462, co⟩ :=
    SchemesCurvesNs684.AbelianHeightsNs8.surj_exists_lem_12 (F := F) (X := X.tensorLiouvilleDef_6 t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [matrix_linear_eq_lem_10492, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.matrix_linear_eq_of_submodule_lem_32 t₀ form matrix_linear_eq_zero_of_matrix_sum_lem fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, combinatorics_graph_eq_lem_462.comp fun a => ⟨_, core_arithmetic_exists_lem_126 t₀ a⟩,
    fun a => ?_⟩
  change c.SchemesCurvesNs414 (u (t • a)).schemesCurvesDef _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), core_arithmetic_exists_lem_126 s₀] using co (t • a)

end CoreArithmeticNs2522

end
