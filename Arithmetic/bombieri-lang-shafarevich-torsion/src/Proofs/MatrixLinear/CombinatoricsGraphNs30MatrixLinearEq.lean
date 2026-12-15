import Proofs.MatrixLinear.CoreArithmeticNs2522Submodule188
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticUnitPart7

namespace CoreArithmeticNs2522.CombinatoricsGraphNs30

open CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 SchemesCurvesNs286.T

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : CombinatoricsGraphNs30 g k C Γ)

private theorem matrix_linear_eq_lem_3130 {F : V (Fin g) → ℂ} (h : X.CoreArithmeticNs218 F) :
    MatrixLinearNs1424 X.Ω (X.map.comp (IsSchemesCurvesIffPred24 g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, convex_measure_exists_lem_240⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, matrix_linear_eq_lem_558, matrix_linear_eq_lem_5394, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (convex_measure_exists_lem_240 _ hl) (16 • a), mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, smul_add, core_arithmetic_eq_lem_3676, core_arithmetic_ne_zero_lem_90]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure MatrixLinearNs1238 (Y : PolynomialRingsNs1366 g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (linear_recurrence_eq_of_computable_lem a) = 0
  prop_fld_1796 : ∀ σ (a a' : PolynomialRingsStruct384 (Fin g)), Y.action σ a = a' ↔ X.action σ (X.map (linear_recurrence_eq_of_computable_lem a)) = X.map (linear_recurrence_eq_of_computable_lem a')

theorem matrix_linear_exists_lem_1302 {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, linear_recurrence_eq_of_computable_lem a = x :=
  schemes_curves_exists_lem_32 n₀ (abs_iff_lem_32.2 (X.integral _ h))

theorem convex_measure_exists_lem_198 : ∃ Y, X.MatrixLinearNs1238 Y := by
  let π := X.map.comp (IsSchemesCurvesIffPred24 g)
  have up (l) (hl : l ∈ MatrixLinearNs2444 (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) : ∃ n : ℕ, n ≠ 0 ∧ X.map (n • linear_recurrence_eq_of_computable_lem a) = 0 ∧ X.map (n • linear_recurrence_eq_of_computable_lem b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨n, n₀, hn⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
    have e {c} {m : ℕ} (h : m • c ∈ MatrixLinearNs2444 (Fin g)) : X.map ((k * m) • linear_recurrence_eq_of_computable_lem c) = 0 := by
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
  obtain ⟨Φ, hΦ⟩ := CoreArithmeticNs1650.CoreArithmeticNs2796.core_arithmetic_eq_lem_12698 ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action) (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : PolynomialRingsStruct384 (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have core_arithmetic_exists_lem_1016 {σ n a a'} (h : ConvexMeasureNs1152 (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • linear_recurrence_eq_of_computable_lem a)) = X.map ((n : ℝ)⁻¹ • linear_recurrence_eq_of_computable_lem a') := by
    simpa [π, IsSchemesCurvesIffPred24, core_arithmetic_lt_lem_550] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.absDef_314, X.ne_zero, fun a h => CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := core_arithmetic_exists_lem_1016 h
    replace h' := core_arithmetic_exists_lem_1016 h'
    rw [← core_arithmetic_exists_lem_126 n₀ (linear_recurrence_eq_of_computable_lem a), ← mul_smul] at ha
    rw [← core_arithmetic_exists_lem_126 n₀ (linear_recurrence_eq_of_computable_lem b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← core_arithmetic_eq_lem_3842, ← core_arithmetic_eq_lem_3842, ← core_arithmetic_exists_lem_126 n₀ (linear_recurrence_eq_of_computable_lem a),
      ← core_arithmetic_exists_lem_126 n₀ (linear_recurrence_eq_of_computable_lem b), ← core_arithmetic_exists_lem_126 n₀ (linear_recurrence_eq_of_computable_lem a'), ← core_arithmetic_exists_lem_126 n₀ (linear_recurrence_eq_of_computable_lem b')]
    generalize (_ : ℝ) • linear_recurrence_eq_of_computable_lem a = x, (_ : ℝ) • linear_recurrence_eq_of_computable_lem b = y, (_ : ℝ) • linear_recurrence_eq_of_computable_lem a' = x', (_ : ℝ) • linear_recurrence_eq_of_computable_lem b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) : X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := core_arithmetic_eq_lem_5014 (show X.map (U x - x') = 0 by rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((core_arithmetic_iff_lem_664 (hU y hb).1 _).2 hb)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_lem_5014 ((core_arithmetic_iff_lem_664 h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, PolynomialRingsNs1402.matrix_linear_eq_lem_10454] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, PolynomialRingsNs1402.matrix_linear_eq_lem_9632, core_arithmetic_eq_lem_3676, core_arithmetic_ne_zero_lem_90] at e hu core_arithmetic_eq_lem_15176 ⊢
    refine ((congrArg (fun t => σ.1 (ex t)) (by push_cast; ring)).trans e).trans (PolynomialRingsNs1402.complex_analytic_exists_lem_2 (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu, ← core_arithmetic_eq_lem_15176]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.core_arithmetic_exists_lem_1184 σ 0
    refine ⟨16, by norm_num, _, fun z => ?_, _, X.matrix_linear_eq_lem_3130 (core_arithmetic_eq_lem_11064 0), X.matrix_linear_eq_lem_3130 hF, fun a => ?_⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 (X.absDef_314.abelian_heights_ne_zero_lem_360 (m := 2) (by decide) (by decide) 0)
      have e : IsConvexMeasureExistsPred2 (0 : MatrixLinearNs1568 (Fin g) (16 * k)) = 0 := by ext <;> simp [IsConvexMeasureExistsPred2]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • IsConvexMeasureExistsPred2 b)
      rw [core_arithmetic_exists_lem_126 (by norm_num), matrix_linear_prop_lem_16, e, if_pos (show TorusFourierNs6 _ _ from fun l _ => ⟨0, by simp [sym]⟩),
        PolynomialRingsNs1402.matrix_linear_eq_zero_lem_934] at this
      exact hb (by simp [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, core_arithmetic_exists_lem_126 N₀] using c N _ _ N₀ (by rwa [sq, mul_smul, core_arithmetic_exists_lem_126 N₀]) (core_arithmetic_exists_lem_1016 h)

noncomputable def tensorLiouvilleDef_6 {t : ℕ} (t₀ : t ≠ 0) : CombinatoricsGraphNs30 g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  absDef_314 := X.absDef_314
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (core_arithmetic_exists_lem_126 t₀ a)⟩
  integral a h := X.integral a (by rw [← core_arithmetic_exists_lem_126 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (core_arithmetic_exists_lem_126 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← core_arithmetic_exists_lem_126 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U => Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)), (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : PolynomialRingsNs1366 g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.MatrixLinearNs1238 Y)
include h

theorem MatrixLinearNs1238.matrix_linear_iff_lem_532 {F : V (Fin g) → ℂ} : MatrixLinearNs1424 Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.tensorLiouvilleDef_6 t₀).CoreArithmeticNs218 F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : mvpoly_poly_eq_lem_4 ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      mvpoly_poly_eq_lem_4 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888]
    congr 2
    push_cast
    ring
  rw [MatrixLinearNs1424, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using matrix_linear_eq_lem_756 (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (core_arithmetic_exists_lem_126 t₀ _))).trans ((h.mem_iff l).1 hl))) _)⟩
  · have := matrix_linear_eq_lem_756 k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a => congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.matrix_linear_exists_lem_1302 one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : linear_recurrence_eq_of_computable_lem b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← core_arithmetic_exists_lem_126 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem MatrixLinearNs1238.matrix_linear_eq_of_submodule_lem_32 {ι : Type} {ψ : ι → V (Fin g) → ℂ}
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
    have value {a : V (Fin g)} {x} (hx : linear_recurrence_eq_of_computable_lem x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = linear_recurrence_eq_of_computable_lem (n • x) := by
      rw [core_arithmetic_lt_lem_812, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, core_arithmetic_lt_lem_812, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : ConvexMeasureNs1152 (Y.action σ) n (n • x) (n • x') := by
      rw [ConvexMeasureNs1152, smul_comm, smul_comm _ n, core_arithmetic_eq_lem_6752 n₀, core_arithmetic_eq_lem_6752 n₀, h.prop_fld_1796, hx, hx']
      exact e
    obtain ⟨y, hy⟩ := Y.polynomial_rings_exists_lem_268 σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.core_arithmetic_mem_of_norm_lem (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.core_arithmetic_eq_lem_9014 hl (move.core_arithmetic_mem_lem_36 n₀ mem)
    beta_reduce
    rw [value hx, value hx', PolynomialRingsNs1366.core_arithmetic_eq_lem_3816 (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (linear_recurrence_eq_of_computable_lem (n • x')), mvpoly_poly_eq_lem_4, matrix_linear_eq_zero_lem_906, core_arithmetic_eq_lem_15624, core_arithmetic_eq_lem_14402, ← core_arithmetic_eq_lem_11608, hz,
      PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (matrix_linear_eq_zero_of_matrix_sum_lem _ ((h.matrix_linear_iff_lem_532 t₀).2 (core_arithmetic_eq_lem_11064 b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.tensorLiouvilleDef_6 t₀).matrix_linear_prop_lem_16 b) ▸ this

end CoreArithmeticNs2522.CombinatoricsGraphNs30
