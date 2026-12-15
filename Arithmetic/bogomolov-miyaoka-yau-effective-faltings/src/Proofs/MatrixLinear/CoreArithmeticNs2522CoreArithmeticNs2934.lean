import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart18

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (WittSubspaceStruct296 (Fin g))}
    {F F' F'' G G' : MatrixStruct42 (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ τ : Γ} {a a' t t' : WittSubspaceStruct296 (Fin g)}

def CoreArithmeticNs2934 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (WittSubspaceStruct296 (Fin g))) (q : ℕ)
    (F : MatrixStruct42 (Fin g) → ℂ) : Prop :=
  ComplexAnalyticNs112 Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L,
    complex_analytic_prop_lem_48 q (wittSubspaceDef_998 (N • l)) F = F

theorem MatrixLinearNs1424.core_arithmetic_eq_lem_13448 (h : MatrixLinearNs1424 Ω L q F) : CoreArithmeticNs2934 Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem CoreArithmeticNs2934.smul (h : CoreArithmeticNs2934 Ω L q F) (c : ℂ) : CoreArithmeticNs2934 Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [complex_analytic_prop_lem_48, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem CoreArithmeticNs2934.add (h : CoreArithmeticNs2934 Ω L q F) (h' : CoreArithmeticNs2934 Ω L q G) :
    CoreArithmeticNs2934 Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [complex_analytic_prop_lem_48, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem CoreArithmeticNs2934.tensorLiouvilleDef_6 (h : CoreArithmeticNs2934 Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : CoreArithmeticNs2934 Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ matrix_linear_eq_lem_756 h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, matrix_linear_eq_lem_12928, mul_smul, core_arithmetic_lt_lem_812, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← core_arithmetic_lt_lem_812, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (WittSubspaceStruct296 (Fin g) ⧸ L)}

theorem CoreArithmeticNs1308.both (c : CoreArithmeticNs1308 s u F F') (c' : CoreArithmeticNs1308 s u G G')
    (a : WittSubspaceStruct296 (Fin g)) :
    ∃ n ≠ 0, ∀ a', ConvexMeasureNs1152 u n a a' → s (F (wittSubspaceDef_998 a)) = F' (wittSubspaceDef_998 a') ∧
      s (G (wittSubspaceDef_998 a)) = G' (wittSubspaceDef_998 a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h =>
    ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem CoreArithmeticNs1308.add (c : CoreArithmeticNs1308 s u F F') (c' : CoreArithmeticNs1308 s u G G') :
    CoreArithmeticNs1308 s u (F + G) (F' + G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem CoreArithmeticNs1308.smul (c : CoreArithmeticNs1308 s u F F') (z : ℂ) :
    CoreArithmeticNs1308 s u (z • F) (s z • F') :=
  fun a => (c a).imp fun _ h => ⟨h.1, fun a' e => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h.2 a' e, Pi.smul_apply, smul_eq_mul]⟩

theorem CoreArithmeticNs1308.tensorLiouvilleDef_6 (h : CoreArithmeticNs1308 s u F F') (c : ℕ) {d : ℕ} (d₀ : d ≠ 0) :
    CoreArithmeticNs1308 s u (fun x => F ((c / d : ℝ) • x)) fun x => F' ((c / d : ℝ) • x) := fun a => by
  obtain ⟨n, n₀, e⟩ := h (c • (d : ℚ)⁻¹ • a)
  refine ⟨n * d, mul_ne_zero n₀ d₀, fun a' h' => ?_⟩
  simpa only [core_arithmetic_lt_lem_812, core_arithmetic_lt_lem_550, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_smul]
    using e _ (h'.core_arithmetic_ne_zero_lem_4.polynomial_rings_eq_zero_lem_4 c)

end

namespace PolynomialRingsNs1366

theorem core_arithmetic_prop_lem_2156 (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (c' : CoreArithmeticNs1308 σ.1
    (X.action σ) G G') :
    CoreArithmeticNs1308 σ.1 (X.action σ) (F * G) (F' * G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem matrix_linear_eq_lem_10538 (hN : ∀ l ∈ X.lattice,
    complex_analytic_prop_lem_48 q (wittSubspaceDef_998 (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) :
      complex_analytic_prop_lem_48 q (wittSubspaceDef_998 (t + (2 * n * N) • l)) F = complex_analytic_prop_lem_48 q
      (wittSubspaceDef_998 t) F ∧
      wittSubspaceDef_304 ((q : ℝ) * wittSubspaceDef_82 (wittSubspaceDef_998 t) (wittSubspaceDef_998 ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := core_arithmetic_eq_lem_9014 ht hl
  have e : wittSubspaceDef_82 (wittSubspaceDef_998 t) (wittSubspaceDef_998 ((2 * n * N) • l)) = 2 * N * z := by
    rw [core_arithmetic_eq_lem_14402] at hz
    rw [matrix_linear_eq_lem_5772, core_arithmetic_eq_lem_11608]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (core_arithmetic_eq_lem_5658 (q * N * z) (by rw [e]; push_cast; ring)).trans matrix_linear_ne_zero_lem_794⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), complex_analytic_eq_lem_106, smul_smul,
    mul_comm N, core_arithmetic_eq_zero_lem_1002, e]
  rw [core_arithmetic_eq_lem_5658 (t := 0) (-(q * N * z)) (by push_cast; ring), matrix_linear_ne_zero_lem_794, one_smul, matrix_linear_eq_zero_lem_906]

theorem core_arithmetic_prop_lem_1324 (h : CoreArithmeticNs2934 X.Ω X.lattice q F) (t : WittSubspaceStruct296 (Fin g)) :
    CoreArithmeticNs2934 X.Ω X.lattice q (complex_analytic_prop_lem_48 q (wittSubspaceDef_998 t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.abs_ne_zero_of_finrank_lem t
  refine ⟨h.1.complex_analytic_prop_lem_48 X.absDef_314 _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [complex_analytic_eq_lem_106, (PolynomialRingsNs1366.matrix_linear_eq_lem_10538 e ht hl).2, one_smul,
    add_comm, ← matrix_linear_eq_zero_lem_906, (PolynomialRingsNs1366.matrix_linear_eq_lem_10538 e ht hl).1]

private theorem core_arithmetic_eq_lem_9714 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    complex_analytic_prop_lem_48 q (wittSubspaceDef_998 (N • l)) F' = F')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : ConvexMeasureNs1152 (X.action σ) (2 * n * N) a a') :
      σ.1 (F (wittSubspaceDef_998 a)) = F' (wittSubspaceDef_998 a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := polynomial_rings_exists_lem_268 (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.core_arithmetic_mem_of_norm_lem (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [complex_analytic_prop_lem_48, wittSubspaceDef_82, matrix_linear_ne_zero_lem_794] using congrFun
    (PolynomialRingsNs1366.matrix_linear_eq_lem_10538 hN (h.core_arithmetic_mem_lem_36 n₁ ha) hl).1 0

theorem core_arithmetic_eq_lem_3816 (h' : MatrixLinearNs1424 X.Ω X.lattice q F') (c : CoreArithmeticNs1308 σ.1
    (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : ConvexMeasureNs1152 (X.action σ) (2 * n) a a') :
      σ.1 (F (wittSubspaceDef_998 a)) = F' (wittSubspaceDef_998 a') :=
  core_arithmetic_eq_lem_9714 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem core_arithmetic_prop_lem_2518 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    complex_analytic_prop_lem_48 q (wittSubspaceDef_998 (N • l)) F' = F')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : ConvexMeasureNs1152 (X.action σ) (2 * n * N) t t') :
      CoreArithmeticNs1308 σ.1 (X.action σ) (complex_analytic_prop_lem_48 q (wittSubspaceDef_998 t) F)
      (complex_analytic_prop_lem_48 q (wittSubspaceDef_998 t') F') := by
  intro a
  obtain ⟨m, m₀, ha⟩ := X.abs_ne_zero_of_finrank_lem a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  have M₀ : 2 * (n * m) * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := polynomial_rings_exists_lem_268 (X := X) σ M₀ t
  obtain ⟨l, hl, e⟩ := h.core_arithmetic_mem_of_norm_lem (hx.mono M₀ ⟨m, by ring⟩) n₁
  refine ⟨_, M₀, fun a' h' => ?_⟩
  have ha' := core_arithmetic_mem_lem_1314 ha (dvd_mul_left m n)
  have ht' := core_arithmetic_mem_lem_1314 ht (dvd_mul_right n m)
  have p := core_arithmetic_eq_lem_15688 (mul_ne_zero n₀ m₀) (by rw [smul_comm]; exact nsmul_mem ht' q) ha'
    ((hx.mono M₀ (dvd_mul_right _ _)).polynomial_rings_eq_zero_lem_4 q) (h'.mono M₀ (dvd_mul_right _ _))
  rw [← (PolynomialRingsNs1366.matrix_linear_eq_lem_10538 hN (h.core_arithmetic_mem_lem_36 n₁ ht) hl).1, ← e, complex_analytic_prop_lem_48,
    complex_analytic_prop_lem_48, map_mul, ← matrix_linear_eq_zero_lem_906, ← matrix_linear_eq_zero_lem_906,
    core_arithmetic_eq_lem_9714 N₀ hN c (mul_ne_zero n₀ m₀) (by
      rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [matrix_linear_eq_lem_5772, core_arithmetic_eq_lem_14402, -nsmul_eq_mul] using Or.inl p

theorem core_arithmetic_prop_lem_3394 (h' : MatrixLinearNs1424 X.Ω X.lattice q F') (c : CoreArithmeticNs1308 σ.1
    (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : ConvexMeasureNs1152 (X.action σ) (2 * n) t t') :
    CoreArithmeticNs1308 σ.1 (X.action σ) (complex_analytic_prop_lem_48 q (wittSubspaceDef_998 t) F)
      (complex_analytic_prop_lem_48 q (wittSubspaceDef_998 t') F') :=
  core_arithmetic_prop_lem_2518 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem core_arithmetic_eq_lem_19746 (h' : CoreArithmeticNs2934 X.Ω X.lattice q F')
    (h'' : CoreArithmeticNs2934 X.Ω X.lattice q F'')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (c' : CoreArithmeticNs1308 σ.1 (X.action σ) F F'') :
      F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine matrix_linear_ne_zero_lem_384 X.absDef_314 (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.abs_ne_zero_of_finrank_lem a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := core_arithmetic_mem_lem_496 (X := X) σ n₁ a'
  simp [← core_arithmetic_eq_lem_9714 N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← core_arithmetic_eq_lem_9714 M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem core_arithmetic_eq_lem_19078 (h' : MatrixLinearNs1424 X.Ω X.lattice q F')
    (h'' : MatrixLinearNs1424 X.Ω X.lattice q F'')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (c' : CoreArithmeticNs1308 σ.1 (X.action σ) F F'') :
      F' = F'' :=
  core_arithmetic_eq_lem_19746 h'.core_arithmetic_eq_lem_13448 h''.core_arithmetic_eq_lem_13448 c c'

theorem core_arithmetic_prop_lem_3110 (h : MatrixLinearNs1424 X.Ω X.lattice q F)
    (h' : CoreArithmeticNs2934 X.Ω X.lattice q F')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') : MatrixLinearNs1424 X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := core_arithmetic_mem_lem_496 (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := core_arithmetic_prop_lem_2518 N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact core_arithmetic_eq_lem_19746 (core_arithmetic_prop_lem_1324 h' l') h' c' c

theorem core_arithmetic_eq_lem_10400 (h : MatrixLinearNs1424 X.Ω X.lattice q F) :
    CoreArithmeticNs1308 (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.abs_ne_zero_of_finrank_lem a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := ConvexMeasureNs1152.core_arithmetic_mem_of_norm_lem (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [complex_analytic_prop_lem_48, wittSubspaceDef_82, matrix_linear_ne_zero_lem_794] using congrFun
    (PolynomialRingsNs1366.matrix_linear_eq_lem_10538 (N := 1) (by
      simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem core_arithmetic_prop_lem_1206 (h' : MatrixLinearNs1424 X.Ω X.lattice q F')
    (h'' : MatrixLinearNs1424 X.Ω X.lattice q F'')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (c' : CoreArithmeticNs1308 τ.1 (X.action τ) F' F'') :
    CoreArithmeticNs1308 (τ * σ).1 (X.action (τ * σ)) F F'' := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.abs_ne_zero_of_finrank_lem a
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨a', h⟩ := polynomial_rings_exists_lem_268 (X := X) σ n₁ a
  refine ⟨_, n₁, fun a'' e => ?_⟩
  rw [map_mul] at e
  rw [← core_arithmetic_eq_lem_3816 h'' c' n₀ (h.core_arithmetic_mem_lem_36 n₁ ha) (e.polynomial_rings_eq_lem_18 h), ← core_arithmetic_eq_lem_3816 h' c n₀ ha h]
  rfl

end PolynomialRingsNs1366

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g k q r : ℕ} {F : MatrixStruct42 (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)}
    {X : PolynomialRingsNs1366 g k Γ} {σ : Γ}

namespace PolynomialRingsNs1366

variable (X σ q) in
def submoduleDef_188 : Submodule ℂ (MatrixStruct42 (Fin g) → ℂ) where
  carrier := {F | ∃ F', CoreArithmeticNs2934 X.Ω X.lattice q F' ∧ CoreArithmeticNs1308 σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, MatrixLinearNs1424.core_arithmetic_eq_lem_13448 (submoduleMatrixDef_4 _ _ _).zero_mem, fun _ =>
    ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem matrix_linear_mem_lem_282 (h : F ∈ X.submoduleDef_188 q σ) (t : WittSubspaceStruct296 (Fin g)) :
    complex_analytic_prop_lem_48 q (wittSubspaceDef_998 t) F ∈ X.submoduleDef_188 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.abs_ne_zero_of_finrank_lem t
  obtain ⟨t', m⟩ := polynomial_rings_exists_lem_268 (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, core_arithmetic_prop_lem_1324 h t', core_arithmetic_prop_lem_2518 N₀ e c n₀ ht m⟩

private theorem matrix_linear_mem_lem_426 {s : ℕ} (h : F ∈ X.submoduleDef_188 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.submoduleDef_188 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.tensorLiouvilleDef_6 r s₀ (by push_cast; field_simp), c.tensorLiouvilleDef_6 r s₀⟩

theorem matrix_linear_mem_lem_790 (σ : Γ) (r : ℕ) (t : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_16 X.Ω r t ∈ X.submoduleDef_188 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := matrix_linear_mem_lem_426 ⟨F', h'.core_arithmetic_eq_lem_13448, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ :=
    sum_eq_lem_1220 (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ matrix_linear_eq_lem_756 h.1 _, fun l hl => by
      rw [e, matrix_linear_eq_lem_12928, ← core_arithmetic_lt_lem_812, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : wittSubspaceDef_16 X.Ω (2 * s) (wittSubspaceDef_624 b) ∈ X.submoduleDef_188 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0),
        Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (PolynomialRingsNs1366.matrix_linear_mem_lem_282 m _)
  have m₂ := PolynomialRingsNs1366.matrix_linear_mem_lem_282 m₁
    (((2 * s : ℕ) : ℚ)⁻¹ • (t - wittSubspaceDef_624 b))
  rw [matrix_linear_eq_lem_7416, Submodule.smul_mem_iff _ (matrix_linear_ne_zero_lem_250 _), core_arithmetic_eq_lem_6752 s₁,
    sub_add_cancel] at m₂
  convert matrix_linear_mem_lem_426 m₂ s₁ r using 2 with x
  rw [wittSubspaceDef_16, wittSubspaceDef_16, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem matrix_linear_exists_lem_1342 (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : MatrixLinearNs1424 X.Ω X.lattice
    (r ^ 2) F) :
    ∃ F', MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F' ∧ CoreArithmeticNs1308 σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := sum_eq_lem_1220 r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.submoduleDef_188 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (matrix_linear_mem_lem_790 σ r _)
  exact ⟨F', core_arithmetic_prop_lem_3110 h h' c, c⟩

variable (X) in
theorem matrix_linear_eq_lem_12966 (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)),
      (∀ σ F, CoreArithmeticNs1308 σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F,
        ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)) : ∃ F' : submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2),
      CoreArithmeticNs1308 σ.1 (X.action σ) F.1 F'.1 :=
        (matrix_linear_exists_lem_1342 σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)) (c : CoreArithmeticNs1308 σ.1
    (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (core_arithmetic_eq_lem_19078 (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (core_arithmetic_eq_lem_10400 F.2)⟩, fun τ σ =>
      AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (core_arithmetic_prop_lem_1206 (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem matrix_linear_ne_zero_lem_348 (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) :
      ∃ d : ℂ, d ≠ 0 ∧ ∀ t, IsSubmoduleMatrixExistsPred2 X.lattice r t →
      CoreArithmeticNs1308 σ.1 (X.action σ) (wittSubspaceDef_16 X.Ω r t) (d • wittSubspaceDef_16 X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := matrix_linear_exists_lem_1342 σ r₀ hr
    (matrix_linear_prop_lem_704 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [wittSubspaceDef_194]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := core_arithmetic_prop_lem_3394 (t' :=
    a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      core_arithmetic_eq_lem_6752 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := matrix_linear_eq_lem_1140 X.absDef_314 r₀ h.1 fun a ha => by
    have c' := move a (core_arithmetic_mem_lem_1314 (m := k * r) (by
      rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := core_arithmetic_iff_lem_522.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
      simp [hl, coreArithmeticDef_1954, dotProduct]
    rw [matrix_linear_eq_lem_10986 X.absDef_314 ha, show wittSubspaceDef_194 0 (r • a) = 0 by
      simp [wittSubspaceDef_194], mul_zero, add_zero, e, core_arithmetic_eq_lem_17550] at c'
    rw [e, core_arithmetic_eq_lem_17550]
    exact core_arithmetic_eq_lem_19746 (core_arithmetic_prop_lem_1324 h.core_arithmetic_eq_lem_13448 a)
      (h.core_arithmetic_eq_lem_13448.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => matrix_linear_ne_zero_lem_496 X.absDef_314 r₀ 0 (matrix_linear_ne_zero_lem_384 X.absDef_314
    (matrix_linear_prop_lem_704 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [wittSubspaceDef_194]⟩).1 fun a =>
      ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := polynomial_rings_exists_lem_268 (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ submoduleMatrixPrimeDef _ :=
      core_arithmetic_mem_lem_446 fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [core_arithmetic_ne_zero_lem_744, core_arithmetic_eq_lem_14402, Int.cast_neg, ← hz, core_arithmetic_eq_lem_11608, Nat.cast_mul,
        mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, core_arithmetic_eq_lem_6752 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : complex_analytic_prop_lem_48 (r ^ 2 : ℕ) (wittSubspaceDef_998 ((r : ℚ)⁻¹ • t))
      (wittSubspaceDef_16 X.Ω r 0) = wittSubspaceDef_16 X.Ω r t := by
      rw [matrix_linear_eq_lem_7416, core_arithmetic_eq_lem_6752 r₀, add_zero, show wittSubspaceDef_194 0 t = 0 by
        simp [wittSubspaceDef_194], Rat.cast_zero, matrix_linear_ne_zero_lem_794,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [complex_analytic_prop_lem_48, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end PolynomialRingsNs1366

end CoreArithmeticNs2522

end
