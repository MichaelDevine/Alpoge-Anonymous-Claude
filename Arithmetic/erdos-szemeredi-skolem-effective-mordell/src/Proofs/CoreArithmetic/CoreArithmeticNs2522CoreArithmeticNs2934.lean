import Proofs.MatrixLinear.CoreArithmeticNs2522SubmoduleMatrixExists

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (PolynomialRingsStruct384 (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ τ : Γ} {a a' t t' : PolynomialRingsStruct384 (Fin g)}

def CoreArithmeticNs2934 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (PolynomialRingsStruct384 (Fin g))) (q : ℕ) (F : V (Fin g) → ℂ) : Prop :=
  ComplexAnalyticNs154 Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L, mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem (N • l)) F = F

theorem MatrixLinearNs1424.core_arithmetic_eq_lem_13448 (h : MatrixLinearNs1424 Ω L q F) : CoreArithmeticNs2934 Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem CoreArithmeticNs2934.smul (h : CoreArithmeticNs2934 Ω L q F) (c : ℂ) : CoreArithmeticNs2934 Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem CoreArithmeticNs2934.add (h : CoreArithmeticNs2934 Ω L q F) (h' : CoreArithmeticNs2934 Ω L q G) : CoreArithmeticNs2934 Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [mvpoly_poly_eq_lem_4, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem CoreArithmeticNs2934.tensorLiouvilleDef_6 (h : CoreArithmeticNs2934 Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : CoreArithmeticNs2934 Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ matrix_linear_eq_lem_756 h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, matrix_linear_eq_lem_10302, mul_smul, core_arithmetic_lt_lem_812, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← core_arithmetic_lt_lem_812, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ L)}

theorem CoreArithmeticNs1308.both (c : CoreArithmeticNs1308 s u F F') (c' : CoreArithmeticNs1308 s u G G') (a : PolynomialRingsStruct384 (Fin g)) :
    ∃ n ≠ 0, ∀ a', ConvexMeasureNs1152 u n a a' → s (F (linear_recurrence_eq_of_computable_lem a)) = F' (linear_recurrence_eq_of_computable_lem a') ∧ s (G (linear_recurrence_eq_of_computable_lem a)) = G' (linear_recurrence_eq_of_computable_lem a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h => ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem CoreArithmeticNs1308.add (c : CoreArithmeticNs1308 s u F F') (c' : CoreArithmeticNs1308 s u G G') :
    CoreArithmeticNs1308 s u (F + G) (F' + G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem CoreArithmeticNs1308.smul (c : CoreArithmeticNs1308 s u F F') (z : ℂ) : CoreArithmeticNs1308 s u (z • F) (s z • F') :=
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

theorem core_arithmetic_prop_lem_2156 (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (c' : CoreArithmeticNs1308 σ.1 (X.action σ) G G') :
    CoreArithmeticNs1308 σ.1 (X.action σ) (F * G) (F' * G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem core_arithmetic_eq_lem_24284 (hN : ∀ l ∈ X.lattice, mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) : mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem (t + (2 * n * N) • l)) F = mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem t) F ∧
      ex ((q : ℝ) * sym (linear_recurrence_eq_of_computable_lem t) (linear_recurrence_eq_of_computable_lem ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := core_arithmetic_eq_lem_9014 ht hl
  have e : sym (linear_recurrence_eq_of_computable_lem t) (linear_recurrence_eq_of_computable_lem ((2 * n * N) • l)) = 2 * N * z := by
    rw [core_arithmetic_eq_lem_14402] at hz
    rw [core_arithmetic_eq_lem_15624, core_arithmetic_eq_lem_11608]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (PolynomialRingsNs1402.complex_analytic_exists_lem_2 (q * N * z) (by rw [e]; push_cast; ring)).trans PolynomialRingsNs1402.torus_fourier_ne_zero_lem⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), core_arithmetic_eq_of_matrix_lem_796, smul_smul, mul_comm N, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214, e]
  rw [PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) (-(q * N * z)) (by push_cast; ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem, one_smul, matrix_linear_eq_zero_lem_906]

theorem core_arithmetic_prop_lem_1324 (h : CoreArithmeticNs2934 X.Ω X.lattice q F) (t : PolynomialRingsStruct384 (Fin g)) :
    CoreArithmeticNs2934 X.Ω X.lattice q (mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.abs_ne_zero_of_finrank_lem t
  refine ⟨h.1.mvpoly_poly_eq_lem_4 X.absDef_314 _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [core_arithmetic_eq_of_matrix_lem_796, (core_arithmetic_eq_lem_24284 e ht hl).2, one_smul, add_comm, ← matrix_linear_eq_zero_lem_906, (core_arithmetic_eq_lem_24284 e ht hl).1]

theorem core_arithmetic_eq_lem_9714 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem (N • l)) F' = F')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : ConvexMeasureNs1152 (X.action σ) (2 * n * N) a a') : σ.1 (F (linear_recurrence_eq_of_computable_lem a)) = F' (linear_recurrence_eq_of_computable_lem a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := polynomial_rings_exists_lem_268 (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.core_arithmetic_mem_of_norm_lem (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [mvpoly_poly_eq_lem_4, sym, PolynomialRingsNs1402.torus_fourier_ne_zero_lem] using congrFun (core_arithmetic_eq_lem_24284 hN (h.core_arithmetic_mem_lem_36 n₁ ha) hl).1 0

theorem core_arithmetic_eq_lem_3816 (h' : MatrixLinearNs1424 X.Ω X.lattice q F') (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : ConvexMeasureNs1152 (X.action σ) (2 * n) a a') : σ.1 (F (linear_recurrence_eq_of_computable_lem a)) = F' (linear_recurrence_eq_of_computable_lem a') :=
  core_arithmetic_eq_lem_9714 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem core_arithmetic_prop_lem_2518 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem (N • l)) F' = F')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : ConvexMeasureNs1152 (X.action σ) (2 * n * N) t t') : CoreArithmeticNs1308 σ.1 (X.action σ) (mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem t) F) (mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem t') F') := by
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
  rw [← (core_arithmetic_eq_lem_24284 hN (h.core_arithmetic_mem_lem_36 n₁ ht) hl).1, ← e, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, map_mul, ← matrix_linear_eq_zero_lem_906, ← matrix_linear_eq_zero_lem_906,
    core_arithmetic_eq_lem_9714 N₀ hN c (mul_ne_zero n₀ m₀) (by rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [core_arithmetic_eq_lem_15624, core_arithmetic_eq_lem_14402, -nsmul_eq_mul] using Or.inl p

theorem core_arithmetic_prop_lem_3394 (h' : MatrixLinearNs1424 X.Ω X.lattice q F') (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : ConvexMeasureNs1152 (X.action σ) (2 * n) t t') :
    CoreArithmeticNs1308 σ.1 (X.action σ) (mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem t) F) (mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem t') F') :=
  core_arithmetic_prop_lem_2518 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem core_arithmetic_eq_lem_19746 (h' : CoreArithmeticNs2934 X.Ω X.lattice q F') (h'' : CoreArithmeticNs2934 X.Ω X.lattice q F'')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (c' : CoreArithmeticNs1308 σ.1 (X.action σ) F F'') : F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine matrix_linear_ne_zero_lem_384 X.absDef_314 (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.abs_ne_zero_of_finrank_lem a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := core_arithmetic_mem_lem_496 (X := X) σ n₁ a'
  simp [← core_arithmetic_eq_lem_9714 N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← core_arithmetic_eq_lem_9714 M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem core_arithmetic_eq_lem_19078 (h' : MatrixLinearNs1424 X.Ω X.lattice q F') (h'' : MatrixLinearNs1424 X.Ω X.lattice q F'')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') (c' : CoreArithmeticNs1308 σ.1 (X.action σ) F F'') : F' = F'' :=
  core_arithmetic_eq_lem_19746 h'.core_arithmetic_eq_lem_13448 h''.core_arithmetic_eq_lem_13448 c c'

theorem core_arithmetic_prop_lem_3110 (h : MatrixLinearNs1424 X.Ω X.lattice q F) (h' : CoreArithmeticNs2934 X.Ω X.lattice q F')
    (c : CoreArithmeticNs1308 σ.1 (X.action σ) F F') : MatrixLinearNs1424 X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := core_arithmetic_mem_lem_496 (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := core_arithmetic_prop_lem_2518 N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact core_arithmetic_eq_lem_19746 (core_arithmetic_prop_lem_1324 h' l') h' c' c

theorem core_arithmetic_eq_lem_10400 (h : MatrixLinearNs1424 X.Ω X.lattice q F) : CoreArithmeticNs1308 (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.abs_ne_zero_of_finrank_lem a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := ConvexMeasureNs1152.core_arithmetic_mem_of_norm_lem (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [mvpoly_poly_eq_lem_4, sym, PolynomialRingsNs1402.torus_fourier_ne_zero_lem] using congrFun (core_arithmetic_eq_lem_24284 (N := 1) (by simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem core_arithmetic_prop_lem_1206 (h' : MatrixLinearNs1424 X.Ω X.lattice q F') (h'' : MatrixLinearNs1424 X.Ω X.lattice q F'')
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
