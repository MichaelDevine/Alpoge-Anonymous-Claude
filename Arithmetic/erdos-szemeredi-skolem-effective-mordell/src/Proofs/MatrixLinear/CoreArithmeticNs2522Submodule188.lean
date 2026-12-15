import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs2934

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g k q r : ℕ} {F : V (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ : Γ}

namespace PolynomialRingsNs1366

variable (X σ q) in
def submoduleDef_188 : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | ∃ F', CoreArithmeticNs2934 X.Ω X.lattice q F' ∧ CoreArithmeticNs1308 σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, MatrixLinearNs1424.core_arithmetic_eq_lem_13448 (submoduleMatrixDef_4 _ _ _).zero_mem, fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem matrix_linear_mem_lem_358 (h : F ∈ X.submoduleDef_188 q σ) (t : PolynomialRingsStruct384 (Fin g)) : mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem t) F ∈ X.submoduleDef_188 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.abs_ne_zero_of_finrank_lem t
  obtain ⟨t', m⟩ := polynomial_rings_exists_lem_268 (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, core_arithmetic_prop_lem_1324 h t', core_arithmetic_prop_lem_2518 N₀ e c n₀ ht m⟩

theorem matrix_linear_mem_lem_426 {s : ℕ} (h : F ∈ X.submoduleDef_188 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.submoduleDef_188 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.tensorLiouvilleDef_6 r s₀ (by push_cast; field_simp), c.tensorLiouvilleDef_6 r s₀⟩

theorem matrix_linear_mem_lem_790 (σ : Γ) (r : ℕ) (t : PolynomialRingsStruct384 (Fin g)) : wittSubspaceDef_16 X.Ω r t ∈ X.submoduleDef_188 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := matrix_linear_mem_lem_426 ⟨F', h'.core_arithmetic_eq_lem_13448, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ := sum_eq_lem_1220 (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ matrix_linear_eq_lem_756 h.1 _, fun l hl => by rw [e, matrix_linear_eq_lem_10302, ← core_arithmetic_lt_lem_812, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : wittSubspaceDef_16 X.Ω (2 * s) (polynomialRingsDef_1072 b) ∈ X.submoduleDef_188 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0), Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (matrix_linear_mem_lem_358 m _)
  have m₂ := matrix_linear_mem_lem_358 m₁ (((2 * s : ℕ) : ℚ)⁻¹ • (t - polynomialRingsDef_1072 b))
  rw [matrix_linear_eq_lem_3456, Submodule.smul_mem_iff _ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), core_arithmetic_eq_lem_6752 s₁, sub_add_cancel] at m₂
  convert matrix_linear_mem_lem_426 m₂ s₁ r using 2 with x
  rw [wittSubspaceDef_16, wittSubspaceDef_16, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem matrix_linear_exists_lem_1342 (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F) :
    ∃ F', MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F' ∧ CoreArithmeticNs1308 σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := sum_eq_lem_1220 r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.submoduleDef_188 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (matrix_linear_mem_lem_790 σ r _)
  exact ⟨F', core_arithmetic_prop_lem_3110 h h' c, c⟩

variable (X) in
theorem matrix_linear_eq_lem_12966 (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)),
      (∀ σ F, CoreArithmeticNs1308 σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)) : ∃ F' : submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2),
      CoreArithmeticNs1308 σ.1 (X.action σ) F.1 F'.1 := (matrix_linear_exists_lem_1342 σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)) (c : CoreArithmeticNs1308 σ.1 (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (core_arithmetic_eq_lem_19078 (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (core_arithmetic_eq_lem_10400 F.2)⟩, fun τ σ => AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (core_arithmetic_prop_lem_1206 (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem matrix_linear_ne_zero_lem_348 (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) : ∃ d : ℂ, d ≠ 0 ∧ ∀ t, IsSubmoduleMatrixExistsPred2 X.lattice r t →
      CoreArithmeticNs1308 σ.1 (X.action σ) (wittSubspaceDef_16 X.Ω r t) (d • wittSubspaceDef_16 X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := matrix_linear_exists_lem_1342 σ r₀ hr
    (matrix_linear_prop_lem_704 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [IsMatrixSumEqPred2]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := core_arithmetic_prop_lem_3394 (t' := a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      core_arithmetic_eq_lem_6752 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := matrix_linear_eq_lem_1140 X.absDef_314 r₀ h.1 fun a ha => by
    have c' := move a (core_arithmetic_mem_lem_1314 (m := k * r) (by rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := core_arithmetic_iff_lem_522.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [hl, coreArithmeticDef_1954, dotProduct]
    rw [matrix_linear_eq_lem_1022 X.absDef_314 ha, show IsMatrixSumEqPred2 0 (r • a) = 0 by simp [IsMatrixSumEqPred2], mul_zero, add_zero, e, PolynomialRingsNs1402.artin_galois_ne_zero_lem_124] at c'
    rw [e, PolynomialRingsNs1402.artin_galois_ne_zero_lem_124]
    exact core_arithmetic_eq_lem_19746 (core_arithmetic_prop_lem_1324 h.core_arithmetic_eq_lem_13448 a) (h.core_arithmetic_eq_lem_13448.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => matrix_linear_ne_zero_lem_496 X.absDef_314 r₀ 0 (matrix_linear_ne_zero_lem_384 X.absDef_314
    (matrix_linear_prop_lem_704 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [IsMatrixSumEqPred2]⟩).1 fun a => ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := polynomial_rings_exists_lem_268 (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ MatrixLinearNs2444 _ := core_arithmetic_mem_lem_446 fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [core_arithmetic_ne_zero_lem_744, core_arithmetic_eq_lem_14402, Int.cast_neg, ← hz, core_arithmetic_eq_lem_11608, Nat.cast_mul, mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, core_arithmetic_eq_lem_6752 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : mvpoly_poly_eq_lem_4 (r ^ 2 : ℕ) (linear_recurrence_eq_of_computable_lem ((r : ℚ)⁻¹ • t)) (wittSubspaceDef_16 X.Ω r 0) = wittSubspaceDef_16 X.Ω r t := by
      rw [matrix_linear_eq_lem_3456, core_arithmetic_eq_lem_6752 r₀, add_zero, show IsMatrixSumEqPred2 0 t = 0 by simp [IsMatrixSumEqPred2], Rat.cast_zero, PolynomialRingsNs1402.torus_fourier_ne_zero_lem,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end PolynomialRingsNs1366

end CoreArithmeticNs2522
