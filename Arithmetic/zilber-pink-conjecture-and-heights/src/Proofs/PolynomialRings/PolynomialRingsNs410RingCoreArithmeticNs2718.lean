import Proofs.PolynomialRings.Count2PolynomialRingsEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.Count2.PolynomialRingsNs410
open Matrix

section ring
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜]

def CoreArithmeticNs2718 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) : Prop := ∀ Y,
  (U * Y * (1 - U) = 0 → U * φ Y * (1 - U) = 0) ∧
  (U * Y = 0 ∧ Y * (1 - U) = 0 → U * φ Y = 0 ∧ φ Y * (1 - U) = 0)

def polynomialRingsDef_124 (φ : 𝒜 →ₗ[ℂ] 𝒜) : 𝒜 →ₗ[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.mk₂ ℂ (fun N Y => φ (N * Y - Y * N) - (N * φ Y - φ Y * N))
    (fun N N' Y => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])
    (fun N Y Y' => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])

theorem polynomial_rings_eq_lem_1944 (φ : 𝒜 →ₗ[ℂ] 𝒜) (N Y : 𝒜) :
    polynomialRingsDef_124 φ N Y = φ (N * Y - Y * N) - (N * φ Y - φ Y * N) := rfl

theorem det_eq_lem_278 {x : 𝒜} (h : x + x = 0) : x = 0 := by
  have : x = (2⁻¹ : ℂ) • (x + x) := by
    rw [← two_smul ℂ x, smul_smul]
    norm_num
  rw [this, h, smul_zero]

theorem polynomial_rings_prop_lem_1542 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U E : 𝒜) (hE : E * E = 0) (h_step_hyp_42946 : U * E = E) (h_le_hyp_642 : E * U = 0)
    (hc : ∀ Y, polynomialRingsDef_124 φ E Y = 0) (h : CoreArithmeticNs2718 φ U) : CoreArithmeticNs2718 φ (U - E) := by
  have hb : ∀ Y, φ (E * Y - Y * E) = E * φ Y - φ Y * E := fun Y => sub_eq_zero.1 (hc Y)
  have h1 : ∀ Y, φ (E * Y * E) = E * φ Y * E := by
    intro Y
    have a := hb (E * Y - Y * E)
    have e : E * (E * Y - Y * E) - (E * Y - Y * E) * E = -(E * Y * E + E * Y * E) := by
      linear_combination (norm := noncomm_ring) hE * Y + Y * hE
    rw [e, map_neg, map_add, hb] at a
    refine sub_eq_zero.1 (det_eq_lem_278 ?_)
    linear_combination (norm := noncomm_ring) -a - hE * φ Y - φ Y * hE
  have h2 : ∀ Y, φ ((1 - E) * Y * (1 + E)) = (1 - E) * φ Y * (1 + E) := by
    intro Y
    have e : (1 - E) * Y * (1 + E) = Y - (E * Y - Y * E) - E * Y * E := by noncomm_ring
    rw [e, map_sub, map_sub, hb, h1]
    noncomm_ring
  have e1 : U - E = U * (1 - E) := by linear_combination (norm := noncomm_ring) h_step_hyp_42946
  have e2 : 1 - (U - E) = (1 + E) * (1 - U) := by linear_combination (norm := noncomm_ring) h_le_hyp_642
  intro Y
  obtain ⟨a, b⟩ := h ((1 - E) * Y * (1 + E))
  rw [h2] at a b
  rw [e2, e1]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := a (by linear_combination (norm := noncomm_ring) k)
    linear_combination (norm := noncomm_ring) this
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b ⟨by linear_combination (norm := noncomm_ring) k.1 * (1 + E),
      by linear_combination (norm := noncomm_ring) (1 - E) * k.2⟩
    exact ⟨by linear_combination (norm := noncomm_ring) mvpoly_poly_eq_lem_1986 * (1 - E) + U * (1 - E) * φ Y * hE,
      by linear_combination (norm := noncomm_ring) (1 + E) * polynomial_rings_eq_lem_4406 + hE * (φ Y * (1 + E) * (1 - U))⟩

theorem polynomial_rings_prop_lem_1100 (φ : 𝒜 →ₗ[ℂ] 𝒜) (σ : 𝒜 →+* 𝒜) (hσ : ∀ Y, σ (σ Y) = Y) (hφ : ∀ Y, φ (σ Y) = σ (φ Y))
    (U : 𝒜) (h : CoreArithmeticNs2718 φ U) : CoreArithmeticNs2718 φ (σ U) := by
  intro Y
  obtain ⟨a, b⟩ := h (σ Y)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := congrArg σ (a (by simpa [hσ] using congrArg σ k))
    simpa [hσ, hφ] using this
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b ⟨by simpa [hσ] using congrArg σ k.1, by simpa [hσ] using congrArg σ k.2⟩
    exact ⟨by simpa [hσ, hφ] using congrArg σ mvpoly_poly_eq_lem_1986, by simpa [hσ, hφ] using congrArg σ polynomial_rings_eq_lem_4406⟩

theorem polynomial_rings_eq_zero_lem_480 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U U' G N : 𝒜) (hU : U * U = U) (hU' : U' * U' = U')
    (ha : 1 + N = (1 - U) * G * U') (hb : 1 - N = -((1 - U') * G * U)) (h : CoreArithmeticNs2718 φ U) (h' : CoreArithmeticNs2718 φ U')
    (Y : 𝒜) : polynomialRingsDef_124 φ N Y = 0 := by
  have u1 : U * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(hU * (G * U'))
  have core_arithmetic_eq_lem_20322 : (1 - N) * (1 - U) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) ((1 - U') * G) * hU
  have wittMvpolyPolyDef_84 : U' * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) hU' * (G * U)
  have u4 : (1 + N) * (1 - U') = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * hU')
  obtain ⟨p1, p2⟩ := (h ((1 + N) * Y * (1 - N))).2
    ⟨by linear_combination (norm := noncomm_ring) u1 * (Y * (1 - N)),
      by linear_combination (norm := noncomm_ring) ((1 + N) * Y) * core_arithmetic_eq_lem_20322⟩
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (h' ((1 - N) * Y * (1 + N))).2
    ⟨by linear_combination (norm := noncomm_ring) wittMvpolyPolyDef_84 * (Y * (1 + N)),
      by linear_combination (norm := noncomm_ring) ((1 - N) * Y) * u4⟩
  have r1 := (h ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) u1 * (Y * (1 + N) * (1 - U)) + (U * (1 - N) * Y) * core_arithmetic_eq_lem_20322)
  have r2 := (h' ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) wittMvpolyPolyDef_84 * (Y * (1 - N) * (1 - U')) + (U' * (1 + N) * Y) * u4)
  have e1 : φ Y + φ Y + φ Y + φ Y = φ ((1 + N) * Y * (1 - N)) + φ ((1 - N) * Y * (1 + N)) +
      φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) := by
    simp only [← map_add]
    congr 1
    noncomm_ring
  have e2 : φ (N * Y - Y * N) + φ (N * Y - Y * N) =
      φ ((1 + N) * Y * (1 - N)) - φ ((1 - N) * Y * (1 + N)) := by
    rw [← map_add, ← map_sub]
    congr 1
    noncomm_ring
  generalize φ ((1 + N) * Y * (1 - N)) = MatrixLinearSysNs at *
  generalize φ ((1 - N) * Y * (1 + N)) = ArtinGaloisNs2428 at *
  generalize φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) = CoreArithmeticNs3124 at *
  have a1 : (1 - N) * MatrixLinearSysNs = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * p1)
  have a2 : MatrixLinearSysNs * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) p2 * (G * U')
  have mvpoly_poly_eq_lem_1986 : (1 + N) * ArtinGaloisNs2428 = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) ((1 - U) * G) * witt_subspace_eq_lem_336
  have polynomial_rings_eq_lem_4406 : ArtinGaloisNs2428 * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(core_arithmetic_exists_lem_182 * (G * U))
  have c1 : (1 - N) * CoreArithmeticNs3124 * (1 + N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * r1 * (G * U'))
  have c2 : (1 + N) * CoreArithmeticNs3124 * (1 - N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * r2 * (G * U))
  have matrix_linear_eq_lem_12938 : N * CoreArithmeticNs3124 - CoreArithmeticNs3124 * N = 0 := det_eq_lem_278 (by linear_combination (norm := noncomm_ring) c2 - c1)
  refine det_eq_lem_278 (det_eq_lem_278 ?_)
  rw [polynomial_rings_eq_lem_1944]
  linear_combination (norm := noncomm_ring) e2 + e2 - N * e1 + e1 * N + a1 + a2 - mvpoly_poly_eq_lem_1986 - polynomial_rings_eq_lem_4406 - matrix_linear_eq_lem_12938

theorem polynomial_rings_iff_lem_564 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) (hU : U * U = U) : CoreArithmeticNs2718 φ U ↔
    ∀ Y, U * φ (Y - U * Y * (1 - U)) * (1 - U) = 0 ∧ U * φ ((1 - U) * Y * U) = 0 ∧
      φ ((1 - U) * Y * U) * (1 - U) = 0 := by
  refine ⟨fun h Y => ⟨(h _).1 ?_, (h _).2 ⟨?_, ?_⟩⟩, fun h Y => ⟨fun k => ?_, fun k => ?_⟩⟩
  · linear_combination (norm := noncomm_ring) -(hU * (Y * (1 - U) * (1 - U))) - (U * Y) * hU
  · linear_combination (norm := noncomm_ring) -(hU * (Y * U))
  · linear_combination (norm := noncomm_ring) -(((1 - U) * Y) * hU)
  · have := (h Y).1
    rwa [k, sub_zero] at this
  · have e : (1 - U) * Y * U = Y := by linear_combination (norm := noncomm_ring) -(k.1 * U) - k.2
    have := (h Y).2
    rwa [e] at this

end ring

section mat
variable {n : Type} [Fintype n] [DecidableEq n]

def core_arithmetic_eq_lem_8784 (d : (n × n) × (n × n) → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j => ∑ q : n × n, d ((i, j), q) * Y q.1 q.2
  map_add' Y Y' := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm]

theorem polynomial_rings_prop_of_matrix_lem (P : Matrix n n ℂ → Prop) (matrix_linear_le_lem_250 : ∀ Y Y', P Y → P Y' → P (Y + Y'))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (a : ℂ) Y, P Y → P (a • Y)) (h0 : P 0) (h : ∀ q : n × n, P (single q.1 q.2 1))
    (Y : Matrix n n ℂ) : P Y := by
  refine Matrix.induction_on' Y h0 matrix_linear_le_lem_250 fun i j x => ?_
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560 x _ (h (i, j))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

def AbelianHeightsNs314 (A : Matrix n n ℂ) (x : ℝ) : Prop := 0 ≤ x ∧ ∀ i j, ‖A i j‖ ≤ x

omit [DecidableEq n] in
theorem AbelianHeightsNs314.mul {A B : Matrix n n ℂ} {x y : ℝ} (h : AbelianHeightsNs314 A x) (h' : AbelianHeightsNs314 B y) :
    AbelianHeightsNs314 (A * B) (Fintype.card n * (x * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.1 h'.1), fun i j => ?_⟩
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, x * y := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (h.2 i k) (h'.2 k j) (norm_nonneg _) h.1
    _ = _ := by simp

omit [Fintype n] [DecidableEq n] in
theorem AbelianHeightsNs314.core_arithmetic_prop_lem_12 {A B : Matrix n n ℂ} {x y : ℝ} (h : AbelianHeightsNs314 A x) (h' : AbelianHeightsNs314 B y) : AbelianHeightsNs314 (A - B) (x + y) :=
  ⟨add_nonneg h.1 h'.1, fun i j => (norm_sub_le _ _).trans (add_le_add (h.2 i j) (h'.2 i j))⟩

omit [DecidableEq n] in
theorem AbelianHeightsNs314.matrix_linear_exists_lem_20 {d : (n × n) × (n × n) → ℂ} {Y : Matrix n n ℂ} {T y : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : AbelianHeightsNs314 Y y) : AbelianHeightsNs314 (core_arithmetic_eq_lem_8784 d Y) (Fintype.card (n × n) * (T * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hT h.1), fun i j => ?_⟩
  calc _ ≤ ∑ q : n × n, ‖d ((i, j), q) * Y q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q : n × n, T * y := Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_mul (hd _) (h.2 _ _) (norm_nonneg _) hT
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

omit [Fintype n] [DecidableEq n] in
theorem matrix_abs_eq_zero_lem_12 {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : AbelianHeightsNs314 A 1 :=
  ⟨zero_le_one, fun i j => by rcases h i j with e | e <;> simp [e]⟩

omit [Fintype n] in
theorem matrix_eq_zero_lem_210 (q : n × n) (i j : n) :
    (single q.1 q.2 1 : Matrix n n ℂ) i j = 0 ∨ (single q.1 q.2 1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp

omit [Fintype n] in
theorem matrix_card_norm_eq_zero_lem (i j : n) : (1 : Matrix n n ℂ) i j = 0 ∨ (1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem card_norm_le_of_matrix_lem {d : (n × n) × (n × n) → ℂ} {N : Matrix n n ℂ} {T b : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : AbelianHeightsNs314 N b) (q : n × n) (i j : n) :
    ‖polynomialRingsDef_124 (core_arithmetic_eq_lem_8784 d) N (single q.1 q.2 1) i j‖ ≤ 4 * Fintype.card (n × n) * Fintype.card n * b * T := by
  have hY := matrix_abs_eq_zero_lem_12 (matrix_eq_zero_lem_210 q)
  have := (((h.mul hY).core_arithmetic_prop_lem_12 (hY.mul h)).matrix_linear_exists_lem_20 hT hd).core_arithmetic_prop_lem_12
    ((h.mul (hY.matrix_linear_exists_lem_20 hT hd)).core_arithmetic_prop_lem_12 ((hY.matrix_linear_exists_lem_20 hT hd).mul h))
  exact (this.2 i j).trans_eq (by ring)

variable {X : Type} (𝓡 : Subring (X → ℂ))

def PolynomialRingsRingNs (A : X → Matrix n n ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡

variable {𝓡}

omit [DecidableEq n] in
theorem PolynomialRingsRingNs.mul {A B : X → Matrix n n ℂ} (h : PolynomialRingsRingNs 𝓡 A) (h' : PolynomialRingsRingNs 𝓡 B) : PolynomialRingsRingNs 𝓡 fun x => A x * B x := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j)
  convert this using 1
  funext x
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem PolynomialRingsRingNs.core_arithmetic_prop_lem_12 {A B : X → Matrix n n ℂ} (h : PolynomialRingsRingNs 𝓡 A) (h' : PolynomialRingsRingNs 𝓡 B) : PolynomialRingsRingNs 𝓡 fun x => A x - B x :=
  fun i j => sub_mem (h i j) (h' i j)

omit [DecidableEq n] in
theorem PolynomialRingsRingNs.matrix_linear_exists_lem_20 {d : X → (n × n) × (n × n) → ℂ} {Y : X → Matrix n n ℂ}
    (hd : ∀ e, (fun x => d x e) ∈ 𝓡) (h : PolynomialRingsRingNs 𝓡 Y) : PolynomialRingsRingNs 𝓡 fun x => core_arithmetic_eq_lem_8784 (d x) (Y x) := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun (q : n × n) _ => mul_mem (hd ((i, j), q)) (h q.1 q.2)
  convert this using 1
  funext x
  simp [core_arithmetic_eq_lem_8784]

omit [Fintype n] [DecidableEq n] in
theorem abs_lt_of_matrix_lem_2 {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : PolynomialRingsRingNs 𝓡 fun _ => A := by
  intro i j
  rcases h i j with e | e <;> simp only [e]
  · exact zero_mem 𝓡
  · exact one_mem 𝓡

end mat

variable {g K : ℕ}

abbrev polynomialRingsDef_1182 (g : ℕ) := Fin g ⊕ Fin g
abbrev matrixDef_236 (g : ℕ) := (polynomialRingsDef_1182 g × polynomialRingsDef_1182 g) × (polynomialRingsDef_1182 g × polynomialRingsDef_1182 g)

def matrixDef_724 : Matrix (Fin g) (Fin g) ℂ →ₗ[ℂ] Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ where
  toFun s := fromBlocks 0 s 0 0
  map_add' s t := by simp [fromBlocks_add]
  map_smul' a s := by simp [fromBlocks_smul]

def MatrixLinearNs192 (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ := fromBlocks 1 (-τ) 0 0

theorem matrix_eq_lem_1538 (s : Matrix (Fin g) (Fin g) ℂ) : matrixDef_724 s = fromBlocks 0 s 0 0 := rfl

theorem matrix_eq_lem_1148 (τ s : Matrix (Fin g) (Fin g) ℂ) : MatrixLinearNs192 (τ + s) = MatrixLinearNs192 τ - matrixDef_724 s := by
  rw [eq_sub_iff_add_eq, MatrixLinearNs192, MatrixLinearNs192, matrix_eq_lem_1538, fromBlocks_add]
  simp

theorem matrix_eq_lem_256 (τ σ : Matrix (Fin g) (Fin g) ℂ) : MatrixLinearNs192 τ * MatrixLinearNs192 σ = MatrixLinearNs192 σ := by
  simp [MatrixLinearNs192, fromBlocks_multiply]

theorem matrix_eq_zero_lem_124 (τ s : Matrix (Fin g) (Fin g) ℂ) : MatrixLinearNs192 τ * matrixDef_724 s = matrixDef_724 s := by
  simp [MatrixLinearNs192, matrix_eq_lem_1538, fromBlocks_multiply]

theorem matrix_eq_zero_lem_88 (τ s : Matrix (Fin g) (Fin g) ℂ) : matrixDef_724 s * MatrixLinearNs192 τ = 0 := by
  simp [MatrixLinearNs192, matrix_eq_lem_1538, fromBlocks_multiply]

theorem matrix_eq_zero_lem_26 (s t : Matrix (Fin g) (Fin g) ℂ) : matrixDef_724 s * matrixDef_724 t = 0 := by
  simp [matrix_eq_lem_1538, fromBlocks_multiply]

theorem matrix_eq_zero_lem_178 (i j : polynomialRingsDef_1182 g) : MatrixLinearNs192 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 0 ∨
    MatrixLinearNs192 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 1 := by
  rcases i with i | i <;> rcases j with j | j
  · exact matrix_card_norm_eq_zero_lem i j
  all_goals simp [MatrixLinearNs192]

theorem matrix_abs_lt_lem_4 {s : Matrix (Fin g) (Fin g) ℂ} {x : ℝ} (h : AbelianHeightsNs314 s x) : AbelianHeightsNs314 (matrixDef_724 s) x := by
  refine ⟨h.1, ?_⟩
  rintro (i | i) (j | j) <;> simp [matrix_eq_lem_1538, h.1, h.2]

theorem polynomial_rings_eq_of_matrix_lem_136 {X : Type} {𝓡 : Subring (X → ℂ)} {s : X → Matrix (Fin g) (Fin g) ℂ} (h : PolynomialRingsRingNs 𝓡 s) :
    PolynomialRingsRingNs 𝓡 fun x => matrixDef_724 (s x) := by
  rintro (i | i) (j | j)
  · exact zero_mem 𝓡
  · exact h i j
  · exact zero_mem 𝓡
  · exact zero_mem 𝓡

theorem matrix_abs_le_of_sum_lem (y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m) :
    ∃ y' : Matrix (Fin g) (Fin g) ℝ, y * y' = 1 ∧ y' * y = 1 ∧ ∀ a b, |y' a b| ≤ 1 / c := by
  have hs : ∀ (m : Fin g → ℝ) a, c * m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m := fun m a =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => m a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hc.le).trans (h m)
  have diff_det_eq_of_matrix_lem_6 : IsUnit y.det := by
    refine Ne.isUnit fun h0 => ?_
    obtain ⟨m, hm, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hm
    funext a
    have := hs m a
    rw [hz, dotProduct_zero] at this
    have h2 : m a ^ 2 ≤ 0 := by
      by_contra h3
      nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  refine ⟨y⁻¹, mul_nonsing_inv y diff_det_eq_of_matrix_lem_6, nonsing_inv_mul y diff_det_eq_of_matrix_lem_6, fun a b => ?_⟩
  have e : (y⁻¹ *ᵥ Pi.single b 1) ⬝ᵥ y *ᵥ (y⁻¹ *ᵥ Pi.single b 1) = y⁻¹ b b := by
    rw [mulVec_mulVec, mul_nonsing_inv y diff_det_eq_of_matrix_lem_6, one_mulVec, dotProduct_single]
    simp
  have h1 := hs (y⁻¹ *ᵥ Pi.single b 1) a
  have h2 := hs (y⁻¹ *ᵥ Pi.single b 1) b
  rw [e] at h1 h2
  simp only [mulVec_single_one, col_apply] at h1 h2
  have h3 : c * y⁻¹ b b ≤ 1 := by
    by_contra h4
    have : 0 < y⁻¹ b b := by
      by_contra h5
      nlinarith
    nlinarith
  rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, ← sq_le_one_iff_abs_le_one]
  nlinarith

theorem card_exists_of_matrix_abs_lem (d : matrixDef_236 g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℝ) (hc : 0 < c)
    (core_arithmetic_eq_of_has_deriv_lem_2 : ∀ a b, |(τ a b).re| ≤ 1)
    (core_arithmetic_eq_of_has_deriv_lem : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m)
    (h : CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 fun e => (d e : ℂ)) (MatrixLinearNs192 τ)) :
    ∃ N, AbelianHeightsNs314 N (1 + Fintype.card (polynomialRingsDef_1182 g) * (Fintype.card (polynomialRingsDef_1182 g) * (3 * (1 / c)) * 2)) ∧
      ∀ Y, polynomialRingsDef_124 (core_arithmetic_eq_lem_8784 fun e => (d e : ℂ)) (matrixDef_724 τ) Y = polynomialRingsDef_124 (core_arithmetic_eq_lem_8784 fun e => (d e : ℂ)) N Y := by
  obtain ⟨y', h1, h2, h3⟩ := matrix_abs_le_of_sum_lem _ c hc core_arithmetic_eq_of_has_deriv_lem
  let x : Matrix (Fin g) (Fin g) ℂ := (τ.map Complex.re).map Complex.ofRealHom
  let H : Matrix (Fin g) (Fin g) ℂ := Complex.I • (τ.map Complex.im).map Complex.ofRealHom
  let H' : Matrix (Fin g) (Fin g) ℂ := (-Complex.I) • y'.map Complex.ofRealHom
  have hH : H * H' = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h1]
    simp
  have h_lt_hyp_1960 : H' * H = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h2]
    simp
  have e1 : τ = x + H := by
    ext a b
    simp [x, H, mul_comm Complex.I]
  have e2 : (starRingEnd ℂ).mapMatrix (MatrixLinearNs192 τ) = MatrixLinearNs192 (x + -H) := by
    ext (a | a) (b | b)
    · simp [MatrixLinearNs192, one_apply, apply_ite]
    · apply Complex.ext <;> simp [MatrixLinearNs192, x, H]
    · simp [MatrixLinearNs192]
    · simp [MatrixLinearNs192]
  have h' := polynomial_rings_prop_lem_1100 _ (starRingEnd ℂ).mapMatrix (fun Y => by ext a b; simp)
    (fun Y => by ext a b; simp [core_arithmetic_eq_lem_8784]) _ h
  rw [e2] at h'
  let G : Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ := fromBlocks 0 0 H' 0
  have g1 : matrixDef_724 H * G = MatrixLinearNs192 0 := by simp [G, MatrixLinearNs192, matrix_eq_lem_1538, fromBlocks_multiply, hH]
  have g2 : G * matrixDef_724 H = 1 - MatrixLinearNs192 0 := by
    rw [eq_sub_iff_add_eq, ← fromBlocks_one]
    simp [G, MatrixLinearNs192, matrix_eq_lem_1538, fromBlocks_multiply, h_lt_hyp_1960, fromBlocks_add]
  have linear_recurrence_eq_lem_486 := matrix_eq_lem_256 0 x
  have linear_recurrence_eq_lem_500 := matrix_eq_lem_256 x 0
  have linear_recurrence_eq_lem_320 := matrix_eq_zero_lem_124 0 H
  have hz := polynomial_rings_eq_zero_lem_480 _ (MatrixLinearNs192 τ) (MatrixLinearNs192 (x + -H)) G ((1 - MatrixLinearNs192 x) * G * MatrixLinearNs192 x + matrixDef_724 H) (matrix_eq_lem_256 _ _) (matrix_eq_lem_256 _ _)
    (by
      rw [e1, matrix_eq_lem_1148, matrix_eq_lem_1148, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - MatrixLinearNs192 x) * g2) - g1 * (MatrixLinearNs192 x + matrixDef_724 H) - linear_recurrence_eq_lem_486 - linear_recurrence_eq_lem_500 - linear_recurrence_eq_lem_320)
    (by
      rw [e1, matrix_eq_lem_1148, matrix_eq_lem_1148, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - MatrixLinearNs192 x) * g2) - g1 * (MatrixLinearNs192 x - matrixDef_724 H) - linear_recurrence_eq_lem_486 - linear_recurrence_eq_lem_500 + linear_recurrence_eq_lem_320) h h'
  have artin_galois_eq_lem_2998 : AbelianHeightsNs314 (matrixDef_724 x) 1 := matrix_abs_lt_lem_4 ⟨zero_le_one, fun a b => by simpa [x] using core_arithmetic_eq_of_has_deriv_lem_2 a b⟩
  have h_step_hyp_5776 : AbelianHeightsNs314 (MatrixLinearNs192 x) (1 + 1) := by
    rw [← zero_add x, matrix_eq_lem_1148]
    exact (matrix_abs_eq_zero_lem_12 matrix_eq_zero_lem_178).core_arithmetic_prop_lem_12 artin_galois_eq_lem_2998
  have bG : AbelianHeightsNs314 G (1 / c) := by
    refine ⟨by positivity, ?_⟩
    rintro (a | a) (b | b)
    · simp [G, hc.le]
    · simp [G, hc.le]
    · simpa [G, H'] using h3 a b
    · simp [G, hc.le]
  refine ⟨matrixDef_724 x - (1 - MatrixLinearNs192 x) * G * MatrixLinearNs192 x, ?_, fun Y => ?_⟩
  · have := artin_galois_eq_lem_2998.core_arithmetic_prop_lem_12 (((((matrix_abs_eq_zero_lem_12 matrix_card_norm_eq_zero_lem).core_arithmetic_prop_lem_12 h_step_hyp_5776)).mul bG).mul h_step_hyp_5776)
    convert this using 1
    ring
  · have : matrixDef_724 τ = (matrixDef_724 x - (1 - MatrixLinearNs192 x) * G * MatrixLinearNs192 x) + ((1 - MatrixLinearNs192 x) * G * MatrixLinearNs192 x + matrixDef_724 H) := by
      rw [e1, map_add]
      abel
    rw [this, map_add, LinearMap.add_apply, hz, add_zero]

theorem matrix_sum_eq_lem_206 (w : Fin K → Fin g → ℤ) (s : Fin K → ℂ) :
    tau_2 w s = ∑ j, s j • Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ) := by
  ext a b
  simp [tau_2, Matrix.sum_apply]

theorem abs_exists_lem_250 (w : Fin K → Fin g → ℤ) (s t : Fin K → ℂ) : tau_2 w (s + t) = tau_2 w s + tau_2 w t := by
  simp only [matrix_sum_eq_lem_206, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem abs_sum_eq_zero_lem_8 (w : Fin K → Fin g → ℤ) (c : ℝ) (hc : 0 < c) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ (d : matrixDef_236 g → ℤ) (T : ℝ), 1 ≤ T → (∀ e, |(d e : ℝ)| ≤ T) → ∃ A : matrixDef_236 g → Fin K → ℤ,
      (∀ k j, |(A k j : ℝ)| ≤ c₁ * T) ∧
      (∀ s ζ, matrix_linear_prop_of_mvpoly_poly_lem_16 A s = 0 → CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 fun e => (d e : ℂ)) (MatrixLinearNs192 (tau_2 w ζ)) →
        CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 fun e => (d e : ℂ)) (MatrixLinearNs192 (tau_2 w (ζ + s)))) ∧
      ∀ ζ, (∀ a b, |(tau_2 w ζ a b).re| ≤ 1) →
        (∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ (tau_2 w ζ).map Complex.im *ᵥ m) →
        CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 fun e => (d e : ℂ)) (MatrixLinearNs192 (tau_2 w ζ)) → ‖matrix_linear_prop_of_mvpoly_poly_lem_16 A ζ‖ ≤ c₁ * T := by
  let W : Fin K → Matrix (Fin g) (Fin g) ℂ := fun j => Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ)
  obtain ⟨b₁, hb₁, hW⟩ : ∃ b₁ : ℝ, 0 ≤ b₁ ∧ ∀ j a b, ‖W j a b‖ ≤ b₁ :=
    ⟨‖fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2‖, norm_nonneg _, fun j a b =>
      norm_le_pi_norm (fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2) (j, a, b)⟩
  obtain ⟨b₂, hb₂, artin_galois_le_lem_2990⟩ : ∃ b₂ : ℝ, 0 ≤ b₂ ∧
    1 + Fintype.card (polynomialRingsDef_1182 g) * (Fintype.card (polynomialRingsDef_1182 g) * (3 * (1 / c)) * 2) = b₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨n₀, hn₀, en⟩ : ∃ n₀ : ℝ, 0 ≤ n₀ ∧
    4 * Fintype.card (polynomialRingsDef_1182 g × polynomialRingsDef_1182 g) * Fintype.card (polynomialRingsDef_1182 g) = n₀ := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ n₀ * b₁ := by positivity
  have p2 : 0 ≤ n₀ * b₂ := by positivity
  refine ⟨1 + n₀ * b₁ + n₀ * b₂, by linarith, fun d T hT hd => ?_⟩
  have val_fld_2864 : 0 ≤ T := by linarith
  have hd' : ∀ e, ‖(d e : ℂ)‖ ≤ T := fun e => by simpa [Complex.norm_intCast] using hd e
  have hint : ∀ (k : matrixDef_236 g) j, ∃ z : ℤ, (z : ℂ) =
      polynomialRingsDef_124 (core_arithmetic_eq_lem_8784 fun e => (d e : ℂ)) (matrixDef_724 (W j)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro k j
    let 𝓡 : Subring (Unit → ℂ) := (Int.castRingHom (Unit → ℂ)).range
    have a1 : PolynomialRingsRingNs 𝓡 fun _ => matrixDef_724 (W j) := polynomial_rings_eq_of_matrix_lem_136 fun a b => ⟨w j a * w j b, by funext u; simp [W]⟩
    have a2 : PolynomialRingsRingNs 𝓡 fun _ => (single k.1.1 k.1.2 1 : Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ) := abs_lt_of_matrix_lem_2 (matrix_eq_zero_lem_210 k.1)
    have a3 : ∀ e, (fun _ : Unit => (d e : ℂ)) ∈ 𝓡 := fun e => ⟨d e, rfl⟩
    obtain ⟨z, hz⟩ := (PolynomialRingsRingNs.matrix_linear_exists_lem_20 a3 ((a1.mul a2).core_arithmetic_prop_lem_12 (a2.mul a1))).core_arithmetic_prop_lem_12
      ((a1.mul (PolynomialRingsRingNs.matrix_linear_exists_lem_20 a3 a2)).core_arithmetic_prop_lem_12 ((PolynomialRingsRingNs.matrix_linear_exists_lem_20 a3 a2).mul a1)) k.2.1 k.2.2
    exact ⟨z, congrFun hz ()⟩
  choose A hA using hint
  have hl : ∀ s k, matrix_linear_prop_of_mvpoly_poly_lem_16 A s k =
      polynomialRingsDef_124 (core_arithmetic_eq_lem_8784 fun e => (d e : ℂ)) (matrixDef_724 (tau_2 w s)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro s k
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, hA, matrix_sum_eq_lem_206, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨A, fun k j => ?_, fun s ζ hs h => ?_, fun ζ h1 h2 h3 => ?_⟩
  · have := card_norm_le_of_matrix_lem val_fld_2864 hd' (matrix_abs_lt_lem_4 (s := W j) ⟨hb₁, hW j⟩) k.1 k.2.1 k.2.2
    rw [← hA, Complex.norm_intCast, en] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) val_fld_2864)
  · rw [abs_exists_lem_250, matrix_eq_lem_1148]
    refine polynomial_rings_prop_lem_1542 _ _ _ (matrix_eq_zero_lem_26 _ _) (matrix_eq_zero_lem_124 _ _) (matrix_eq_zero_lem_88 _ _) ?_ h
    refine polynomial_rings_prop_of_matrix_lem _ (fun Y Y' a b => by rw [map_add, a, b, add_zero])
      (fun a Y b => by rw [map_smul, b, smul_zero]) (map_zero _) fun q => ?_
    ext i j
    exact (hl s (q, (i, j))).symm.trans (congrFun hs _)
  · obtain ⟨N, hN, e⟩ := card_exists_of_matrix_abs_lem d _ c hc h1 h2 h3
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [hl, e]
    have := card_norm_le_of_matrix_lem val_fld_2864 hd' hN k.1 k.2.1 k.2.2
    rw [en, artin_galois_le_lem_2990] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) val_fld_2864)

theorem mvpoly_poly_iff_lem_74 (w : Fin K → Fin g → ℤ) :
    ∃ R : Fin 3 × matrixDef_236 g → MvPolynomial (matrixDef_236 g ⊕ Fin K) ℂ,
      ∀ d ζ, MatrixLinearNs100 R d ζ ↔ CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 d) (MatrixLinearNs192 (tau_2 w ζ)) := by
  let ev : MvPolynomial (matrixDef_236 g ⊕ Fin K) ℂ →+* ((matrixDef_236 g → ℂ) × (Fin K → ℂ) → ℂ) :=
    RingHom.pi fun x => MvPolynomial.eval (Sum.elim x.1 x.2)
  have a0 : ∀ e, (fun x : (matrixDef_236 g → ℂ) × (Fin K → ℂ) => x.1 e) ∈ ev.range := fun e =>
    ⟨MvPolynomial.X (Sum.inl e), by funext x; simp [ev]⟩
  have a1 : PolynomialRingsRingNs ev.range fun x => MatrixLinearNs192 (tau_2 w x.2) := by
    have : PolynomialRingsRingNs ev.range fun x => MatrixLinearNs192 0 - matrixDef_724 (tau_2 w x.2) := (abs_lt_of_matrix_lem_2 matrix_eq_zero_lem_178).core_arithmetic_prop_lem_12 (polynomial_rings_eq_of_matrix_lem_136 fun a b =>
      ⟨∑ j, MvPolynomial.X (Sum.inr j) * MvPolynomial.C ((w j a : ℂ) * (w j b : ℂ)), by
        funext x
        simp [ev, tau_2]⟩)
    simpa only [← matrix_eq_lem_1148, zero_add] using this
  have a2 := (abs_lt_of_matrix_lem_2 matrix_card_norm_eq_zero_lem).core_arithmetic_prop_lem_12 a1
  have a3 : ∀ q : polynomialRingsDef_1182 g × polynomialRingsDef_1182 g, PolynomialRingsRingNs ev.range fun _ => (single q.1 q.2 1 : Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ) :=
    fun q => abs_lt_of_matrix_lem_2 (matrix_eq_zero_lem_210 q)
  choose MatrixLinearNs1918 h0 using fun k : matrixDef_236 g =>
    (a1.mul (PolynomialRingsRingNs.matrix_linear_exists_lem_20 a0 ((a3 k.1).core_arithmetic_prop_lem_12 ((a1.mul (a3 k.1)).mul a2)))).mul a2 k.2.1 k.2.2
  choose ArtinGaloisNs1956 h1 using fun k : matrixDef_236 g => a1.mul (PolynomialRingsRingNs.matrix_linear_exists_lem_20 a0 ((a2.mul (a3 k.1)).mul a1)) k.2.1 k.2.2
  choose ArtinGaloisNs2232 h2 using fun k : matrixDef_236 g => (PolynomialRingsRingNs.matrix_linear_exists_lem_20 a0 ((a2.mul (a3 k.1)).mul a1)).mul a2 k.2.1 k.2.2
  refine ⟨fun l => ![MatrixLinearNs1918 l.2, ArtinGaloisNs1956 l.2, ArtinGaloisNs2232 l.2] l.1, fun d ζ => ?_⟩
  rw [polynomial_rings_iff_lem_564 _ _ (matrix_eq_lem_256 _ _)]
  constructor
  · intro h
    refine polynomial_rings_prop_of_matrix_lem _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q => ⟨?_, ?_, ?_⟩
    · have e : Y + Y' - MatrixLinearNs192 (tau_2 w ζ) * (Y + Y') * (1 - MatrixLinearNs192 (tau_2 w ζ)) =
          (Y - MatrixLinearNs192 (tau_2 w ζ) * Y * (1 - MatrixLinearNs192 (tau_2 w ζ))) +
            (Y' - MatrixLinearNs192 (tau_2 w ζ) * Y' * (1 - MatrixLinearNs192 (tau_2 w ζ))) := by noncomm_ring
      rw [e]
      simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
    · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero,
        and_self]
    · ext i j
      exact (congrFun (h0 (q, (i, j))) (d, ζ)).symm.trans (h (0, (q, (i, j))))
    · ext i j
      exact (congrFun (h1 (q, (i, j))) (d, ζ)).symm.trans (h (1, (q, (i, j))))
    · ext i j
      exact (congrFun (h2 (q, (i, j))) (d, ζ)).symm.trans (h (2, (q, (i, j))))
  · rintro h ⟨l, k⟩
    have := h (single k.1.1 k.1.2 1)
    fin_cases l
    · exact (congrFun (h0 k) (d, ζ)).trans (congrFun (congrFun this.1 _) _)
    · exact (congrFun (h1 k) (d, ζ)).trans (congrFun (congrFun this.2.1 _) _)
    · exact (congrFun (h2 k) (d, ζ)).trans (congrFun (congrFun this.2.2 _) _)

end MatrixLinearNs2372.Count2.PolynomialRingsNs410
