import Proofs.MvPolynomial.MvpolyMatrixComplex32

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs20.aux_sym_1701
open Matrix

section ring
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜]

def aux_sym_7328 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) : Prop := ∀ Y,
  (U * Y * (1 - U) = 0 → U * φ Y * (1 - U) = 0) ∧
  (U * Y = 0 ∧ Y * (1 - U) = 0 → U * φ Y = 0 ∧ φ Y * (1 - U) = 0)

def aux_sym_1126 (φ : 𝒜 →ₗ[ℂ] 𝒜) : 𝒜 →ₗ[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.mk₂ ℂ (fun N Y => φ (N * Y - Y * N) - (N * φ Y - φ Y * N))
    (fun N N' Y => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])
    (fun N Y Y' => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])

theorem eq_of_linear_map_complex_lem_6 (φ : 𝒜 →ₗ[ℂ] 𝒜) (N Y : 𝒜) :
    aux_sym_1126 φ N Y = φ (N * Y - Y * N) - (N * φ Y - φ Y * N) := rfl

theorem aux_sym_8482 {x : 𝒜} (h : x + x = 0) : x = 0 := by
  have : x = (2⁻¹ : ℂ) • (x + x) := by
    rw [← two_smul ℂ x, smul_smul]
    norm_num
  rw [this, h, smul_zero]

theorem of_linear_map_complex_lem_18 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U E : 𝒜) (hE : E * E = 0) (h_step_37940 : U * E = E) (h_step_2323 : E * U = 0)
    (hc : ∀ Y, aux_sym_1126 φ E Y = 0) (h : aux_sym_7328 φ U) : aux_sym_7328 φ (U - E) := by
  have hb : ∀ Y, φ (E * Y - Y * E) = E * φ Y - φ Y * E := fun Y => sub_eq_zero.1 (hc Y)
  have h1 : ∀ Y, φ (E * Y * E) = E * φ Y * E := by
    intro Y
    have a := hb (E * Y - Y * E)
    have e : E * (E * Y - Y * E) - (E * Y - Y * E) * E = -(E * Y * E + E * Y * E) := by
      linear_combination (norm := noncomm_ring) hE * Y + Y * hE
    rw [e, map_neg, map_add, hb] at a
    refine sub_eq_zero.1 (aux_sym_8482 ?_)
    linear_combination (norm := noncomm_ring) -a - hE * φ Y - φ Y * hE
  have h2 : ∀ Y, φ ((1 - E) * Y * (1 + E)) = (1 - E) * φ Y * (1 + E) := by
    intro Y
    have e : (1 - E) * Y * (1 + E) = Y - (E * Y - Y * E) - E * Y * E := by noncomm_ring
    rw [e, map_sub, map_sub, hb, h1]
    noncomm_ring
  have e1 : U - E = U * (1 - E) := by linear_combination (norm := noncomm_ring) h_step_37940
  have e2 : 1 - (U - E) = (1 + E) * (1 - U) := by linear_combination (norm := noncomm_ring) h_step_2323
  intro Y
  obtain ⟨a, b⟩ := h ((1 - E) * Y * (1 + E))
  rw [h2] at a b
  rw [e2, e1]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := a (by linear_combination (norm := noncomm_ring) k)
    linear_combination (norm := noncomm_ring) this
  · obtain ⟨aux_sym_8407, aux_sym_6691⟩ := b ⟨by linear_combination (norm := noncomm_ring) k.1 * (1 + E),
      by linear_combination (norm := noncomm_ring) (1 - E) * k.2⟩
    exact ⟨by linear_combination (norm := noncomm_ring) aux_sym_8407 * (1 - E) + U * (1 - E) * φ Y * hE,
      by linear_combination (norm := noncomm_ring) (1 + E) * aux_sym_6691 + hE * (φ Y * (1 + E) * (1 - U))⟩

theorem of_linear_map_ring_hom_lem (φ : 𝒜 →ₗ[ℂ] 𝒜) (σ : 𝒜 →+* 𝒜) (hσ : ∀ Y, σ (σ Y) = Y) (hφ : ∀ Y, φ (σ Y) = σ (φ Y))
    (U : 𝒜) (h : aux_sym_7328 φ U) : aux_sym_7328 φ (σ U) := by
  intro Y
  obtain ⟨a, b⟩ := h (σ Y)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := congrArg σ (a (by simpa [hσ] using congrArg σ k))
    simpa [hσ, hφ] using this
  · obtain ⟨aux_sym_8407, aux_sym_6691⟩ := b ⟨by simpa [hσ] using congrArg σ k.1, by simpa [hσ] using congrArg σ k.2⟩
    exact ⟨by simpa [hσ, hφ] using congrArg σ aux_sym_8407, by simpa [hσ, hφ] using congrArg σ aux_sym_6691⟩

theorem eq_zero_of_linear_map_complex_lem_12 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U U' G N : 𝒜) (hU : U * U = U) (hU' : U' * U' = U')
    (ha : 1 + N = (1 - U) * G * U') (hb : 1 - N = -((1 - U') * G * U)) (h : aux_sym_7328 φ U) (h' : aux_sym_7328 φ U')
    (Y : 𝒜) : aux_sym_1126 φ N Y = 0 := by
  have u1 : U * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(hU * (G * U'))
  have aux_sym_8753 : (1 - N) * (1 - U) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) ((1 - U') * G) * hU
  have aux_sym_10939 : U' * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) hU' * (G * U)
  have u4 : (1 + N) * (1 - U') = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * hU')
  obtain ⟨p1, p2⟩ := (h ((1 + N) * Y * (1 - N))).2
    ⟨by linear_combination (norm := noncomm_ring) u1 * (Y * (1 - N)),
      by linear_combination (norm := noncomm_ring) ((1 + N) * Y) * aux_sym_8753⟩
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := (h' ((1 - N) * Y * (1 + N))).2
    ⟨by linear_combination (norm := noncomm_ring) aux_sym_10939 * (Y * (1 + N)),
      by linear_combination (norm := noncomm_ring) ((1 - N) * Y) * u4⟩
  have r1 := (h ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) u1 * (Y * (1 + N) * (1 - U)) + (U * (1 - N) * Y) * aux_sym_8753)
  have r2 := (h' ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) aux_sym_10939 * (Y * (1 - N) * (1 - U')) + (U' * (1 + N) * Y) * u4)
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
  generalize φ ((1 + N) * Y * (1 - N)) = aux_sym_10725 at *
  generalize φ ((1 - N) * Y * (1 + N)) = aux_sym_8426 at *
  generalize φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) = aux_sym_8455 at *
  have a1 : (1 - N) * aux_sym_10725 = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * p1)
  have a2 : aux_sym_10725 * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) p2 * (G * U')
  have aux_sym_8407 : (1 + N) * aux_sym_8426 = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) ((1 - U) * G) * aux_sym_1323
  have aux_sym_6691 : aux_sym_8426 * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(aux_sym_1492 * (G * U))
  have c1 : (1 - N) * aux_sym_8455 * (1 + N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * r1 * (G * U'))
  have c2 : (1 + N) * aux_sym_8455 * (1 - N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * r2 * (G * U))
  have aux_sym_10146 : N * aux_sym_8455 - aux_sym_8455 * N = 0 := aux_sym_8482 (by linear_combination (norm := noncomm_ring) c2 - c1)
  refine aux_sym_8482 (aux_sym_8482 ?_)
  rw [eq_of_linear_map_complex_lem_6]
  linear_combination (norm := noncomm_ring) e2 + e2 - N * e1 + e1 * N + a1 + a2 - aux_sym_8407 - aux_sym_6691 - aux_sym_10146

theorem aux_iff_lem_2092 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) (hU : U * U = U) : aux_sym_7328 φ U ↔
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

def aux_decl_635 (d : (n × n) × (n × n) → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j => ∑ q : n × n, d ((i, j), q) * Y q.1 q.2
  map_add' Y Y' := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm]

theorem aux_lem_191 (P : Matrix n n ℂ → Prop) (aux_sym_1264 : ∀ Y Y', P Y → P Y' → P (Y + Y'))
    (aux_sym_4595 : ∀ (a : ℂ) Y, P Y → P (a • Y)) (h0 : P 0) (h : ∀ q : n × n, P (single q.1 q.2 1))
    (Y : Matrix n n ℂ) : P Y := by
  refine Matrix.induction_on' Y h0 aux_sym_1264 fun i j x => ?_
  have := aux_sym_4595 x _ (h (i, j))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

def aux_sym_5701 (A : Matrix n n ℂ) (x : ℝ) : Prop := 0 ≤ x ∧ ∀ i j, ‖A i j‖ ≤ x

omit [DecidableEq n] in
theorem aux_sym_5701.mul {A B : Matrix n n ℂ} {x y : ℝ} (h : aux_sym_5701 A x) (h' : aux_sym_5701 B y) :
    aux_sym_5701 (A * B) (Fintype.card n * (x * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.1 h'.1), fun i j => ?_⟩
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, x * y := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (h.2 i k) (h'.2 k j) (norm_nonneg _) h.1
    _ = _ := by simp

omit [Fintype n] [DecidableEq n] in
theorem aux_sym_5701.aux_sym_60 {A B : Matrix n n ℂ} {x y : ℝ} (h : aux_sym_5701 A x) (h' : aux_sym_5701 B y) : aux_sym_5701 (A - B) (x + y) :=
  ⟨add_nonneg h.1 h'.1, fun i j => (norm_sub_le _ _).trans (add_le_add (h.2 i j) (h'.2 i j))⟩

omit [DecidableEq n] in
theorem aux_sym_5701.aux_sym_387 {d : (n × n) × (n × n) → ℂ} {Y : Matrix n n ℂ} {T y : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : aux_sym_5701 Y y) : aux_sym_5701 (aux_decl_635 d Y) (Fintype.card (n × n) * (T * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hT h.1), fun i j => ?_⟩
  calc _ ≤ ∑ q : n × n, ‖d ((i, j), q) * Y q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q : n × n, T * y := Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_mul (hd _) (h.2 _ _) (norm_nonneg _) hT
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

omit [Fintype n] [DecidableEq n] in
theorem of_matrix_complex_lem_97 {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : aux_sym_5701 A 1 :=
  ⟨zero_le_one, fun i j => by rcases h i j with e | e <;> simp [e]⟩

omit [Fintype n] in
theorem matrix_complex_eq_zero_lem_10 (q : n × n) (i j : n) :
    (single q.1 q.2 1 : Matrix n n ℂ) i j = 0 ∨ (single q.1 q.2 1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp

omit [Fintype n] in
theorem matrix_complex_eq_zero_lem_18 (i j : n) : (1 : Matrix n n ℂ) i j = 0 ∨ (1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem norm_card_le_of_matrix_lem {d : (n × n) × (n × n) → ℂ} {N : Matrix n n ℂ} {T b : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : aux_sym_5701 N b) (q : n × n) (i j : n) :
    ‖aux_sym_1126 (aux_decl_635 d) N (single q.1 q.2 1) i j‖ ≤ 4 * Fintype.card (n × n) * Fintype.card n * b * T := by
  have hY := of_matrix_complex_lem_97 (matrix_complex_eq_zero_lem_10 q)
  have := (((h.mul hY).aux_sym_60 (hY.mul h)).aux_sym_387 hT hd).aux_sym_60
    ((h.mul (hY.aux_sym_387 hT hd)).aux_sym_60 ((hY.aux_sym_387 hT hd).mul h))
  exact (this.2 i j).trans_eq (by ring)

variable {X : Type} (𝓡 : Subring (X → ℂ))

def aux_sym_5904 (A : X → Matrix n n ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡

variable {𝓡}

omit [DecidableEq n] in
theorem aux_sym_5904.mul {A B : X → Matrix n n ℂ} (h : aux_sym_5904 𝓡 A) (h' : aux_sym_5904 𝓡 B) : aux_sym_5904 𝓡 fun x => A x * B x := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j)
  convert this using 1
  funext x
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem aux_sym_5904.aux_sym_60 {A B : X → Matrix n n ℂ} (h : aux_sym_5904 𝓡 A) (h' : aux_sym_5904 𝓡 B) : aux_sym_5904 𝓡 fun x => A x - B x :=
  fun i j => sub_mem (h i j) (h' i j)

omit [DecidableEq n] in
theorem aux_sym_5904.aux_sym_387 {d : X → (n × n) × (n × n) → ℂ} {Y : X → Matrix n n ℂ}
    (hd : ∀ e, (fun x => d x e) ∈ 𝓡) (h : aux_sym_5904 𝓡 Y) : aux_sym_5904 𝓡 fun x => aux_decl_635 (d x) (Y x) := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun (q : n × n) _ => mul_mem (hd ((i, j), q)) (h q.1 q.2)
  convert this using 1
  funext x
  simp [aux_decl_635]

omit [Fintype n] [DecidableEq n] in
theorem of_matrix_complex_lem_71 {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : aux_sym_5904 𝓡 fun _ => A := by
  intro i j
  rcases h i j with e | e <;> simp only [e]
  · exact zero_mem 𝓡
  · exact one_mem 𝓡

end mat

variable {g K : ℕ}

abbrev aux_sym_10340 (g : ℕ) := Fin g ⊕ Fin g
abbrev aux_sym_2563 (g : ℕ) := (aux_sym_10340 g × aux_sym_10340 g) × (aux_sym_10340 g × aux_sym_10340 g)

def aux_sym_8258 : Matrix (Fin g) (Fin g) ℂ →ₗ[ℂ] Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ where
  toFun s := fromBlocks 0 s 0 0
  map_add' s t := by simp [fromBlocks_add]
  map_smul' a s := by simp [fromBlocks_smul]

def aux_sym_604 (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ := fromBlocks 1 (-τ) 0 0

theorem aux_sym_5707 (s : Matrix (Fin g) (Fin g) ℂ) : aux_sym_8258 s = fromBlocks 0 s 0 0 := rfl

theorem eq_of_matrix_complex_lem_116 (τ s : Matrix (Fin g) (Fin g) ℂ) : aux_sym_604 (τ + s) = aux_sym_604 τ - aux_sym_8258 s := by
  rw [eq_sub_iff_add_eq, aux_sym_604, aux_sym_604, aux_sym_5707, fromBlocks_add]
  simp

theorem eq_of_matrix_complex_lem_17 (τ σ : Matrix (Fin g) (Fin g) ℂ) : aux_sym_604 τ * aux_sym_604 σ = aux_sym_604 σ := by
  simp [aux_sym_604, fromBlocks_multiply]

theorem eq_of_matrix_complex_lem_138 (τ s : Matrix (Fin g) (Fin g) ℂ) : aux_sym_604 τ * aux_sym_8258 s = aux_sym_8258 s := by
  simp [aux_sym_604, aux_sym_5707, fromBlocks_multiply]

theorem eq_zero_of_matrix_complex_lem_6 (τ s : Matrix (Fin g) (Fin g) ℂ) : aux_sym_8258 s * aux_sym_604 τ = 0 := by
  simp [aux_sym_604, aux_sym_5707, fromBlocks_multiply]

theorem eq_zero_of_matrix_complex_lem (s t : Matrix (Fin g) (Fin g) ℂ) : aux_sym_8258 s * aux_sym_8258 t = 0 := by
  simp [aux_sym_5707, fromBlocks_multiply]

theorem matrix_complex_eq_zero_lem_8 (i j : aux_sym_10340 g) : aux_sym_604 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 0 ∨
    aux_sym_604 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 1 := by
  rcases i with i | i <;> rcases j with j | j
  · exact matrix_complex_eq_zero_lem_18 i j
  all_goals simp [aux_sym_604]

theorem of_matrix_complex_lem_4 {s : Matrix (Fin g) (Fin g) ℂ} {x : ℝ} (h : aux_sym_5701 s x) : aux_sym_5701 (aux_sym_8258 s) x := by
  refine ⟨h.1, ?_⟩
  rintro (i | i) (j | j) <;> simp [aux_sym_5707, h.1, h.2]

theorem of_matrix_subring_lem_2 {X : Type} {𝓡 : Subring (X → ℂ)} {s : X → Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_5904 𝓡 s) :
    aux_sym_5904 𝓡 fun x => aux_sym_8258 (s x) := by
  rintro (i | i) (j | j)
  · exact zero_mem 𝓡
  · exact h i j
  · exact zero_mem 𝓡
  · exact zero_mem 𝓡

theorem of_matrix_lem_149 (y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m) :
    ∃ y' : Matrix (Fin g) (Fin g) ℝ, y * y' = 1 ∧ y' * y = 1 ∧ ∀ a b, |y' a b| ≤ 1 / c := by
  have hs : ∀ (m : Fin g → ℝ) a, c * m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m := fun m a =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => m a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hc.le).trans (h m)
  have aux_sym_6395 : IsUnit y.det := by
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
  refine ⟨y⁻¹, mul_nonsing_inv y aux_sym_6395, nonsing_inv_mul y aux_sym_6395, fun a b => ?_⟩
  have e : (y⁻¹ *ᵥ Pi.single b 1) ⬝ᵥ y *ᵥ (y⁻¹ *ᵥ Pi.single b 1) = y⁻¹ b b := by
    rw [mulVec_mulVec, mul_nonsing_inv y aux_sym_6395, one_mulVec, dotProduct_single]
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

theorem complex_card_eq_of_matrix_lem (d : aux_sym_2563 g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℝ) (hc : 0 < c)
    (aux_sym_8919 : ∀ a b, |(τ a b).re| ≤ 1)
    (aux_sym_6739 : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m)
    (h : aux_sym_7328 (aux_decl_635 fun e => (d e : ℂ)) (aux_sym_604 τ)) :
    ∃ N, aux_sym_5701 N (1 + Fintype.card (aux_sym_10340 g) * (Fintype.card (aux_sym_10340 g) * (3 * (1 / c)) * 2)) ∧
      ∀ Y, aux_sym_1126 (aux_decl_635 fun e => (d e : ℂ)) (aux_sym_8258 τ) Y = aux_sym_1126 (aux_decl_635 fun e => (d e : ℂ)) N Y := by
  obtain ⟨y', h1, h2, h3⟩ := of_matrix_lem_149 _ c hc aux_sym_6739
  let x : Matrix (Fin g) (Fin g) ℂ := (τ.map Complex.re).map Complex.ofRealHom
  let H : Matrix (Fin g) (Fin g) ℂ := Complex.I • (τ.map Complex.im).map Complex.ofRealHom
  let H' : Matrix (Fin g) (Fin g) ℂ := (-Complex.I) • y'.map Complex.ofRealHom
  have hH : H * H' = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h1]
    simp
  have h_step_47210 : H' * H = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h2]
    simp
  have e1 : τ = x + H := by
    ext a b
    simp [x, H, mul_comm Complex.I]
  have e2 : (starRingEnd ℂ).mapMatrix (aux_sym_604 τ) = aux_sym_604 (x + -H) := by
    ext (a | a) (b | b)
    · simp [aux_sym_604, one_apply, apply_ite]
    · apply Complex.ext <;> simp [aux_sym_604, x, H]
    · simp [aux_sym_604]
    · simp [aux_sym_604]
  have h' := of_linear_map_ring_hom_lem _ (starRingEnd ℂ).mapMatrix (fun Y => by ext a b; simp)
    (fun Y => by ext a b; simp [aux_decl_635]) _ h
  rw [e2] at h'
  let G : Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ := fromBlocks 0 0 H' 0
  have g1 : aux_sym_8258 H * G = aux_sym_604 0 := by simp [G, aux_sym_604, aux_sym_5707, fromBlocks_multiply, hH]
  have g2 : G * aux_sym_8258 H = 1 - aux_sym_604 0 := by
    rw [eq_sub_iff_add_eq, ← fromBlocks_one]
    simp [G, aux_sym_604, aux_sym_5707, fromBlocks_multiply, h_step_47210, fromBlocks_add]
  have aux_sym_5336 := eq_of_matrix_complex_lem_17 0 x
  have aux_sym_5555 := eq_of_matrix_complex_lem_17 x 0
  have aux_sym_3657 := eq_of_matrix_complex_lem_138 0 H
  have hz := eq_zero_of_linear_map_complex_lem_12 _ (aux_sym_604 τ) (aux_sym_604 (x + -H)) G ((1 - aux_sym_604 x) * G * aux_sym_604 x + aux_sym_8258 H) (eq_of_matrix_complex_lem_17 _ _) (eq_of_matrix_complex_lem_17 _ _)
    (by
      rw [e1, eq_of_matrix_complex_lem_116, eq_of_matrix_complex_lem_116, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - aux_sym_604 x) * g2) - g1 * (aux_sym_604 x + aux_sym_8258 H) - aux_sym_5336 - aux_sym_5555 - aux_sym_3657)
    (by
      rw [e1, eq_of_matrix_complex_lem_116, eq_of_matrix_complex_lem_116, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - aux_sym_604 x) * g2) - g1 * (aux_sym_604 x - aux_sym_8258 H) - aux_sym_5336 - aux_sym_5555 + aux_sym_3657) h h'
  have aux_sym_3409 : aux_sym_5701 (aux_sym_8258 x) 1 := of_matrix_complex_lem_4 ⟨zero_le_one, fun a b => by simpa [x] using aux_sym_8919 a b⟩
  have h_step_5063 : aux_sym_5701 (aux_sym_604 x) (1 + 1) := by
    rw [← zero_add x, eq_of_matrix_complex_lem_116]
    exact (of_matrix_complex_lem_97 matrix_complex_eq_zero_lem_8).aux_sym_60 aux_sym_3409
  have bG : aux_sym_5701 G (1 / c) := by
    refine ⟨by positivity, ?_⟩
    rintro (a | a) (b | b)
    · simp [G, hc.le]
    · simp [G, hc.le]
    · simpa [G, H'] using h3 a b
    · simp [G, hc.le]
  refine ⟨aux_sym_8258 x - (1 - aux_sym_604 x) * G * aux_sym_604 x, ?_, fun Y => ?_⟩
  · have := aux_sym_3409.aux_sym_60 (((((of_matrix_complex_lem_97 matrix_complex_eq_zero_lem_18).aux_sym_60 h_step_5063)).mul bG).mul h_step_5063)
    convert this using 1
    ring
  · have : aux_sym_8258 τ = (aux_sym_8258 x - (1 - aux_sym_604 x) * G * aux_sym_604 x) + ((1 - aux_sym_604 x) * G * aux_sym_604 x + aux_sym_8258 H) := by
      rw [e1, map_add]
      abel
    rw [this, map_add, LinearMap.add_apply, hz, add_zero]

theorem aux_sym_10848 (w : Fin K → Fin g → ℤ) (s : Fin K → ℂ) :
    aux_sym_358 w s = ∑ j, s j • Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ) := by
  ext a b
  simp [aux_sym_358, Matrix.sum_apply]

theorem aux_lem_14930 (w : Fin K → Fin g → ℤ) (s t : Fin K → ℂ) : aux_sym_358 w (s + t) = aux_sym_358 w s + aux_sym_358 w t := by
  simp only [aux_sym_10848, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem complex_norm_eq_zero_lem_5 (w : Fin K → Fin g → ℤ) (c : ℝ) (hc : 0 < c) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ (d : aux_sym_2563 g → ℤ) (T : ℝ), 1 ≤ T → (∀ e, |(d e : ℝ)| ≤ T) → ∃ A : aux_sym_2563 g → Fin K → ℤ,
      (∀ k j, |(A k j : ℝ)| ≤ c₁ * T) ∧
      (∀ s ζ, aux_sym_378 A s = 0 → aux_sym_7328 (aux_decl_635 fun e => (d e : ℂ)) (aux_sym_604 (aux_sym_358 w ζ)) →
        aux_sym_7328 (aux_decl_635 fun e => (d e : ℂ)) (aux_sym_604 (aux_sym_358 w (ζ + s)))) ∧
      ∀ ζ, (∀ a b, |(aux_sym_358 w ζ a b).re| ≤ 1) →
        (∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ (aux_sym_358 w ζ).map Complex.im *ᵥ m) →
        aux_sym_7328 (aux_decl_635 fun e => (d e : ℂ)) (aux_sym_604 (aux_sym_358 w ζ)) → ‖aux_sym_378 A ζ‖ ≤ c₁ * T := by
  let W : Fin K → Matrix (Fin g) (Fin g) ℂ := fun j => Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ)
  obtain ⟨b₁, hb₁, hW⟩ : ∃ b₁ : ℝ, 0 ≤ b₁ ∧ ∀ j a b, ‖W j a b‖ ≤ b₁ :=
    ⟨‖fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2‖, norm_nonneg _, fun j a b =>
      norm_le_pi_norm (fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2) (j, a, b)⟩
  obtain ⟨b₂, hb₂, aux_sym_8738⟩ : ∃ b₂ : ℝ, 0 ≤ b₂ ∧
    1 + Fintype.card (aux_sym_10340 g) * (Fintype.card (aux_sym_10340 g) * (3 * (1 / c)) * 2) = b₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨n₀, hn₀, en⟩ : ∃ n₀ : ℝ, 0 ≤ n₀ ∧
    4 * Fintype.card (aux_sym_10340 g × aux_sym_10340 g) * Fintype.card (aux_sym_10340 g) = n₀ := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ n₀ * b₁ := by positivity
  have p2 : 0 ≤ n₀ * b₂ := by positivity
  refine ⟨1 + n₀ * b₁ + n₀ * b₂, by linarith, fun d T hT hd => ?_⟩
  have aux_sym_4786 : 0 ≤ T := by linarith
  have hd' : ∀ e, ‖(d e : ℂ)‖ ≤ T := fun e => by simpa [Complex.norm_intCast] using hd e
  have hint : ∀ (k : aux_sym_2563 g) j, ∃ z : ℤ, (z : ℂ) =
      aux_sym_1126 (aux_decl_635 fun e => (d e : ℂ)) (aux_sym_8258 (W j)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro k j
    let 𝓡 : Subring (Unit → ℂ) := (Int.castRingHom (Unit → ℂ)).range
    have a1 : aux_sym_5904 𝓡 fun _ => aux_sym_8258 (W j) := of_matrix_subring_lem_2 fun a b => ⟨w j a * w j b, by funext u; simp [W]⟩
    have a2 : aux_sym_5904 𝓡 fun _ => (single k.1.1 k.1.2 1 : Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ) := of_matrix_complex_lem_71 (matrix_complex_eq_zero_lem_10 k.1)
    have a3 : ∀ e, (fun _ : Unit => (d e : ℂ)) ∈ 𝓡 := fun e => ⟨d e, rfl⟩
    obtain ⟨z, hz⟩ := (aux_sym_5904.aux_sym_387 a3 ((a1.mul a2).aux_sym_60 (a2.mul a1))).aux_sym_60
      ((a1.mul (aux_sym_5904.aux_sym_387 a3 a2)).aux_sym_60 ((aux_sym_5904.aux_sym_387 a3 a2).mul a1)) k.2.1 k.2.2
    exact ⟨z, congrFun hz ()⟩
  choose A hA using hint
  have hl : ∀ s k, aux_sym_378 A s k =
      aux_sym_1126 (aux_decl_635 fun e => (d e : ℂ)) (aux_sym_8258 (aux_sym_358 w s)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro s k
    simp only [aux_sym_378, hA, aux_sym_10848, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨A, fun k j => ?_, fun s ζ hs h => ?_, fun ζ h1 h2 h3 => ?_⟩
  · have := norm_card_le_of_matrix_lem aux_sym_4786 hd' (of_matrix_complex_lem_4 (s := W j) ⟨hb₁, hW j⟩) k.1 k.2.1 k.2.2
    rw [← hA, Complex.norm_intCast, en] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786)
  · rw [aux_lem_14930, eq_of_matrix_complex_lem_116]
    refine of_linear_map_complex_lem_18 _ _ _ (eq_zero_of_matrix_complex_lem _ _) (eq_of_matrix_complex_lem_138 _ _) (eq_zero_of_matrix_complex_lem_6 _ _) ?_ h
    refine aux_lem_191 _ (fun Y Y' a b => by rw [map_add, a, b, add_zero])
      (fun a Y b => by rw [map_smul, b, smul_zero]) (map_zero _) fun q => ?_
    ext i j
    exact (hl s (q, (i, j))).symm.trans (congrFun hs _)
  · obtain ⟨N, hN, e⟩ := complex_card_eq_of_matrix_lem d _ c hc h1 h2 h3
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [hl, e]
    have := norm_card_le_of_matrix_lem aux_sym_4786 hd' hN k.1 k.2.1 k.2.2
    rw [en, aux_sym_8738] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786)

theorem mvpoly_complex_iff_lem_4 (w : Fin K → Fin g → ℤ) :
    ∃ R : Fin 3 × aux_sym_2563 g → MvPolynomial (aux_sym_2563 g ⊕ Fin K) ℂ,
      ∀ d ζ, AuxNs297 R d ζ ↔ aux_sym_7328 (aux_decl_635 d) (aux_sym_604 (aux_sym_358 w ζ)) := by
  let ev : MvPolynomial (aux_sym_2563 g ⊕ Fin K) ℂ →+* ((aux_sym_2563 g → ℂ) × (Fin K → ℂ) → ℂ) :=
    RingHom.pi fun x => MvPolynomial.eval (Sum.elim x.1 x.2)
  have a0 : ∀ e, (fun x : (aux_sym_2563 g → ℂ) × (Fin K → ℂ) => x.1 e) ∈ ev.range := fun e =>
    ⟨MvPolynomial.X (Sum.inl e), by funext x; simp [ev]⟩
  have a1 : aux_sym_5904 ev.range fun x => aux_sym_604 (aux_sym_358 w x.2) := by
    have : aux_sym_5904 ev.range fun x => aux_sym_604 0 - aux_sym_8258 (aux_sym_358 w x.2) := (of_matrix_complex_lem_71 matrix_complex_eq_zero_lem_8).aux_sym_60 (of_matrix_subring_lem_2 fun a b =>
      ⟨∑ j, MvPolynomial.X (Sum.inr j) * MvPolynomial.C ((w j a : ℂ) * (w j b : ℂ)), by
        funext x
        simp [ev, aux_sym_358]⟩)
    simpa only [← eq_of_matrix_complex_lem_116, zero_add] using this
  have a2 := (of_matrix_complex_lem_71 matrix_complex_eq_zero_lem_18).aux_sym_60 a1
  have a3 : ∀ q : aux_sym_10340 g × aux_sym_10340 g, aux_sym_5904 ev.range fun _ => (single q.1 q.2 1 : Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ) :=
    fun q => of_matrix_complex_lem_71 (matrix_complex_eq_zero_lem_10 q)
  choose aux_sym_7579 h0 using fun k : aux_sym_2563 g =>
    (a1.mul (aux_sym_5904.aux_sym_387 a0 ((a3 k.1).aux_sym_60 ((a1.mul (a3 k.1)).mul a2)))).mul a2 k.2.1 k.2.2
  choose aux_sym_6736 h1 using fun k : aux_sym_2563 g => a1.mul (aux_sym_5904.aux_sym_387 a0 ((a2.mul (a3 k.1)).mul a1)) k.2.1 k.2.2
  choose aux_sym_7689 h2 using fun k : aux_sym_2563 g => (aux_sym_5904.aux_sym_387 a0 ((a2.mul (a3 k.1)).mul a1)).mul a2 k.2.1 k.2.2
  refine ⟨fun l => ![aux_sym_7579 l.2, aux_sym_6736 l.2, aux_sym_7689 l.2] l.1, fun d ζ => ?_⟩
  rw [aux_iff_lem_2092 _ _ (eq_of_matrix_complex_lem_17 _ _)]
  constructor
  · intro h
    refine aux_lem_191 _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q => ⟨?_, ?_, ?_⟩
    · have e : Y + Y' - aux_sym_604 (aux_sym_358 w ζ) * (Y + Y') * (1 - aux_sym_604 (aux_sym_358 w ζ)) =
          (Y - aux_sym_604 (aux_sym_358 w ζ) * Y * (1 - aux_sym_604 (aux_sym_358 w ζ))) +
            (Y' - aux_sym_604 (aux_sym_358 w ζ) * Y' * (1 - aux_sym_604 (aux_sym_358 w ζ))) := by noncomm_ring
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

end aux_sym_9078.AuxNs20.aux_sym_1701
