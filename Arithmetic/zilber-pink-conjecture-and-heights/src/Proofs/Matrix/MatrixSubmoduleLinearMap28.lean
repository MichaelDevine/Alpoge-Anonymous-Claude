import Proofs.Matrix.MatrixSubmoduleLinearMapIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix
open scoped Kronecker
section
variable {a b c d : Type}
def aux_sym_10136 (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
def aux_sym_7081 (A : Matrix a b ℤ) : Matrix a b ℚ := A.map (Int.cast : ℤ → ℚ)
theorem of_matrix_lem_47 (A : Matrix a b ℤ) : aux_sym_10136 (aux_sym_7081 A) := fun i j => ⟨A i j, rfl⟩
theorem aux_sym_10136.ex {A : Matrix a b ℚ} (h : aux_sym_10136 A) : ∃ B, aux_sym_7081 B = A := by
  choose B hB using h; exact ⟨Matrix.of B, by ext i j; exact hB i j⟩
theorem aux_sym_10136.add {A B : Matrix a b ℚ} (h : aux_sym_10136 A) (h' : aux_sym_10136 B) : aux_sym_10136 (A + B) := fun i j => add_mem (h i j) (h' i j)
theorem aux_sym_10136.aux_sym_60 {A B : Matrix a b ℚ} (h : aux_sym_10136 A) (h' : aux_sym_10136 B) : aux_sym_10136 (A - B) := fun i j => sub_mem (h i j) (h' i j)
theorem aux_sym_10136.aux_sym_191 {A : Matrix a b ℚ} (h : aux_sym_10136 A) : aux_sym_10136 (-A) := fun i j => neg_mem (h i j)
theorem aux_sym_10136.aux_sym_79 {A : Matrix a b ℚ} (h : aux_sym_10136 A) : aux_sym_10136 Aᵀ := fun i j => h j i
theorem aux_sym_10136.aux_sym_10448 {A : Matrix a b ℚ} (h : aux_sym_10136 A) (e : c → a) (f : d → b) : aux_sym_10136 (A.submatrix e f) := fun _ _ => h _ _
theorem aux_sym_10136.smul {A : Matrix a b ℚ} (h : aux_sym_10136 A) (n : ℕ) : aux_sym_10136 ((n : ℚ) • A) := fun i j => mul_mem (natCast_mem _ n) (h i j)
theorem aux_sym_10136.mul [Fintype b] {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : aux_sym_10136 A) (h' : aux_sym_10136 B) : aux_sym_10136 (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem aux_sym_10136.aux_sym_6806 {A : Matrix a b ℚ} {B : Matrix c d ℚ} (h : aux_sym_10136 A) (h' : aux_sym_10136 B) : aux_sym_10136 (A ⊗ₖ B) :=
  fun _ _ => mul_mem (h _ _) (h' _ _)
theorem matrix_lem_62 : aux_sym_10136 (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem matrix_lem_66 [DecidableEq a] : aux_sym_10136 (1 : Matrix a a ℚ) := fun i j => by
  rw [one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]
theorem of_matrix_lem_304 {A : Matrix a b ℚ} {B : Matrix a d ℚ} {C : Matrix c b ℚ} {D : Matrix c d ℚ} (h1 : aux_sym_10136 A) (h2 : aux_sym_10136 B)
    (h3 : aux_sym_10136 C) (h4 : aux_sym_10136 D) : aux_sym_10136 (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]
theorem lt_of_matrix_lem_5 [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n : ℕ, 0 < n ∧ aux_sym_10136 ((n : ℚ) • A) := by
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, ?_⟩
  have h : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  rw [← (inv_smul_eq_iff₀ h).1 A.inv_denom_smul_num]; exact of_matrix_lem_47 _
theorem aux_lem_29046 [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : aux_sym_7081 (A * B) = aux_sym_7081 A * aux_sym_7081 B := by
  ext i j; simp [aux_sym_7081, mul_apply]
theorem matrix_eq_lem_14 [DecidableEq a] : aux_sym_7081 (1 : Matrix a a ℤ) = 1 := by ext i j; simp [aux_sym_7081, one_apply]
theorem eq_of_matrix_lem_197 (A B : Matrix a b ℤ) : aux_sym_7081 (A + B) = aux_sym_7081 A + aux_sym_7081 B := by ext i j; simp [aux_sym_7081]
theorem eq_of_matrix_lem_561 (A : Matrix a b ℤ) : aux_sym_7081 (-A) = -aux_sym_7081 A := by ext i j; simp [aux_sym_7081]
theorem eq_of_matrix_lem_325 (n : ℕ) (A : Matrix a b ℤ) : aux_sym_7081 (n • A) = (n : ℚ) • aux_sym_7081 A := by
  ext i j; rw [aux_sym_7081, aux_sym_7081, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem aux_lem_11936 {A B : Matrix a b ℤ} (h : aux_sym_7081 A = aux_sym_7081 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem aux_eq_lem_6975 [DecidableEq a] : aux_sym_7081 (J a ℤ) = J a ℚ := by ext (i | i) (j | j) <;> simp [J, aux_sym_7081, one_apply]
theorem aux_sym_1691 {R : Type} [Mul R] (A : Matrix a b R) (B : Matrix c d R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_eq_lem_43 (E E' : Matrix ι ι ℚ) (z : aux_sym_10136 E) (z' : aux_sym_10136 E') (h : Eᵀ = -E) (hi : E' * E = 1) :
    ∃ (G : ℕ) (P : Matrix ι (Fin G ⊕ Fin G) ℚ) (P' : Matrix (Fin G ⊕ Fin G) ι ℚ), aux_sym_10136 P ∧ aux_sym_10136 P' ∧
      P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * E * P = J (Fin G) ℚ := by
  obtain ⟨E, rfl⟩ := z.ex
  obtain ⟨E', rfl⟩ := z'.ex
  obtain ⟨G, P, P', a, b, c⟩ := matrix_eq_lem_233 E E' (aux_lem_11936 (by rw [eq_of_matrix_lem_561, ← h]; rfl)) (aux_lem_11936 (by rw [aux_lem_29046, hi, matrix_eq_lem_14]))
  exact ⟨G, aux_sym_7081 P, aux_sym_7081 P', of_matrix_lem_47 _, of_matrix_lem_47 _, by rw [← aux_lem_29046, a, matrix_eq_lem_14], by rw [← aux_lem_29046, b, matrix_eq_lem_14],
    by rw [← aux_eq_lem_6975, ← c, aux_lem_29046, aux_lem_29046]; rfl⟩

theorem aux_decl_324 (n : ℕ) : ∃ I : Matrix (Fin 4) (Fin 4) ℚ, aux_sym_10136 I ∧ Iᵀ * I = (n : ℚ) • 1 ∧ I * Iᵀ = (n : ℚ) • 1 := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  refine ⟨aux_sym_7081 !![(a : ℤ), -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], of_matrix_lem_47 _, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [aux_sym_7081, mul_apply, Fin.sum_univ_four] <;> ring

abbrev auxDef_2202 := Fin 4 ⊕ Fin 4
theorem aux_sym_2761 (s : ℕ) : ∃ p₁ p₂ q₁ q₂ : Matrix auxDef_2202 auxDef_2202 ℚ, (aux_sym_10136 p₁ ∧ aux_sym_10136 p₂ ∧ aux_sym_10136 q₁ ∧ aux_sym_10136 q₂) ∧ q₁ * p₁ = q₁ ∧ q₁ * p₂ = 0 ∧
    q₂ * p₁ = 0 ∧ q₂ * p₂ = p₂ ∧ q₁ + p₂ = 1 ∧ p₁ᵀ * p₁ = ((s + 1 : ℕ) : ℚ) • q₁ ∧ q₂ * q₂ᵀ = ((s + 1 : ℕ) : ℚ) • p₂ ∧
    q₁ (.inr 0) (.inr 0) = 0 ∧ p₂ (.inr 0) (.inr 0) = 1 := by
  obtain ⟨I, z, aux_sym_7635, aux_sym_4725⟩ := aux_decl_324 s
  refine ⟨fromBlocks 1 0 I 0, fromBlocks 0 0 0 1, fromBlocks 1 0 0 0, fromBlocks 0 0 (-I) 1,
    ⟨of_matrix_lem_304 matrix_lem_66 matrix_lem_62 z matrix_lem_62, of_matrix_lem_304 matrix_lem_62 matrix_lem_62 matrix_lem_62 matrix_lem_66, of_matrix_lem_304 matrix_lem_66 matrix_lem_62 matrix_lem_62 matrix_lem_62,
      of_matrix_lem_304 matrix_lem_62 matrix_lem_62 z.aux_sym_191 matrix_lem_66⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_add]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, aux_sym_7635]; simp [add_smul, add_comm]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_neg, neg_mul_neg, aux_sym_4725]; simp [add_smul]

theorem aux_sym_4294 (S S' : Matrix ι ι ℚ) (z : aux_sym_10136 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × auxDef_2202) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × auxDef_2202) ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, aux_sym_10136 x → aux_sym_10136 (S * x * S') → aux_sym_10136 (Q' * (x ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q)) ∧
      ∃ (p : Matrix ι (Fin G ⊕ Fin G) ℚ) (i : Matrix (Fin G ⊕ Fin G) ι ℚ), aux_sym_10136 p ∧ aux_sym_10136 i ∧
        (∀ x : Matrix ι ι ℚ, p * (Q' * (x ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q) * i = x) ∧
        ∃ (R : Matrix (ι × auxDef_2202) (Fin G ⊕ Fin G) ℚ) (R' : Matrix (Fin G ⊕ Fin G) (ι × auxDef_2202) ℚ) (q₁ p₂ : Matrix auxDef_2202 auxDef_2202 ℚ),
          (aux_sym_10136 R ∧ aux_sym_10136 R' ∧ aux_sym_10136 q₁ ∧ aux_sym_10136 p₂) ∧ ∀ x : Matrix ι ι ℚ,
            Q' * (x ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := by
  obtain ⟨n, hn, aux_sym_5690⟩ := lt_of_matrix_lem_5 S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625, aux_sym_1493, t8, t9⟩ := aux_sym_2761 s
  generalize ((s + 1 : ℕ) : ℚ) = n at aux_sym_5690 aux_sym_7625 aux_sym_1493
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, aux_sym_9222, aux_sym_8421, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, aux_sym_9739, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, aux_sym_1691, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', aux_sym_7625,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, aux_sym_1691, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', aux_sym_1493,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726⟩ := matrix_eq_lem_43 (Pᵀ * (S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((matrix_lem_66.aux_sym_191.mul aux_sym_5690).aux_sym_6806 aux_sym_2634).add (matrix_lem_66.aux_sym_191.aux_sym_6806 (aux_sym_7014.aux_sym_79.mul aux_sym_619))).add
      (matrix_lem_66.aux_sym_6806 (aux_sym_619.aux_sym_79.mul aux_sym_7014))).add (z.aux_sym_6806 (aux_sym_619.aux_sym_79.mul aux_sym_619)))
    (by rw [e2]; exact (((z.aux_sym_79.aux_sym_6806 (aux_sym_2634.mul aux_sym_2634.aux_sym_79)).add (matrix_lem_66.aux_sym_6806 (aux_sym_2634.mul aux_sym_6603.aux_sym_79))).add
      (matrix_lem_66.aux_sym_191.aux_sym_6806 (aux_sym_6603.mul aux_sym_2634.aux_sym_79))).add (aux_sym_5690.aux_sym_6806 aux_sym_619))
    (by
      have : (-S) ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) = -(S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, aux_sym_1691, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have f : ∀ x : Matrix ι ι ℚ, R' * P' * (x ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * (P * R) = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := fun x => by
    rw [← d]; simp only [Matrix.mul_assoc]
  refine ⟨G, P * R, R' * P', ?_, ?_, ?_, fun x x1 aux_sym_9368 => ?_, R.submatrix (·, .inr 0) id, R'.submatrix id (·, .inr 0),
    r1.aux_sym_10448 _ _, r2.aux_sym_10448 _ _, fun x => ?_, R, R', q₁, p₂, ⟨r1, r2, aux_sym_2634, aux_sym_619⟩, f⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, aux_sym_1252, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, aux_sym_8663]
  · rw [← aux_sym_1726, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [f]; exact (r2.mul ((aux_sym_9368.aux_sym_6806 aux_sym_2634).add (x1.aux_sym_6806 aux_sym_619))).mul r1
  · rw [f]
    change (R * (R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R) * R').submatrix (·, Sum.inr 0) (·, Sum.inr 0) = x
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, aux_sym_1252, one_mul, Matrix.mul_assoc, aux_sym_1252, mul_one]
    ext i j; simp [t8, t9]

theorem aux_sym_5846 (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (h : ∀ x, N • x ∈ O) : ∃ (n : ℕ) (B : Matrix ι (Fin n) ℤ)
    (C : Matrix (Fin n) ι ℤ), B * C = N • 1 ∧ C * B = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := by
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) O
  let φ := O.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective φ := O.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι (Fin n) ℤ, ∀ y, B *ᵥ y = φ y :=
    ⟨LinearMap.toMatrix' φ, fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']⟩
  have m : ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hB]; exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩, fun ⟨y, a⟩ => by
    rw [← a, hB]; exact (b.equivFun.symm y).2⟩
  choose C hC using fun j => (m _).1 (h (Pi.single j 1))
  have h1 : B * (Matrix.of C)ᵀ = N • 1 := by
    ext i j
    change (B *ᵥ C j) i = _
    rw [hC, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply]
  refine ⟨n, B, (Matrix.of C)ᵀ, h1, ?_, m⟩
  ext i j
  refine congrFun (inj (a₁ := fun k => ((Matrix.of C)ᵀ * B) k j) (a₂ := fun k => (N • 1 : Matrix (Fin n) (Fin n) ℤ) k j) ?_) i
  rw [← hB, ← hB]; ext l
  change (B * ((Matrix.of C)ᵀ * B)) l j = (B * (N • 1 : Matrix (Fin n) (Fin n) ℤ)) l j
  rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end aux_sym_6671.aux_sym_4958
