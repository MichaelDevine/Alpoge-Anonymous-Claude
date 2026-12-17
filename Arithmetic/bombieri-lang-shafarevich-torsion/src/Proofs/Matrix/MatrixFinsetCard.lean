import Proofs.Matrix.MatrixSubmoduleLinearMap28

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs4090
open Matrix aux_sym_6671.aux_sym_4958
open scoped Kronecker

section
variable {ι μ ν R : Type} [CommRing R]
def aux_decl_604 (φ : auxDef_2202 → Matrix ι μ R) : Matrix (ι × auxDef_2202) μ R := of fun a c => φ a.2 a.1 c
theorem eq_of_matrix_lem_341 [Fintype μ] (φ : auxDef_2202 → Matrix ι μ R) (u : Matrix μ ν R) : aux_decl_604 φ * u = aux_decl_604 fun b => φ b * u := rfl
variable [Fintype ι]
theorem matrix_eq_lem_123 (x : Matrix ι ι R) (φ : auxDef_2202 → Matrix ι μ R) : x ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 R) * aux_decl_604 φ = aux_decl_604 fun b => x * φ b := by
  ext a c; simp only [aux_decl_604, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, of_apply, one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem sum_eq_of_matrix_lem_31 (φ : auxDef_2202 → Matrix ι μ R) (ψ : auxDef_2202 → Matrix ι ν R) : (aux_decl_604 φ)ᵀ * aux_decl_604 ψ = ∑ b, (φ b)ᵀ * ψ b := by
  ext a c; simp only [aux_decl_604, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Matrix.sum_apply]
variable [DecidableEq ι]
variable (ι) in
def aux_decl_224 (v : auxDef_2202 → R) : Matrix (ι × auxDef_2202) ι R := aux_decl_604 fun b => v b • 1
theorem matrix_eq_lem_304 (x : Matrix ι ι R) (v : auxDef_2202 → R) : x ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 R) * aux_decl_224 ι v = aux_decl_224 ι v * x := by
  simp only [aux_decl_224, matrix_eq_lem_123, eq_of_matrix_lem_341, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem aux_eq_lem_14109 (x : Matrix ι ι R) (v : auxDef_2202 → R) : (aux_decl_224 ι v)ᵀ * x ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 R) = x * (aux_decl_224 ι v)ᵀ := by
  have := congrArg transpose (matrix_eq_lem_304 xᵀ v)
  rwa [transpose_mul, transpose_mul, aux_sym_1691, transpose_transpose, transpose_one] at this
end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem matrix_eq_lem_38 (S S' : Matrix ι ι ℚ) (z : aux_sym_10136 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × auxDef_2202) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × auxDef_2202) ℚ) (v w : auxDef_2202 → ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, aux_sym_10136 x → aux_sym_10136 (S * x * S') → aux_sym_10136 (Q' * (x ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q)) ∧
      aux_sym_10136 Q' ∧ aux_sym_10136 (Q' * aux_decl_224 ι v) ∧ aux_sym_10136 ((aux_decl_224 ι w)ᵀ * Q) ∧ (aux_decl_224 ι w)ᵀ * aux_decl_224 ι v = (1 : Matrix ι ι ℚ) := by
  obtain ⟨n, hn, aux_sym_5690⟩ := lt_of_matrix_lem_5 S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625, aux_sym_1493, -, t9⟩ := aux_sym_2761 s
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
  have aux_sym_3395 : aux_sym_10136 (R' * P') := r2.mul (hP' ▸ (z.aux_sym_6806 aux_sym_2634).add (matrix_lem_66.aux_sym_6806 aux_sym_6603))
  refine ⟨G, P * R, R' * P', fun b => p₂ b (.inr 0), q₂ (.inr 0), ?_, ?_, ?_, fun x x1 aux_sym_9368 => ?_, aux_sym_3395,
    aux_sym_3395.mul fun a c => mul_mem (aux_sym_619 _ _) (matrix_lem_66 _ _), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, aux_sym_1252, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, aux_sym_8663]
  · rw [← aux_sym_1726, transpose_mul]; simp only [Matrix.mul_assoc]
  · have := (r2.mul ((aux_sym_9368.aux_sym_6806 aux_sym_2634).add (x1.aux_sym_6806 aux_sym_619))).mul r1
    rw [← d] at this; simpa only [Matrix.mul_assoc] using this
  · have e : (aux_decl_224 ι (q₂ (.inr 0)))ᵀ = ((1 : Matrix ι ι ℚ) ⊗ₖ q₂).submatrix (·, .inr 0) id := by
      ext a c; simp [aux_decl_224, aux_decl_604, one_apply, eq_comm]
    have f : (1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P = (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := by
      simp only [hP, mul_add, ← mul_kronecker_mul, aux_sym_9222, aux_sym_8421, kronecker_zero, zero_add, one_mul]
    rw [← Matrix.mul_assoc, e]
    exact ((f ▸ matrix_lem_66.aux_sym_6806 aux_sym_619 : aux_sym_10136 ((1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P)).aux_sym_10448 (·, .inr 0) id).mul r1
  · rw [aux_decl_224, aux_decl_224, sum_eq_of_matrix_lem_31]
    simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Finset.sum_smul]
    rw [← aux_sym_8421, mul_apply] at t9
    simp only [mul_comm (p₂ _ _), t9, one_smul]

section
variable {a b c d : Type} {D : ℕ} {n m : ℤ}
def V (D : ℕ) (n : ℤ) (A : Matrix a b ℚ) : Prop := aux_sym_10136 ((D : ℚ) ^ n • A)
theorem aux_decl_40 {A : Matrix a b ℚ} : V D 0 A ↔ aux_sym_10136 A := by rw [V, zpow_zero, one_smul]
theorem V.aux_sym_60 {A B : Matrix a b ℚ} (h : V D n A) (k : V D n B) : V D n (A - B) := by rw [V, smul_sub]; exact aux_sym_10136.aux_sym_60 h k
theorem V.aux_sym_79 {A : Matrix a b ℚ} (h : V D n A) : V D n Aᵀ := aux_sym_10136.aux_sym_79 h
theorem V.aux_sym_10448 {A : Matrix a b ℚ} (h : V D n A) (e : c → a) (f : d → b) : V D n (A.submatrix e f) := aux_sym_10136.aux_sym_10448 h e f
theorem V.mul [Fintype b] (o : 0 < D) {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : V D n A) (k : V D m B) : V D (n + m) (A * B) := by
  have := aux_sym_10136.mul h k
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne')] at this
theorem V.aux_sym_2279 (o : 0 < D) {A : Matrix a b ℚ} (h : V D n A) (l : n ≤ 0) : aux_sym_10136 A := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat l
  have := aux_sym_10136.smul h (D ^ k)
  rwa [smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne'), add_neg_cancel, zpow_zero, one_smul] at this
theorem exists_of_matrix_lem_8 [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n > 0, ∀ D, n ∣ D → V D 1 A := by
  obtain ⟨n, o, z⟩ := lt_of_matrix_lem_5 A
  refine ⟨n, o, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := z.smul k
  rwa [V, zpow_one, Nat.cast_mul, mul_comm, ← smul_smul]
theorem aux_lem_11383 (o : 0 < D) {N : ℕ} (h : D ^ 3 ∣ N) {A B : Matrix a b ℤ} (k : ∀ i j, (N : ℤ) ∣ (A - B) i j) : V D (-3) (aux_sym_7081 A - aux_sym_7081 B) := fun i j => by
  obtain ⟨t, e⟩ := (Int.natCast_dvd_natCast.2 h).trans (k i j)
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℚ) e
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  simp only [Matrix.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at e'
  simp only [Matrix.smul_apply, Matrix.sub_apply, aux_sym_7081, map_apply, e', smul_eq_mul, eq_intCast]
  field_simp
def aux_sym_267 (A : Matrix a b ℚ) : Matrix a b ℝ := A.map (Rat.cast : ℚ → ℝ)
theorem aux_lem_7235 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : aux_sym_267 (A * B) = aux_sym_267 A * aux_sym_267 B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_eq_lem_3313 [DecidableEq a] : aux_sym_267 (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem aux_eq_lem_3229 (v : auxDef_2202 → ℚ) : aux_sym_267 (aux_decl_224 ι v) = aux_decl_224 ι fun b => (v b : ℝ) := by
  ext i j; simp only [aux_sym_267, aux_decl_224, aux_decl_604, map_apply, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp
end

theorem deep {μ : Type} [Fintype μ] {D : ℕ} (o : 0 < D) {S S' r r' : Matrix ι ι ℚ} {Φ : Matrix (ι × auxDef_2202) μ ℚ} {Ψ : Matrix μ (ι × auxDef_2202) ℚ} {U : Matrix μ μ ℚ} {k : ℤ}
    (i : S * S' = 1) (j : Φ * Ψ = 1) (h_step_56103 : aux_sym_10136 S) (aux_sym_3459 : aux_sym_10136 r) (h_step_10433 : aux_sym_10136 r') (vS : V D 1 S') (h_step_4079 : V D 1 Ψ) (c1 : V D (-2) (Φ * U - r ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * Φ))
    (c2 : V D (-3) (Uᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * Φ) * U - k • (Φᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * Φ))) (aux_sym_10146 : V D (-3) (r * r' - 1)) :
    V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) ∧ aux_sym_10136 (S * r * S') := by
  have y : V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) := by
    have := c1.mul o h_step_4079
    rwa [Matrix.sub_mul, Matrix.mul_assoc _ Φ, j, Matrix.mul_one] at this
  have x : V D (-1) ((Φ * U * Ψ)ᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * (Φ * U * Ψ) - k • S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) := by
    have : V D (-1) _ := (h_step_4079.aux_sym_79.mul o c2).mul o h_step_4079
    have e : Ψᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * Φ) * Ψ = S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, j, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, j, transpose_one, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e] at this
    simpa only [transpose_mul, Matrix.mul_assoc] using this
  generalize Φ * U * Ψ = X at x y
  have aux_sym_833 := aux_sym_3459.aux_sym_6806 (matrix_lem_66 (a := auxDef_2202))
  have aux_sym_10236 : aux_sym_10136 X := sub_add_cancel X _ ▸ (y.aux_sym_2279 o (by omega)).add aux_sym_833
  have aux_sym_7866 : V D 0 _ := aux_decl_40.2 (h_step_56103.aux_sym_6806 (matrix_lem_66 (a := auxDef_2202)))
  have w := ((x.aux_sym_60 ((y.aux_sym_79.mul o aux_sym_7866).mul o (aux_decl_40.2 aux_sym_10236))).aux_sym_60 (((aux_decl_40.2 aux_sym_833.aux_sym_79).mul o aux_sym_7866).mul o y)).aux_sym_10448 (·, .inr 0) (·, .inr 0)
  have e : Xᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * X - k • S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) - (X - r ⊗ₖ 1)ᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * X -
      (r ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ))ᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * (X - r ⊗ₖ 1) = (rᵀ * S * r) ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) - k • S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) := by
    rw [show (rᵀ * S * r) ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) = (r ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ))ᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * r ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) by
      simp only [aux_sym_1691, transpose_one, ← mul_kronecker_mul, mul_one], transpose_sub]
    noncomm_ring
  rw [e, show ((rᵀ * S * r) ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) - k • S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)).submatrix (·, Sum.inr 0) (·, Sum.inr 0) = rᵀ * S * r - k • S by
    ext a b; simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, one_apply_eq, mul_one]] at w
  have aux_sym_10749 : aux_sym_10136 (k • r'ᵀ) := fun a b => zsmul_mem (h_step_10433 b a) k
  have := (((((aux_decl_40.2 h_step_10433.aux_sym_79).mul o w).mul o vS).aux_sym_2279 o (by omega)).add aux_sym_10749).aux_sym_60 ((((aux_sym_10146.aux_sym_79.mul o (aux_decl_40.2 h_step_56103)).mul o (aux_decl_40.2 aux_sym_3459)).mul o vS).aux_sym_2279 o (by omega))
  refine ⟨y, ?_⟩
  convert this using 1
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc r'ᵀ S, i, mul_one, transpose_sub, transpose_mul, transpose_one]
  noncomm_ring

theorem aux_sym_216 {E : Matrix ι ι ℚ} {h : ℕ} (hh : h = 4 * Fintype.card ι) {φ : Fin 8 → Matrix ι (Fin h ⊕ Fin h) ℤ} (hE : Eᵀ = -E) (aux_sym_5952 : ∑ i, (aux_sym_7081 (φ i))ᵀ * E * aux_sym_7081 (φ i) = J (Fin h) ℚ) :
    ∃ α ∈ symplecticGroup (Fin h) ℚ, (∃ (a : Matrix (Fin h ⊕ Fin h) ι ℤ) (b : Matrix ι (Fin h ⊕ Fin h) ℤ), b * a = 1 ∧ ∀ (j : Matrix ι ι ℝ) (x y : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ),
      (∀ i, aux_sym_267 (aux_sym_7081 (φ i)) * x = j * aux_sym_267 (aux_sym_7081 (φ i))) → aux_sym_267 α * x = y * aux_sym_267 α → aux_sym_267 (aux_sym_7081 a) * j = y * aux_sym_267 (aux_sym_7081 a) ∧ aux_sym_267 (aux_sym_7081 b) * y = j * aux_sym_267 (aux_sym_7081 b)) ∧
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ∣ N → ∀ (U : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) (r r' : Matrix ι ι ℤ) (c : ℤ), (∀ i a b, (N : ℤ) ∣ (φ i * U - r * φ i) a b) →
      (∀ a b, (N : ℤ) ∣ (Uᵀ * J (Fin h) ℤ * U - c • J (Fin h) ℤ) a b) → (∀ a b, (N : ℤ) ∣ (r * r' - 1) a b) → aux_sym_10136 (α * aux_sym_7081 U * α⁻¹) := by
  obtain ⟨m, m0, h_step_6189⟩ := lt_of_matrix_lem_5 E
  have m0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨S, hS⟩ : ∃ S, S = (m : ℚ) • (m : ℚ) • E := ⟨_, rfl⟩
  have h_step_56103 : aux_sym_10136 S := hS ▸ h_step_6189.smul m
  obtain ⟨e⟩ : Nonempty (auxDef_2202 ≃ Fin 8) := ⟨finSumFinEquiv⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (m : ℚ)⁻¹ • aux_sym_7081 (aux_decl_604 fun b => φ (e b)) := ⟨_, rfl⟩
  have f1 : Φᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) * Φ = J _ ℚ := by
    rw [← aux_sym_5952, ← e.sum_comp, hΦ, hS]
    simp only [transpose_smul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [show aux_sym_7081 (aux_decl_604 fun b => φ (e b)) = aux_decl_604 fun b => aux_sym_7081 (φ (e b)) from rfl, matrix_eq_lem_123, sum_eq_of_matrix_lem_31]
    convert one_smul ℚ _ using 2
    field_simp
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -J (Fin h) ℚ * Φᵀ * S ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) := ⟨_, rfl⟩
  have f2 : Ψ * Φ = 1 := by rw [hΨ, Matrix.mul_assoc (-J _ ℚ), Matrix.mul_assoc (-J _ ℚ), f1, neg_mul, J_squared, neg_neg]
  have aux_sym_2616 : Φ * Ψ = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hh]; ring))).1 f2
  obtain ⟨S', aux_sym_9157⟩ : ∃ S' : Matrix ι ι ℚ, S' * S = 1 := ⟨(Φ * (-J (Fin h) ℚ * Φᵀ)).submatrix (·, .inr 0) (·, .inr 0), by
    rw [hΨ, ← Matrix.mul_assoc] at aux_sym_2616
    generalize Φ * (-J (Fin h) ℚ * Φᵀ) = T at aux_sym_2616
    ext a b
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, -Fintype.sum_sum_type] using congrFun (congrFun aux_sym_2616 (a, .inr 0)) (b, .inr 0)⟩
  obtain ⟨G, Q, Q', v, w, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922, h_step_35026, aux_sym_1366⟩ := matrix_eq_lem_38 S S' h_step_56103 (by rw [hS, transpose_smul, transpose_smul, hE, smul_neg, smul_neg]) aux_sym_9157
  obtain rfl : G = h := by
    have := trace_mul_comm Q Q'
    rw [aux_sym_1323, aux_sym_1492, trace_one, trace_one, Nat.cast_inj] at this
    simp at this; omega
  have aux_sym_1850 : Q' * Φ * (Ψ * Q) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ, aux_sym_2616, Matrix.one_mul, aux_sym_1492]
  refine ⟨Q' * Φ, SymplecticGroup.mem_iff'.2 ?_, ?_, ?_⟩
  · have : Q * (Q' * Φ) = Φ := by rw [← Matrix.mul_assoc, aux_sym_1323, Matrix.one_mul]
    rw [← this, transpose_mul] at f1
    conv_lhs => rw [← aux_sym_4257]
    simpa only [Matrix.mul_assoc] using f1
  · obtain ⟨a, ha⟩ := aux_sym_3922.ex
    obtain ⟨b, hb⟩ := h_step_35026.ex
    refine ⟨a, b, aux_lem_11936 (by rw [aux_lem_29046, ha, hb, matrix_eq_lem_14, Matrix.mul_assoc, ← Matrix.mul_assoc Q, aux_sym_1323, Matrix.one_mul, aux_sym_1366]), fun j x y hj s2 => ?_⟩
    have g1 : aux_sym_267 Φ * x = j ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℝ) * aux_sym_267 Φ := by
      rw [show aux_sym_267 Φ = (m : ℝ)⁻¹ • aux_decl_604 fun b => aux_sym_267 (aux_sym_7081 (φ (e b))) by rw [hΦ]; ext; simp [aux_sym_267, aux_sym_7081, aux_decl_604], Matrix.smul_mul, Matrix.mul_smul, matrix_eq_lem_123, eq_of_matrix_lem_341]
      simp only [hj]
    have g2 : y = aux_sym_267 Q' * (j ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℝ) * aux_sym_267 Q) := by
      rw [← mul_one y, ← aux_eq_lem_3313, ← aux_sym_1850, aux_lem_7235, ← mul_assoc, ← s2, aux_lem_7235, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_267 Φ), g1, Matrix.mul_assoc,
        ← aux_lem_7235, ← Matrix.mul_assoc Φ, aux_sym_2616, Matrix.one_mul]
    constructor
    · rw [g2, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← aux_lem_7235, ← Matrix.mul_assoc Q, aux_sym_1323, Matrix.one_mul, aux_lem_7235, aux_eq_lem_3229, matrix_eq_lem_304, Matrix.mul_assoc]
    · rw [g2, hb, ← Matrix.mul_assoc, ← aux_lem_7235, Matrix.mul_assoc _ Q, aux_sym_1323, Matrix.mul_one, aux_lem_7235, show aux_sym_267 (aux_decl_224 ι w)ᵀ = (aux_sym_267 (aux_decl_224 ι w))ᵀ from rfl, aux_eq_lem_3229,
        ← Matrix.mul_assoc, aux_eq_lem_14109, Matrix.mul_assoc]
  obtain ⟨n1, aux_sym_9003, v1⟩ := exists_of_matrix_lem_8 S'
  obtain ⟨aux_sym_6544, aux_sym_6212, v2⟩ := exists_of_matrix_lem_8 Ψ
  obtain ⟨aux_sym_1186, aux_sym_2337, v3⟩ := exists_of_matrix_lem_8 Q
  obtain ⟨aux_sym_9071, aux_sym_4882, aux_sym_5719⟩ := exists_of_matrix_lem_8 ((m : ℚ)⁻¹ • (1 : Matrix (ι × auxDef_2202) (ι × auxDef_2202) ℚ))
  have o : 0 < n1 * aux_sym_6544 * aux_sym_1186 * aux_sym_9071 := by positivity
  refine ⟨_, pow_pos o 3, fun N aux_sym_3308 U r r' c d1 d2 d3 => ?_⟩
  have c1 := (aux_sym_5719 _ (Dvd.intro_left _ rfl)).mul o (aux_lem_11383 o aux_sym_3308 (A := (aux_decl_604 fun b => φ (e b)) * U) (B := r ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℤ) * aux_decl_604 fun b => φ (e b)) fun a b => by
    rw [matrix_eq_lem_123]; exact d1 (e a.2) a.1 b)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, aux_lem_29046, aux_lem_29046, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hΦ,
    show aux_sym_7081 (r ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℤ)) = aux_sym_7081 r ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ) by rw [← matrix_eq_lem_14]; ext; exact Int.cast_mul _ _] at c1
  have c2 := aux_lem_11383 o aux_sym_3308 d2
  rw [aux_lem_29046, aux_lem_29046, show aux_sym_7081 (c • J (Fin G) ℤ) = c • aux_sym_7081 (J (Fin G) ℤ) by ext; exact (Int.cast_mul _ _).trans (zsmul_eq_mul _ _).symm, aux_eq_lem_6975, ← f1] at c2
  have aux_sym_10146 := aux_lem_11383 o aux_sym_3308 d3
  rw [aux_lem_29046, matrix_eq_lem_14] at aux_sym_10146
  obtain ⟨y, z⟩ := deep o (mul_eq_one_comm.1 aux_sym_9157) aux_sym_2616 h_step_56103 (of_matrix_lem_47 r) (of_matrix_lem_47 r') (v1 _ ⟨aux_sym_6544 * aux_sym_1186 * aux_sym_9071, by ring⟩) (v2 _ ⟨n1 * aux_sym_1186 * aux_sym_9071, by ring⟩) c1 c2 aux_sym_10146
  have := ((((aux_decl_40.2 aux_sym_4065).mul o y).mul o (v3 _ ⟨n1 * aux_sym_6544 * aux_sym_9071, by ring⟩)).aux_sym_2279 o (by omega)).add (aux_sym_9620 _ (of_matrix_lem_47 r) z)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel] at this
  rw [inv_eq_right_inv aux_sym_1850]
  simpa only [Matrix.mul_assoc] using this
end aux_sym_9716.P.AuxNs4090
