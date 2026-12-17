import Proofs.Matrix.MatrixSubmoduleSubmonoid
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.AuxNs233
open Matrix aux_sym_2832 aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aux_sym_8581 {m n : Type} (K : ℤ) (M : Matrix m n ℤ) : Prop := ∀ i j, |M i j| ≤ K

section
variable {m n p : Type}

theorem eq_of_matrix_lem_672 [Fintype n] (M : Matrix m n ℤ) (M' : Matrix n p ℤ) :
    (M * M').map (Int.cast : ℤ → ℚ) = M.map Int.cast * M'.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem eq_of_matrix_lem_815 (t : ℤ) (M : Matrix m n ℤ) : (t • M).map (Int.cast : ℤ → ℚ) = (t : ℚ) • M.map Int.cast := by
  ext i j; simp
theorem eq_of_matrix_lem_231 (M : Matrix m n ℤ) : (-M).map (Int.cast : ℤ → ℚ) = -M.map Int.cast := by
  ext i j; simp
theorem eq_of_matrix_lem_468 (M M' : Matrix m n ℤ) : (M - M').map (Int.cast : ℤ → ℚ) = M.map Int.cast - M'.map Int.cast := by
  ext i j; simp
theorem eq_of_matrix_lem_483 (M : Matrix m n ℤ) : Mᵀ.map (Int.cast : ℤ → ℚ) = (M.map Int.cast)ᵀ := by
  ext i j; simp

theorem of_matrix_lem_186 {K K' : ℤ} {M : Matrix m n ℤ} (h : aux_sym_8581 K M) (hK : K ≤ K') : aux_sym_8581 K' M := fun i j => (h i j).trans hK
theorem of_matrix_lem_89 {K : ℤ} {M : Matrix m n ℤ} (h : aux_sym_8581 K M) : aux_sym_8581 K (-M) := fun i j => by simpa using h i j
theorem of_matrix_lem_202 {K : ℤ} {M : Matrix m n ℤ} (h : aux_sym_8581 K M) : aux_sym_8581 K Mᵀ := fun i j => h j i
theorem of_matrix_lem_9 {K K' : ℤ} {M M' : Matrix m n ℤ} (h : aux_sym_8581 K M) (h' : aux_sym_8581 K' M') : aux_sym_8581 (K + K') (M + M') :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem of_matrix_lem_355 {K K' : ℤ} {M M' : Matrix m n ℤ} (h : aux_sym_8581 K M) (h' : aux_sym_8581 K' M') : aux_sym_8581 (K + K') (M - M') :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (h' i j))
theorem of_matrix_lem_365 {K T : ℤ} (t : ℤ) {M : Matrix m n ℤ} (h : aux_sym_8581 K M) (ht : |t| ≤ T) (hK : 0 ≤ K) : aux_sym_8581 (T * K) (t • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul ht (h i j) (abs_nonneg _) ((abs_nonneg _).trans ht)
theorem aux_lem_13602 [Fintype n] {K K' : ℤ} {M : Matrix m n ℤ} {M' : Matrix n p ℤ}
    (h : aux_sym_8581 K M) (h' : aux_sym_8581 K' M') : aux_sym_8581 (Fintype.card n * K * K') (M * M') := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ (Finset.univ : Finset n), |M i k * M' k j| ≤ K * K' := fun k _ => by
    rw [abs_mul]; exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem of_matrix_card_lem_7 [Fintype n] {Y : ℤ} {a b : ℕ} (hY : 0 ≤ Y) (hn : (Fintype.card n : ℤ) ≤ Y)
    {M : Matrix m n ℤ} {M' : Matrix n p ℤ} (h : aux_sym_8581 (Y ^ a) M) (h' : aux_sym_8581 (Y ^ b) M') : aux_sym_8581 (Y ^ (a + b + 1)) (M * M') :=
  of_matrix_lem_186 (aux_lem_13602 h h') (by
    rw [show Y ^ (a + b + 1) = Y * Y ^ a * Y ^ b by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (pow_nonneg hY _)) (pow_nonneg hY _))
theorem of_matrix_lem_29 {Y : ℤ} {a b : ℕ} (hY : 1 ≤ Y) {M : Matrix m n ℤ} (h : aux_sym_8581 (Y ^ a) M) (hab : a ≤ b) : aux_sym_8581 (Y ^ b) M :=
  of_matrix_lem_186 h (pow_le_pow_right₀ hY hab)
theorem of_matrix_lem_106 {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : aux_sym_8581 (Y ^ a) M) (h' : aux_sym_8581 (Y ^ a) M') :
    aux_sym_8581 (Y ^ (a + 1)) (M + M') :=
  of_matrix_lem_186 (of_matrix_lem_9 h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem of_matrix_lem_123 {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : aux_sym_8581 (Y ^ a) M) (h' : aux_sym_8581 (Y ^ a) M') :
    aux_sym_8581 (Y ^ (a + 1)) (M - M') :=
  of_matrix_lem_186 (of_matrix_lem_355 h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem of_matrix_lem_221 {Y : ℤ} {a s : ℕ} (hY : 0 ≤ Y) (t : ℤ) (ht : |t| ≤ Y ^ s) {M : Matrix m n ℤ} (h : aux_sym_8581 (Y ^ a) M) :
    aux_sym_8581 (Y ^ (s + a)) (t • M) := by
  rw [pow_add]; exact of_matrix_lem_365 t h ht (pow_nonneg hY _)
end

section
variable {g r : ℕ}
def auxDef_9971 (c : ℤ) (a : AuxNs196 g ℤ) (v : aux_sym_8656 g r ℤ) (S : AuxNs4330 r ℤ) : AuxNs196 (g + r) ℤ :=
  reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
    (fromBlocks (diagonal fun _ => -c) S 0 (diagonal fun _ => c)))
def auxDef_6759 (p q : aux_sym_8656 g r ℤ) : AuxNs4330 r ℤ := qᵀ * J (Fin g) ℤ * p - pᵀ * J (Fin g) ℤ * q

theorem aux_sym_6333 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℚ) = J (Fin g) ℚ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem aux_lem_33454 : aux_sym_8581 1 (J (Fin g) ℤ) := by
  intro i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem aux_eq_lem_6546 (c : ℤ) (a : AuxNs196 g ℤ) (v : aux_sym_8656 g r ℤ) (S : AuxNs4330 r ℤ) :
    (auxDef_9971 c a v S).map (Int.cast : ℤ → ℚ) = aux_sym_241 (c : ℚ) (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := by
  ext i j
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective j
  simp only [auxDef_9971, aux_sym_241, aux_sym_7739, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [Matrix.mul_apply, ← aux_sym_6333, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply] <;> (try split_ifs) <;> simp

theorem aux_eq_lem_4336 (p q : aux_sym_8656 g r ℤ) : (auxDef_6759 p q).map (Int.cast : ℤ → ℚ) = aux_sym_6869 (p.map Int.cast) (q.map Int.cast) := by
  simp only [auxDef_6759, aux_sym_6869, eq_of_matrix_lem_468, eq_of_matrix_lem_672, eq_of_matrix_lem_483, aux_sym_6333]
  rfl

section
variable {a b c d : Type}
theorem of_matrix_lem_321 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} {C : Matrix b c ℤ} {D : Matrix b d ℤ}
    (hA : aux_sym_8581 K A) (hB : aux_sym_8581 K B) (hC : aux_sym_8581 K C) (hD : aux_sym_8581 K D) : aux_sym_8581 K (fromBlocks A B C D) := by
  intro i j; rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j
theorem of_matrix_lem_113 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} (hA : aux_sym_8581 K A) (hB : aux_sym_8581 K B) : aux_sym_8581 K (fromCols A B) := by
  intro i j; rcases j with j | j
  · exact hA i j
  · exact hB i j
theorem of_matrix_lem_147 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix b c ℤ} (hA : aux_sym_8581 K A) (hB : aux_sym_8581 K B) : aux_sym_8581 K (fromRows A B) := by
  intro i j; rcases i with i | i
  · exact hA i j
  · exact hB i j
theorem matrix_lem_43 {K : ℤ} (hK : 0 ≤ K) : aux_sym_8581 K (0 : Matrix a c ℤ) := fun i j => by simpa using hK
theorem aux_lem_6236 [DecidableEq a] {K x : ℤ} (hK : 0 ≤ K) (hx : |x| ≤ K) : aux_sym_8581 K (diagonal fun _ : a => x) := by
  intro i j; rw [diagonal_apply]; split_ifs
  · exact hx
  · simpa using hK
theorem of_matrix_lem_200 {K : ℤ} {c' d' : Type} (e : a ≃ c') (f : b ≃ d') {M : Matrix a b ℤ} (h : aux_sym_8581 K M) :
    aux_sym_8581 K (reindex e f M) := fun i j => h _ _
end

theorem aux_lem_4500 {Y : ℤ} {k : ℕ} (hY : 0 ≤ Y) (hg : (2 * g + 1 : ℤ) ≤ Y) {c : ℤ} {a : AuxNs196 g ℤ} {v : aux_sym_8656 g r ℤ} {S : AuxNs4330 r ℤ}
    (hc : |c| ≤ Y ^ k) (ha : aux_sym_8581 (Y ^ k) a) (aux_sym_6589 : aux_sym_8581 (Y ^ k) v) (hS : aux_sym_8581 (Y ^ k) S) : aux_sym_8581 (Y ^ (k + 1)) (auxDef_9971 c a v S) := by
  have hK : (0 : ℤ) ≤ Y ^ k := pow_nonneg hY k
  have h_step_4865 := aux_lem_13602 (of_matrix_lem_202 aux_sym_6589) (aux_lem_33454 (g := g))
  have h_step_10229 : Y ^ k ≤ Y ^ (k + 1) := by rw [pow_succ]; nlinarith
  have h_step_45966 : (Fintype.card (aux_sym_6975 g) : ℤ) * Y ^ k * 1 ≤ Y ^ (k + 1) := by
    rw [pow_succ]; simp only [aux_sym_6975, Fintype.card_sum, Fintype.card_fin]; push_cast; nlinarith
  have h0 : (0 : ℤ) ≤ Y ^ (k + 1) := pow_nonneg hY _
  have hc' : |-c| ≤ Y ^ (k + 1) := by rw [abs_neg]; exact hc.trans h_step_10229
  exact of_matrix_lem_200 _ _ (of_matrix_lem_321 (of_matrix_lem_186 ha h_step_10229) (of_matrix_lem_113 (matrix_lem_43 h0) (of_matrix_lem_186 aux_sym_6589 h_step_10229))
    (of_matrix_lem_147 (of_matrix_lem_89 (of_matrix_lem_186 h_step_4865 h_step_45966)) (matrix_lem_43 h0))
    (of_matrix_lem_321 (aux_lem_6236 h0 hc') (of_matrix_lem_186 hS h_step_10229) (matrix_lem_43 h0) (aux_lem_6236 h0 (hc.trans h_step_10229))))
end

theorem submodule_mem_lem_6 {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (s : Set V) (f : V → W) (T : Submodule ℚ W) (h0 : f 0 = 0) (aux_sym_1264 : ∀ x y, f (x + y) = f x + f y)
    (aux_sym_2955 : ∀ (t : ℚ) x, f (t • x) = t • f x) (hs : ∀ x ∈ s, f x ∈ T) : ∀ x ∈ Submodule.span ℚ s, f x ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [h0]; exact T.zero_mem
  | add x y _ _ hx hy => rw [aux_sym_1264]; exact T.add_mem hx hy
  | smul t x _ hx => rw [aux_sym_2955]; exact T.smul_mem t hx

theorem aux_lem_3944 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N' : ℕ} {Z : Matrix m n ℚ} (t : ℚ) (ht : t ≠ 0)
    (aux_sym_5944 : Z ∈ U) (B : Matrix m n ℤ) (hB : ∀ i j, |B i j| ≤ (N' : ℤ)) (h_step_10233 : B.map Int.cast = t • Z) :
    Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧ B.map (Int.cast : ℤ → ℚ) = A} := by
  have hmem : t • Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧
      B.map (Int.cast : ℤ → ℚ) = A} :=
    Submodule.subset_span ⟨U.smul_mem t aux_sym_5944, B, hB, h_step_10233⟩
  have := Submodule.smul_mem _ t⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

theorem aux_eq_lem_4821 {g r : ℕ} (s s' : ℚ) (p p' : aux_sym_8656 g r ℚ) : aux_sym_6869 (s • p) (s' • p') = (s * s') • aux_sym_6869 p p' := by
  simp only [aux_sym_6869, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  congr 2 <;> ring

theorem aux_eq_zero_lem_1303 {g r : ℕ} (p : aux_sym_8656 g r ℚ) : aux_sym_6869 p 0 = 0 := by simp [aux_sym_6869]

theorem aux_lem_22873 {g : ℕ} : aux_sym_2941 (0 : AuxNs196 g ℚ) := by simp [aux_sym_2941]

theorem aux_le_lem_4572 (g r N : ℕ) {k : ℕ} (hk : k ≤ 8) :
    (((2 * (g + r) + 2 : ℕ) : ℤ) * ((N : ℤ) + 2)) ^ k ≤ (((N + 2) ^ ((2 * (g + r) + 2 + 1) * 8) : ℕ) : ℤ) := by
  set C := 2 * (g + r) + 2
  have h1 : C < 2 ^ C := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.aux_lt_lem_1338 C
      | exact Nat.lt_pow_self (by norm_num) C
  have h2 : (C : ℤ) ≤ ((N : ℤ) + 2) ^ C := by
    have h3 : (C : ℤ) ≤ 2 ^ C := by exact_mod_cast h1.le
    refine h3.trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]) C
  have hN : (1 : ℤ) ≤ (N : ℤ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  have hY : (C : ℤ) * ((N : ℤ) + 2) ≤ ((N : ℤ) + 2) ^ (C + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have h_step_40752 : (1 : ℤ) ≤ (C : ℤ) * ((N : ℤ) + 2) := by
    have : (1 : ℤ) ≤ C := by simp [C]; omega
    nlinarith
  push_cast
  calc ((C : ℤ) * ((N : ℤ) + 2)) ^ k ≤ ((C : ℤ) * ((N : ℤ) + 2)) ^ 8 := pow_le_pow_right₀ h_step_40752 hk
    _ ≤ (((N : ℤ) + 2) ^ (C + 1)) ^ 8 := pow_le_pow_left₀ (by linarith) hY 8
    _ = ((N : ℤ) + 2) ^ ((C + 1) * 8) := by rw [← pow_mul]

theorem aux_lem_2112 (h1 : aux_sym_2832.auxDef_11792) (h2 : aux_sym_2832.auxDef_12460) : aux_sym_2832.aux_sym_7288.aux_sym_7279.auxDef_8289 := by
  intro g r
  have h_step_29778 := (h1 g r).1 ℚ
  have aux_sym_1068 := (h1 g r).2.2.2
  obtain ⟨-, h_step_27596, h_step_1427⟩ := (h2 g r).1 ℚ
  have aux_sym_10532 : aux_sym_241 (0 : ℚ) (0 : AuxNs196 g ℚ) (0 : aux_sym_8656 g r ℚ) 0 = 0 := by
    have := (h_step_29778 0 0 1 0 0 0 0 0 0).1; simpa using this
  have aux_sym_7385 : ∀ (t c : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ), t • aux_sym_241 c a v S = aux_sym_241 (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (h_step_29778 0 c t 0 a 0 v 0 S).1; rw [aux_sym_10532, zero_add] at this; simpa using this
  have aux_sym_7463 : ∀ (c c' : ℚ) (a a' : AuxNs196 g ℚ) (v v' : aux_sym_8656 g r ℚ) (S S' : AuxNs4330 r ℚ), aux_sym_241 c a v S + aux_sym_241 c' a' v' S' = aux_sym_241 (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (h_step_29778 c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 aux_sym_1872 L 𝔮 hG
    obtain ⟨aux_sym_2439, h_step_23624, -, h_step_47763, h_step_11691, h_step_4223, h_step_16956, h_step_39911, aux_sym_6184, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have aux_sym_6804 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have aux_sym_2752 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_step_33655 : 0 ≤ Y := by positivity
    have h_step_40752 : 1 ≤ Y := by nlinarith
    have h_step_33477 : 2 ≤ Y := by nlinarith
    have h_step_21492 : (N : ℤ) ≤ Y := by nlinarith
    have h_step_40341 : (q : ℤ) ≤ N := by exact_mod_cast h_step_23624
    have h_step_20504 : (0 : ℤ) < q := by exact_mod_cast aux_sym_2439
    have h_step_16116 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have h_step_5591 : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (aux_sym_6975 g) : ℤ) ≤ Y := by
      simp only [aux_sym_6975, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have aux_sym_5952 : aux_sym_8581 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact aux_lem_33454
    have h_step_29770 : aux_sym_8581 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (h_step_47763 i j).trans h_step_21492
    have h_step_25908 : aux_sym_8581 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (h_step_11691 i j).trans h_step_21492
    have h_step_3981 : (q : ℚ) ≠ 0 := by exact_mod_cast aux_sym_2439.ne'
    set b : aux_sym_8656 g r ℚ := aux_sym_2832.aux_sym_7288.aux_sym_7279.aux_sym_8277 q V₀ with hb
    set c : AuxNs4330 r ℚ := aux_sym_2832.aux_sym_7288.aux_sym_7279.aux_sym_8277 q S₀ with hc
    have h_step_13759 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, aux_sym_2832.aux_sym_7288.aux_sym_7279.aux_sym_8277, smul_smul, mul_inv_cancel₀ h_step_3981, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, aux_sym_2832.aux_sym_7288.aux_sym_7279.aux_sym_8277, smul_smul, mul_inv_cancel₀ h_step_3981, one_smul]
    obtain ⟨-, aux_sym_8200, hconj⟩ := h_step_1427 1 (one_mem _) b c
    have h_step_12877 : aux_sym_175 1 b c * aux_sym_175 1 (-b) (-c) = 1 := by
      rw [aux_sym_8200]; simp [aux_sym_6869, h_step_27596]
    have h_step_46583 : aux_sym_175 1 (-b) (-c) * aux_sym_175 1 b c = 1 := by
      obtain ⟨-, h_step_38865, -⟩ := h_step_1427 1 (one_mem _) (-b) (-c)
      rw [h_step_38865]; simp [aux_sym_6869, h_step_27596]
    have hinv : (aux_sym_175 1 b c)⁻¹ = aux_sym_175 1 (-b) (-c) := Matrix.inv_eq_right_inv h_step_12877
    have hφ : ∀ (t : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ), aux_sym_2941 a → aux_sym_175 1 b c * aux_sym_241 t a v S * (aux_sym_175 1 b c)⁻¹ =
        aux_sym_241 t a (v - a * b + t • b) (S + aux_sym_6869 b v - (2 : ℚ)⁻¹ • aux_sym_6869 b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, h_step_12877, Matrix.mul_one]
      simp
    have h_step_49767 := (aux_sym_1068 true 𝔥 aux_sym_1872 L h_step_4223).1
    have h_step_43720 : ∀ (t : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ), a ∈ 𝔥 → v ∈ aux_sym_1872 → S ∈ L →
        aux_sym_175 1 b c * aux_sym_241 t a v S * (aux_sym_175 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha aux_sym_6589 hS
      exact (h_step_16956 _).1 ((h_step_49767 _).2 ⟨t, by simp, a, ha, v, aux_sym_6589, S, hS, rfl⟩)
    have aux_sym_7917 : ∀ {k : ℕ} (M : AuxNs196 (g + r) ℤ), k ≤ 8 → aux_sym_8581 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (aux_le_lem_4572 g r N hk)
    have h_step_411 : ∀ P Q : AuxNs196 (g + r) ℚ, aux_sym_175 1 b c * (P + Q) * (aux_sym_175 1 b c)⁻¹ =
        aux_sym_175 1 b c * P * (aux_sym_175 1 b c)⁻¹ + aux_sym_175 1 b c * Q * (aux_sym_175 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : AuxNs196 (g + r) ℚ), aux_sym_175 1 b c * (t • P) * (aux_sym_175 1 b c)⁻¹ =
        t • (aux_sym_175 1 b c * P * (aux_sym_175 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have aux_sym_4425 : aux_sym_175 1 b c * (0 : AuxNs196 (g + r) ℚ) * (aux_sym_175 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have h_step_27813 : aux_sym_175 1 b c * (aux_sym_175 1 (-b) (-c) * A * aux_sym_175 1 b c) * (aux_sym_175 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_12877, Matrix.one_mul, Matrix.mul_assoc, h_step_12877, Matrix.mul_one]
    have h_step_55233 : aux_sym_175 1 (-b) (-c) * A * aux_sym_175 1 b c ∈ mk true 𝔥 aux_sym_1872 L := (h_step_16956 _).2 (by rw [h_step_27813]; exact hA)
    obtain ⟨t, -, a, ha, v, aux_sym_6589, S, hS, hXe⟩ := (h_step_49767 _).1 h_step_55233
    have h_step_31253 : aux_sym_241 t a v S = t • aux_sym_241 1 0 0 0 + aux_sym_241 0 a 0 0 + aux_sym_241 0 0 v 0 + aux_sym_241 0 0 0 S := by
      rw [aux_sym_7385, aux_sym_7463, aux_sym_7463, aux_sym_7463]; simp
    rw [← h_step_27813, hXe, h_step_31253, h_step_411, h_step_411, h_step_411, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine aux_lem_3944 (q : ℚ) h_step_3981 (h_step_43720 1 0 0 0 𝔥.zero_mem aux_sym_1872.zero_mem L.zero_mem) (auxDef_9971 q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have h_step_6083 : aux_sym_8581 (Y ^ 2) ((2 : ℤ) • S₀) := of_matrix_lem_221 h_step_33655 2 (by rw [pow_one]; norm_num; linarith) h_step_25908
        refine aux_sym_7917 _ (show 3 ≤ 8 by norm_num) (aux_lem_4500 h_step_33655 h_step_5591 ?_ (matrix_lem_43 (pow_nonneg h_step_33655 2)) (of_matrix_lem_29 h_step_40752 h_step_29770 (by norm_num)) h_step_6083)
        rw [abs_of_pos h_step_20504]; nlinarith
      · rw [aux_eq_lem_6546, hφ 1 0 0 0 aux_lem_22873, aux_sym_7385, h_step_13759, eq_of_matrix_lem_815, hSc]
        congr 1 <;> simp [aux_sym_6869] <;> module
    ·
      refine submodule_mem_lem_6 _ (fun a => aux_sym_175 1 b c * aux_sym_241 0 a 0 0 * (aux_sym_175 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (h_step_39911 ha)
      · beta_reduce; rw [aux_sym_10532]; exact aux_sym_4425
      · intro x y; beta_reduce; rw [← h_step_411, aux_sym_7463]; simp
      · intro s x; beta_reduce; rw [← conj_smul, aux_sym_7385]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have h_step_48066 : aux_sym_8581 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans h_step_21492
      refine aux_lem_3944 (2 * (q : ℚ) ^ 2) (by positivity) (h_step_43720 0 _ 0 0 ha₀ aux_sym_1872.zero_mem L.zero_mem)
        (auxDef_9971 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-auxDef_6759 V₀ (A₀ * V₀))) ?_ ?_
      · have h_step_1720 : aux_sym_8581 (Y ^ 3) (A₀ * V₀) := of_matrix_card_lem_7 h_step_33655 hcard h_step_48066 h_step_29770
        have h_step_48525 : aux_sym_8581 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := of_matrix_lem_29 h_step_40752 (of_matrix_lem_221 h_step_33655 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) h_step_48066 : aux_sym_8581 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : aux_sym_8581 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := of_matrix_lem_89 (of_matrix_lem_29 h_step_40752 (of_matrix_lem_221 h_step_33655 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) h_step_1720 : aux_sym_8581 (Y ^ (1 + 3)) _) (by norm_num))
        have h_step_55603 : aux_sym_8581 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_lem_202 h_step_1720) aux_sym_5952) h_step_29770
        have h_step_8476 : aux_sym_8581 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_lem_202 h_step_29770) aux_sym_5952) h_step_1720
        have h_step_54981 : aux_sym_8581 (Y ^ 7) (-auxDef_6759 V₀ (A₀ * V₀)) := of_matrix_lem_89 (of_matrix_lem_123 h_step_33477 h_step_55603 h_step_8476)
        exact aux_sym_7917 _ (show 8 ≤ 8 by norm_num) (aux_lem_4500 h_step_33655 h_step_5591 (by simp; positivity) h_step_48525 h2' h_step_54981)
      · rw [aux_eq_lem_6546, hφ 0 _ 0 0 (h_step_4223.1 _ ha₀), aux_sym_7385, eq_of_matrix_lem_815, eq_of_matrix_lem_231, eq_of_matrix_lem_815, eq_of_matrix_lem_672, eq_of_matrix_lem_231,
          aux_eq_lem_4336, eq_of_matrix_lem_672, h_step_13759]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [aux_eq_lem_4821, aux_eq_zero_lem_1303]; push_cast; module
    ·
      refine submodule_mem_lem_6 _ (fun v => aux_sym_175 1 b c * aux_sym_241 0 0 v 0 * (aux_sym_175 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (aux_sym_6184 aux_sym_6589)
      · beta_reduce; rw [aux_sym_10532]; exact aux_sym_4425
      · intro x y; beta_reduce; rw [← h_step_411, aux_sym_7463]; simp
      · intro s x; beta_reduce; rw [← conj_smul, aux_sym_7385]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have h_step_21954 : aux_sym_8581 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans h_step_21492
      refine aux_lem_3944 (q : ℚ) h_step_3981 (h_step_43720 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (auxDef_9971 0 0 ((q : ℤ) • V₁) (auxDef_6759 V₀ V₁)) ?_ ?_
      · have h_step_48525 : aux_sym_8581 (Y ^ 5) ((q : ℤ) • V₁) := of_matrix_lem_29 h_step_40752 (of_matrix_lem_221 h_step_33655 _ (by
          rw [pow_one, abs_of_pos h_step_20504]; linarith) h_step_21954 : aux_sym_8581 (Y ^ (1 + 1)) _) (by norm_num)
        have h_step_55603 : aux_sym_8581 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_lem_202 h_step_21954) aux_sym_5952) h_step_29770
        have h_step_8476 : aux_sym_8581 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_lem_202 h_step_29770) aux_sym_5952) h_step_21954
        exact aux_sym_7917 _ (show 6 ≤ 8 by norm_num) (aux_lem_4500 h_step_33655 h_step_5591 (by simp; positivity) (matrix_lem_43 (pow_nonneg h_step_33655 5)) h_step_48525
          (of_matrix_lem_123 h_step_33477 h_step_55603 h_step_8476))
      · rw [aux_eq_lem_6546, hφ 0 0 _ 0 aux_lem_22873, aux_sym_7385, eq_of_matrix_lem_815, aux_eq_lem_4336, h_step_13759]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), aux_eq_lem_4821]; simp [aux_sym_6869]
    ·
      refine submodule_mem_lem_6 _ (fun S => aux_sym_175 1 b c * aux_sym_241 0 0 0 S * (aux_sym_175 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [aux_sym_10532]; exact aux_sym_4425
      · intro x y; beta_reduce; rw [← h_step_411, aux_sym_7463]; simp
      · intro s x; beta_reduce; rw [← conj_smul, aux_sym_7385]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have h_step_49944 : aux_sym_8581 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans h_step_21492
      refine aux_lem_3944 1 one_ne_zero (h_step_43720 0 0 0 _ 𝔥.zero_mem aux_sym_1872.zero_mem hS₁) (auxDef_9971 0 0 0 S₂) ?_ ?_
      · exact aux_sym_7917 _ (show 2 ≤ 8 by norm_num) (aux_lem_4500 h_step_33655 h_step_5591 (by rw [abs_zero]; exact pow_nonneg h_step_33655 _) (matrix_lem_43 (pow_nonneg h_step_33655 1))
          (matrix_lem_43 (pow_nonneg h_step_33655 1)) h_step_49944)
      · rw [aux_eq_lem_6546, hφ 0 0 0 _ aux_lem_22873, one_smul]; simp [aux_sym_6869]
  ·
    intro N γ 𝔮 h_step_15204 hγ h_step_10321 h_step_16956 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have aux_sym_6804 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have aux_sym_2752 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_step_33655 : 0 ≤ Y := by positivity
    have h_step_21492 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (aux_sym_6975 (g + r)) : ℤ) ≤ Y := by
      simp only [aux_sym_6975, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have h_step_43789 : aux_sym_8581 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_step_21492
    have h_step_45907 : aux_sym_8581 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := h_step_10321 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_step_21492
    have aux_sym_5944 : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have h_step_15938 : aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = 1 := by
      rw [show aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (eq_of_matrix_lem_672 _ _).symm, aux_sym_5944]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h_step_7300 : aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = 1 := by
      rw [show aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (eq_of_matrix_lem_672 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (aux_sym_345 γ.1)⁻¹ = aux_sym_345 γ⁻¹.1 := Matrix.inv_eq_left_inv h_step_15938
    intro A hA
    have hA' : aux_sym_345 γ.1 * A * (aux_sym_345 γ.1)⁻¹ ∈ h_step_15204.toSubmodule := (h_step_16956 A).1 hA
    have h_step_14939 : aux_sym_345 γ⁻¹.1 * (aux_sym_345 γ.1 * A * (aux_sym_345 γ.1)⁻¹) * aux_sym_345 γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_15938, Matrix.one_mul, Matrix.mul_assoc, h_step_15938, Matrix.mul_one]
    rw [← h_step_14939]
    refine submodule_mem_lem_6 _ (fun X => aux_sym_345 γ⁻¹.1 * X * aux_sym_345 γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have aux_sym_2192 : aux_sym_8581 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans h_step_21492
      refine aux_lem_3944 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (h_step_16956 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_7300, Matrix.one_mul, Matrix.mul_assoc, h_step_7300, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := of_matrix_card_lem_7 h_step_33655 hcard (of_matrix_card_lem_7 h_step_33655 hcard h_step_45907 aux_sym_2192) h_step_43789 i j
        exact hb.trans (aux_le_lem_4572 g r N (by norm_num))
      · rw [one_smul, eq_of_matrix_lem_672, eq_of_matrix_lem_672]; rfl
end aux_sym_2832.AuxNs233
