import Proofs.MatrixLinear.MatrixLinearNs1840SumMem1990
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs74
open Matrix OptimalSubvarieties MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsMatrixAbsMatrixLePred {m n : Type} (K : ℤ) (M : Matrix m n ℤ) : Prop := ∀ i j, |M i j| ≤ K

section
variable {m n p : Type}

theorem matrix_linear_eq_of_matrix_lem_1034 [Fintype n] (M : Matrix m n ℤ) (M' : Matrix n p ℤ) :
    (M * M').map (Int.cast : ℤ → ℚ) = M.map Int.cast * M'.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_eq_lem_2622 (t : ℤ) (M : Matrix m n ℤ) : (t • M).map (Int.cast : ℤ → ℚ) = (t : ℚ) • M.map Int.cast := by
  ext i j; simp
theorem matrix_eq_lem_756 (M : Matrix m n ℤ) : (-M).map (Int.cast : ℤ → ℚ) = -M.map Int.cast := by
  ext i j; simp
theorem matrix_eq_lem_1554 (M M' : Matrix m n ℤ) : (M - M').map (Int.cast : ℤ → ℚ) = M.map Int.cast - M'.map Int.cast := by
  ext i j; simp
theorem matrix_le_lem_148 (M : Matrix m n ℤ) : Mᵀ.map (Int.cast : ℤ → ℚ) = (M.map Int.cast)ᵀ := by
  ext i j; simp

theorem matrix_eq_lem_1390 {K K' : ℤ} {M : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred K M) (hK : K ≤ K') : IsMatrixAbsMatrixLePred K' M := fun i j => (h i j).trans hK
theorem matrix_eq_lem_726 {K : ℤ} {M : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred K M) : IsMatrixAbsMatrixLePred K (-M) := fun i j => by simpa using h i j
theorem matrix_eq_lem_1546 {K : ℤ} {M : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred K M) : IsMatrixAbsMatrixLePred K Mᵀ := fun i j => h j i
theorem matrix_eq_lem_104 {K K' : ℤ} {M M' : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred K M) (h' : IsMatrixAbsMatrixLePred K' M') : IsMatrixAbsMatrixLePred (K + K') (M + M') :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem matrix_abs_le_lem_32 {K K' : ℤ} {M M' : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred K M) (h' : IsMatrixAbsMatrixLePred K' M') : IsMatrixAbsMatrixLePred (K + K') (M - M') :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (h' i j))
theorem matrix_card_eq_of_abs_lem {K T : ℤ} (t : ℤ) {M : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred K M) (ht : |t| ≤ T) (hK : 0 ≤ K) : IsMatrixAbsMatrixLePred (T * K) (t • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul ht (h i j) (abs_nonneg _) ((abs_nonneg _).trans ht)
theorem card_prop_of_matrix_lem_6 [Fintype n] {K K' : ℤ} {M : Matrix m n ℤ} {M' : Matrix n p ℤ}
    (h : IsMatrixAbsMatrixLePred K M) (h' : IsMatrixAbsMatrixLePred K' M') : IsMatrixAbsMatrixLePred (Fintype.card n * K * K') (M * M') := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ (Finset.univ : Finset n), |M i k * M' k j| ≤ K * K' := fun k _ => by
    rw [abs_mul]; exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem matrix_linear_prop_of_matrix_card_lem_4 [Fintype n] {Y : ℤ} {a b : ℕ} (hY : 0 ≤ Y) (hn : (Fintype.card n : ℤ) ≤ Y)
    {M : Matrix m n ℤ} {M' : Matrix n p ℤ} (h : IsMatrixAbsMatrixLePred (Y ^ a) M) (h' : IsMatrixAbsMatrixLePred (Y ^ b) M') : IsMatrixAbsMatrixLePred (Y ^ (a + b + 1)) (M * M') :=
  matrix_eq_lem_1390 (card_prop_of_matrix_lem_6 h h') (by
    rw [show Y ^ (a + b + 1) = Y * Y ^ a * Y ^ b by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (pow_nonneg hY _)) (pow_nonneg hY _))
theorem matrix_le_lem_18 {Y : ℤ} {a b : ℕ} (hY : 1 ≤ Y) {M : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred (Y ^ a) M) (hab : a ≤ b) : IsMatrixAbsMatrixLePred (Y ^ b) M :=
  matrix_eq_lem_1390 h (pow_le_pow_right₀ hY hab)
theorem matrix_linear_prop_of_matrix_lem_68 {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred (Y ^ a) M) (h' : IsMatrixAbsMatrixLePred (Y ^ a) M') :
    IsMatrixAbsMatrixLePred (Y ^ (a + 1)) (M + M') :=
  matrix_eq_lem_1390 (matrix_eq_lem_104 h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem matrix_linear_prop_of_matrix_lem_72 {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred (Y ^ a) M) (h' : IsMatrixAbsMatrixLePred (Y ^ a) M') :
    IsMatrixAbsMatrixLePred (Y ^ (a + 1)) (M - M') :=
  matrix_eq_lem_1390 (matrix_abs_le_lem_32 h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem matrix_linear_prop_of_matrix_abs_lem_8 {Y : ℤ} {a s : ℕ} (hY : 0 ≤ Y) (t : ℤ) (ht : |t| ≤ Y ^ s) {M : Matrix m n ℤ} (h : IsMatrixAbsMatrixLePred (Y ^ a) M) :
    IsMatrixAbsMatrixLePred (Y ^ (s + a)) (t • M) := by
  rw [pow_add]; exact matrix_card_eq_of_abs_lem t h ht (pow_nonneg hY _)
end

section
variable {g r : ℕ}
def matrixLinearDef_1142 (c : ℤ) (a : AbelianHeightsNs14 g ℤ) (v : MatrixLinearNs2262 g r ℤ) (S : MatrixLinearNs1734 r ℤ) : AbelianHeightsNs14 (g + r) ℤ :=
  reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
    (fromBlocks (diagonal fun _ => -c) S 0 (diagonal fun _ => c)))
def matrixLinearDef_748 (p q : MatrixLinearNs2262 g r ℤ) : MatrixLinearNs1734 r ℤ := qᵀ * J (Fin g) ℤ * p - pᵀ * J (Fin g) ℤ * q

theorem abs_lt_lem_276 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℚ) = J (Fin g) ℚ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem matrix_abs_lt_lem_78 : IsMatrixAbsMatrixLePred 1 (J (Fin g) ℤ) := by
  intro i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem matrix_linear_eq_lem_5534 (c : ℤ) (a : AbelianHeightsNs14 g ℤ) (v : MatrixLinearNs2262 g r ℤ) (S : MatrixLinearNs1734 r ℤ) :
    (matrixLinearDef_1142 c a v S).map (Int.cast : ℤ → ℚ) = linearRecurrenceDef (c : ℚ) (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := by
  ext i j
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  simp only [matrixLinearDef_1142, linearRecurrenceDef, core_arithmetic_eq_lem_17920, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [Matrix.mul_apply, ← abs_lt_lem_276, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply] <;> (try split_ifs) <;> simp

theorem matrix_eq_lem_806 (p q : MatrixLinearNs2262 g r ℤ) : (matrixLinearDef_748 p q).map (Int.cast : ℤ → ℚ) = matrixLinearDef_962 (p.map Int.cast) (q.map Int.cast) := by
  simp only [matrixLinearDef_748, matrixLinearDef_962, matrix_eq_lem_1554, matrix_linear_eq_of_matrix_lem_1034, matrix_le_lem_148, abs_lt_lem_276]
  rfl

section
variable {a b c d : Type}
theorem matrix_linear_prop_of_matrix_lem_248 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} {C : Matrix b c ℤ} {D : Matrix b d ℤ}
    (hA : IsMatrixAbsMatrixLePred K A) (hB : IsMatrixAbsMatrixLePred K B) (hC : IsMatrixAbsMatrixLePred K C) (hD : IsMatrixAbsMatrixLePred K D) : IsMatrixAbsMatrixLePred K (fromBlocks A B C D) := by
  intro i j; rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j
theorem matrix_abs_eq_lem_14 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} (hA : IsMatrixAbsMatrixLePred K A) (hB : IsMatrixAbsMatrixLePred K B) : IsMatrixAbsMatrixLePred K (fromCols A B) := by
  intro i j; rcases j with j | j
  · exact hA i j
  · exact hB i j
theorem matrix_abs_le_lem_18 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix b c ℤ} (hA : IsMatrixAbsMatrixLePred K A) (hB : IsMatrixAbsMatrixLePred K B) : IsMatrixAbsMatrixLePred K (fromRows A B) := by
  intro i j; rcases i with i | i
  · exact hA i j
  · exact hB i j
theorem matrix_abs_le_lem_8 {K : ℤ} (hK : 0 ≤ K) : IsMatrixAbsMatrixLePred K (0 : Matrix a c ℤ) := fun i j => by simpa using hK
theorem matrix_eq_of_abs_lem_2 [DecidableEq a] {K x : ℤ} (hK : 0 ≤ K) (hx : |x| ≤ K) : IsMatrixAbsMatrixLePred K (diagonal fun _ : a => x) := by
  intro i j; rw [diagonal_apply]; split_ifs
  · exact hx
  · simpa using hK
theorem matrix_linear_prop_of_matrix_lem_150 {K : ℤ} {c' d' : Type} (e : a ≃ c') (f : b ≃ d') {M : Matrix a b ℤ} (h : IsMatrixAbsMatrixLePred K M) :
    IsMatrixAbsMatrixLePred K (reindex e f M) := fun i j => h _ _
end

theorem matrix_linear_prop_of_abs_lem_6 {Y : ℤ} {k : ℕ} (hY : 0 ≤ Y) (hg : (2 * g + 1 : ℤ) ≤ Y) {c : ℤ} {a : AbelianHeightsNs14 g ℤ} {v : MatrixLinearNs2262 g r ℤ} {S : MatrixLinearNs1734 r ℤ}
    (hc : |c| ≤ Y ^ k) (ha : IsMatrixAbsMatrixLePred (Y ^ k) a) (core_arithmetic_eq_lem_15176 : IsMatrixAbsMatrixLePred (Y ^ k) v) (hS : IsMatrixAbsMatrixLePred (Y ^ k) S) : IsMatrixAbsMatrixLePred (Y ^ (k + 1)) (matrixLinearDef_1142 c a v S) := by
  have hK : (0 : ℤ) ≤ Y ^ k := pow_nonneg hY k
  have h_step_hyp_5540 := card_prop_of_matrix_lem_6 (matrix_eq_lem_1546 core_arithmetic_eq_lem_15176) (matrix_abs_lt_lem_78 (g := g))
  have h_le_hyp_2772 : Y ^ k ≤ Y ^ (k + 1) := by rw [pow_succ]; nlinarith
  have h_le_hyp_12792 : (Fintype.card (artinGaloisDef_1040 g) : ℤ) * Y ^ k * 1 ≤ Y ^ (k + 1) := by
    rw [pow_succ]; simp only [artinGaloisDef_1040, Fintype.card_sum, Fintype.card_fin]; push_cast; nlinarith
  have h0 : (0 : ℤ) ≤ Y ^ (k + 1) := pow_nonneg hY _
  have hc' : |-c| ≤ Y ^ (k + 1) := by rw [abs_neg]; exact hc.trans h_le_hyp_2772
  exact matrix_linear_prop_of_matrix_lem_150 _ _ (matrix_linear_prop_of_matrix_lem_248 (matrix_eq_lem_1390 ha h_le_hyp_2772) (matrix_abs_eq_lem_14 (matrix_abs_le_lem_8 h0) (matrix_eq_lem_1390 core_arithmetic_eq_lem_15176 h_le_hyp_2772))
    (matrix_abs_le_lem_18 (matrix_eq_lem_726 (matrix_eq_lem_1390 h_step_hyp_5540 h_le_hyp_12792)) (matrix_abs_le_lem_8 h0))
    (matrix_linear_prop_of_matrix_lem_248 (matrix_eq_of_abs_lem_2 h0 hc') (matrix_eq_lem_1390 hS h_le_hyp_2772) (matrix_abs_le_lem_8 h0) (matrix_eq_of_abs_lem_2 h0 (hc.trans h_le_hyp_2772))))
end

theorem submodule_mem_lem_42 {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (s : Set V) (f : V → W) (T : Submodule ℚ W) (h0 : f 0 = 0) (matrix_linear_le_lem_250 : ∀ x y, f (x + y) = f x + f y)
    (supp_deg_mem_lem : ∀ (t : ℚ) x, f (t • x) = t • f x) (hs : ∀ x ∈ s, f x ∈ T) : ∀ x ∈ Submodule.span ℚ s, f x ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [h0]; exact T.zero_mem
  | add x y _ _ hx hy => rw [matrix_linear_le_lem_250]; exact T.add_mem hx hy
  | smul t x _ hx => rw [supp_deg_mem_lem]; exact T.smul_mem t hx

theorem submodule_matrix_abs_exists_lem_2 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N' : ℕ} {Z : Matrix m n ℚ} (t : ℚ) (ht : t ≠ 0)
    (IsConvexMeasureExistsPred82 : Z ∈ U) (B : Matrix m n ℤ) (hB : ∀ i j, |B i j| ≤ (N' : ℤ)) (h_step_hyp_11636 : B.map Int.cast = t • Z) :
    Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧ B.map (Int.cast : ℤ → ℚ) = A} := by
  have hmem : t • Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧
      B.map (Int.cast : ℤ → ℚ) = A} :=
    Submodule.subset_span ⟨U.smul_mem t IsConvexMeasureExistsPred82, B, hB, h_step_hyp_11636⟩
  have := Submodule.smul_mem _ t⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

theorem matrix_eq_zero_lem_96 {g r : ℕ} (s s' : ℚ) (p p' : MatrixLinearNs2262 g r ℚ) : matrixLinearDef_962 (s • p) (s' • p') = (s * s') • matrixLinearDef_962 p p' := by
  simp only [matrixLinearDef_962, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  congr 2 <;> ring

theorem matrix_linear_eq_zero_lem_1008 {g r : ℕ} (p : MatrixLinearNs2262 g r ℚ) : matrixLinearDef_962 p 0 = 0 := by simp [matrixLinearDef_962]

theorem matrix_linear_le_lem_1696 {g : ℕ} : PolynomialRingsNs660 (0 : AbelianHeightsNs14 g ℚ) := by simp [PolynomialRingsNs660]

theorem matrix_linear_le_lem_1064 (g r N : ℕ) {k : ℕ} (hk : k ≤ 8) :
    (((2 * (g + r) + 2 : ℕ) : ℤ) * ((N : ℤ) + 2)) ^ k ≤ (((N + 2) ^ ((2 * (g + r) + 2 + 1) * 8) : ℕ) : ℤ) := by
  set C := 2 * (g + r) + 2
  have h1 : C < 2 ^ C := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.abs_le_lem_2432 C
      | exact Nat.lt_pow_self (by norm_num) C
  have h2 : (C : ℤ) ≤ ((N : ℤ) + 2) ^ C := by
    have h3 : (C : ℤ) ≤ 2 ^ C := by exact_mod_cast h1.le
    refine h3.trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]) C
  have hN : (1 : ℤ) ≤ (N : ℤ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  have hY : (C : ℤ) * ((N : ℤ) + 2) ≤ ((N : ℤ) + 2) ^ (C + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have h_le_hyp_11368 : (1 : ℤ) ≤ (C : ℤ) * ((N : ℤ) + 2) := by
    have : (1 : ℤ) ≤ C := by simp [C]; omega
    nlinarith
  push_cast
  calc ((C : ℤ) * ((N : ℤ) + 2)) ^ k ≤ ((C : ℤ) * ((N : ℤ) + 2)) ^ 8 := pow_le_pow_right₀ h_le_hyp_11368 hk
    _ ≤ (((N : ℤ) + 2) ^ (C + 1)) ^ 8 := pow_le_pow_left₀ (by linarith) hY 8
    _ = ((N : ℤ) + 2) ^ ((C + 1) * 8) := by rw [← pow_mul]

theorem matrix_linear_eq_lem_870 (h1 : OptimalSubvarieties.IsMatrixLinearIffPred110) (h2 : OptimalSubvarieties.IsMatrixLinearIffPred122) : OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.IsSubmoduleProdEventuallyPred2 := by
  intro g r
  have h_eq_hyp_5132 := (h1 g r).1 ℚ
  have artin_galois_eq_lem_782 := (h1 g r).2.2.2
  obtain ⟨-, h_step_hyp_31274, h_step_hyp_1648⟩ := (h2 g r).1 ℚ
  have matrix_linear_eq_lem_13418 : linearRecurrenceDef (0 : ℚ) (0 : AbelianHeightsNs14 g ℚ) (0 : MatrixLinearNs2262 g r ℚ) 0 = 0 := by
    have := (h_eq_hyp_5132 0 0 1 0 0 0 0 0 0).1; simpa using this
  have matrix_linear_eq_lem_9388 : ∀ (t c : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ), t • linearRecurrenceDef c a v S = linearRecurrenceDef (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (h_eq_hyp_5132 0 c t 0 a 0 v 0 S).1; rw [matrix_linear_eq_lem_13418, zero_add] at this; simpa using this
  have matrix_linear_eq_lem_9472 : ∀ (c c' : ℚ) (a a' : AbelianHeightsNs14 g ℚ) (v v' : MatrixLinearNs2262 g r ℚ) (S S' : MatrixLinearNs1734 r ℚ), linearRecurrenceDef c a v S + linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (h_eq_hyp_5132 c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 MatrixLinearNs540 L 𝔮 hG
    obtain ⟨polynomial_rings_eq_lem_1442, h_dvd_hyp_110, -, h_step_hyp_53970, h_eq_hyp_2056, h_eq_hyp_688, h_mem_hyp_1386, h_iff_hyp_74, val_fld_3706, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have val_fld_4070 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have val_fld_1540 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_mem_hyp_2608 : 0 ≤ Y := by positivity
    have h_le_hyp_11368 : 1 ≤ Y := by nlinarith
    have h_mem_hyp_2592 : 2 ≤ Y := by nlinarith
    have h_ideal_eq_hyp_24 : (N : ℤ) ≤ Y := by nlinarith
    have h_le_hyp_11268 : (q : ℤ) ≤ N := by exact_mod_cast h_dvd_hyp_110
    have h_step_hyp_23164 : (0 : ℤ) < q := by exact_mod_cast polynomial_rings_eq_lem_1442
    have h_step_hyp_18246 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have h_step_hyp_6388 : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (artinGaloisDef_1040 g) : ℤ) ≤ Y := by
      simp only [artinGaloisDef_1040, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have matrix_eq_zero_lem_168 : IsMatrixAbsMatrixLePred (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact matrix_abs_lt_lem_78
    have h_step_hyp_33798 : IsMatrixAbsMatrixLePred (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (h_step_hyp_53970 i j).trans h_ideal_eq_hyp_24
    have h_step_hyp_29332 : IsMatrixAbsMatrixLePred (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (h_eq_hyp_2056 i j).trans h_ideal_eq_hyp_24
    have h_step_hyp_4534 : (q : ℚ) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_1442.ne'
    set b : MatrixLinearNs2262 g r ℚ := OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.matrixMatrixDef_222 q V₀ with hb
    set c : MatrixLinearNs1734 r ℚ := OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.matrixMatrixDef_222 q S₀ with hc
    have h_step_hyp_15584 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.matrixMatrixDef_222, smul_smul, mul_inv_cancel₀ h_step_hyp_4534, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840.matrixMatrixDef_222, smul_smul, mul_inv_cancel₀ h_step_hyp_4534, one_smul]
    obtain ⟨-, mvpoly_poly_tot_deg_le_lem_206, hconj⟩ := h_step_hyp_1648 1 (one_mem _) b c
    have h_step_hyp_14612 : combinatorics_graph_eq_lem_20 1 b c * combinatorics_graph_eq_lem_20 1 (-b) (-c) = 1 := by
      rw [mvpoly_poly_tot_deg_le_lem_206]; simp [matrixLinearDef_962, h_step_hyp_31274]
    have h_step_hyp_52614 : combinatorics_graph_eq_lem_20 1 (-b) (-c) * combinatorics_graph_eq_lem_20 1 b c = 1 := by
      obtain ⟨-, h_step_hyp_43992, -⟩ := h_step_hyp_1648 1 (one_mem _) (-b) (-c)
      rw [h_step_hyp_43992]; simp [matrixLinearDef_962, h_step_hyp_31274]
    have hinv : (combinatorics_graph_eq_lem_20 1 b c)⁻¹ = combinatorics_graph_eq_lem_20 1 (-b) (-c) := Matrix.inv_eq_right_inv h_step_hyp_14612
    have hφ : ∀ (t : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ), PolynomialRingsNs660 a → combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef t a v S * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ =
        linearRecurrenceDef t a (v - a * b + t • b) (S + matrixLinearDef_962 b v - (2 : ℚ)⁻¹ • matrixLinearDef_962 b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, h_step_hyp_14612, Matrix.mul_one]
      simp
    have h_le_hyp_13740 := (artin_galois_eq_lem_782 true 𝔥 MatrixLinearNs540 L h_eq_hyp_688).1
    have h_step_hyp_49390 : ∀ (t : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ), a ∈ 𝔥 → v ∈ MatrixLinearNs540 → S ∈ L →
        combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef t a v S * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha core_arithmetic_eq_lem_15176 hS
      exact (h_mem_hyp_1386 _).1 ((h_le_hyp_13740 _).2 ⟨t, by simp, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩)
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ {k : ℕ} (M : AbelianHeightsNs14 (g + r) ℤ), k ≤ 8 → IsMatrixAbsMatrixLePred (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (matrix_linear_le_lem_1064 g r N hk)
    have h_step_hyp_512 : ∀ P Q : AbelianHeightsNs14 (g + r) ℚ, combinatorics_graph_eq_lem_20 1 b c * (P + Q) * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ =
        combinatorics_graph_eq_lem_20 1 b c * P * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ + combinatorics_graph_eq_lem_20 1 b c * Q * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : AbelianHeightsNs14 (g + r) ℚ), combinatorics_graph_eq_lem_20 1 b c * (t • P) * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ =
        t • (combinatorics_graph_eq_lem_20 1 b c * P * (combinatorics_graph_eq_lem_20 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have artin_galois_eq_zero_lem_368 : combinatorics_graph_eq_lem_20 1 b c * (0 : AbelianHeightsNs14 (g + r) ℚ) * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have h_step_hyp_31534 : combinatorics_graph_eq_lem_20 1 b c * (combinatorics_graph_eq_lem_20 1 (-b) (-c) * A * combinatorics_graph_eq_lem_20 1 b c) * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_hyp_14612, Matrix.one_mul, Matrix.mul_assoc, h_step_hyp_14612, Matrix.mul_one]
    have h_le_hyp_15196 : combinatorics_graph_eq_lem_20 1 (-b) (-c) * A * combinatorics_graph_eq_lem_20 1 b c ∈ mk true 𝔥 MatrixLinearNs540 L := (h_mem_hyp_1386 _).2 (by rw [h_step_hyp_31534]; exact hA)
    obtain ⟨t, -, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, hXe⟩ := (h_le_hyp_13740 _).1 h_le_hyp_15196
    have h_exists_hyp_268 : linearRecurrenceDef t a v S = t • linearRecurrenceDef 1 0 0 0 + linearRecurrenceDef 0 a 0 0 + linearRecurrenceDef 0 0 v 0 + linearRecurrenceDef 0 0 0 S := by
      rw [matrix_linear_eq_lem_9388, matrix_linear_eq_lem_9472, matrix_linear_eq_lem_9472, matrix_linear_eq_lem_9472]; simp
    rw [← h_step_hyp_31534, hXe, h_exists_hyp_268, h_step_hyp_512, h_step_hyp_512, h_step_hyp_512, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine submodule_matrix_abs_exists_lem_2 (q : ℚ) h_step_hyp_4534 (h_step_hyp_49390 1 0 0 0 𝔥.zero_mem MatrixLinearNs540.zero_mem L.zero_mem) (matrixLinearDef_1142 q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have h_step_hyp_6958 : IsMatrixAbsMatrixLePred (Y ^ 2) ((2 : ℤ) • S₀) := matrix_linear_prop_of_matrix_abs_lem_8 h_mem_hyp_2608 2 (by rw [pow_one]; norm_num; linarith) h_step_hyp_29332
        refine supp_coeff_le_of_mvpoly_poly_lem_80 _ (show 3 ≤ 8 by norm_num) (matrix_linear_prop_of_abs_lem_6 h_mem_hyp_2608 h_step_hyp_6388 ?_ (matrix_abs_le_lem_8 (pow_nonneg h_mem_hyp_2608 2)) (matrix_le_lem_18 h_le_hyp_11368 h_step_hyp_33798 (by norm_num)) h_step_hyp_6958)
        rw [abs_of_pos h_step_hyp_23164]; nlinarith
      · rw [matrix_linear_eq_lem_5534, hφ 1 0 0 0 matrix_linear_le_lem_1696, matrix_linear_eq_lem_9388, h_step_hyp_15584, matrix_eq_lem_2622, hSc]
        congr 1 <;> simp [matrixLinearDef_962] <;> module
    ·
      refine submodule_mem_lem_42 _ (fun a => combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef 0 a 0 0 * (combinatorics_graph_eq_lem_20 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (h_iff_hyp_74 ha)
      · beta_reduce; rw [matrix_linear_eq_lem_13418]; exact artin_galois_eq_zero_lem_368
      · intro x y; beta_reduce; rw [← h_step_hyp_512, matrix_linear_eq_lem_9472]; simp
      · intro s x; beta_reduce; rw [← conj_smul, matrix_linear_eq_lem_9388]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have h_step_hyp_54282 : IsMatrixAbsMatrixLePred (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans h_ideal_eq_hyp_24
      refine submodule_matrix_abs_exists_lem_2 (2 * (q : ℚ) ^ 2) (by positivity) (h_step_hyp_49390 0 _ 0 0 ha₀ MatrixLinearNs540.zero_mem L.zero_mem)
        (matrixLinearDef_1142 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-matrixLinearDef_748 V₀ (A₀ * V₀))) ?_ ?_
      · have h_step_hyp_1986 : IsMatrixAbsMatrixLePred (Y ^ 3) (A₀ * V₀) := matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard h_step_hyp_54282 h_step_hyp_33798
        have h_eq_hyp_8490 : IsMatrixAbsMatrixLePred (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := matrix_le_lem_18 h_le_hyp_11368 (matrix_linear_prop_of_matrix_abs_lem_8 h_mem_hyp_2608 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) h_step_hyp_54282 : IsMatrixAbsMatrixLePred (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : IsMatrixAbsMatrixLePred (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := matrix_eq_lem_726 (matrix_le_lem_18 h_le_hyp_11368 (matrix_linear_prop_of_matrix_abs_lem_8 h_mem_hyp_2608 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) h_step_hyp_1986 : IsMatrixAbsMatrixLePred (Y ^ (1 + 3)) _) (by norm_num))
        have h_ideal_hyp_152 : IsMatrixAbsMatrixLePred (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_eq_lem_1546 h_step_hyp_1986) matrix_eq_zero_lem_168) h_step_hyp_33798
        have h_step_hyp_9642 : IsMatrixAbsMatrixLePred (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_eq_lem_1546 h_step_hyp_33798) matrix_eq_zero_lem_168) h_step_hyp_1986
        have h_eq_hyp_9622 : IsMatrixAbsMatrixLePred (Y ^ 7) (-matrixLinearDef_748 V₀ (A₀ * V₀)) := matrix_eq_lem_726 (matrix_linear_prop_of_matrix_lem_72 h_mem_hyp_2592 h_ideal_hyp_152 h_step_hyp_9642)
        exact supp_coeff_le_of_mvpoly_poly_lem_80 _ (show 8 ≤ 8 by norm_num) (matrix_linear_prop_of_abs_lem_6 h_mem_hyp_2608 h_step_hyp_6388 (by simp; positivity) h_eq_hyp_8490 h2' h_eq_hyp_9622)
      · rw [matrix_linear_eq_lem_5534, hφ 0 _ 0 0 (h_eq_hyp_688.1 _ ha₀), matrix_linear_eq_lem_9388, matrix_eq_lem_2622, matrix_eq_lem_756, matrix_eq_lem_2622, matrix_linear_eq_of_matrix_lem_1034, matrix_eq_lem_756,
          matrix_eq_lem_806, matrix_linear_eq_of_matrix_lem_1034, h_step_hyp_15584]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [matrix_eq_zero_lem_96, matrix_linear_eq_zero_lem_1008]; push_cast; module
    ·
      refine submodule_mem_lem_42 _ (fun v => combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef 0 0 v 0 * (combinatorics_graph_eq_lem_20 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (val_fld_3706 core_arithmetic_eq_lem_15176)
      · beta_reduce; rw [matrix_linear_eq_lem_13418]; exact artin_galois_eq_zero_lem_368
      · intro x y; beta_reduce; rw [← h_step_hyp_512, matrix_linear_eq_lem_9472]; simp
      · intro s x; beta_reduce; rw [← conj_smul, matrix_linear_eq_lem_9388]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have h_step_hyp_24804 : IsMatrixAbsMatrixLePred (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans h_ideal_eq_hyp_24
      refine submodule_matrix_abs_exists_lem_2 (q : ℚ) h_step_hyp_4534 (h_step_hyp_49390 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (matrixLinearDef_1142 0 0 ((q : ℤ) • V₁) (matrixLinearDef_748 V₀ V₁)) ?_ ?_
      · have h_eq_hyp_8490 : IsMatrixAbsMatrixLePred (Y ^ 5) ((q : ℤ) • V₁) := matrix_le_lem_18 h_le_hyp_11368 (matrix_linear_prop_of_matrix_abs_lem_8 h_mem_hyp_2608 _ (by
          rw [pow_one, abs_of_pos h_step_hyp_23164]; linarith) h_step_hyp_24804 : IsMatrixAbsMatrixLePred (Y ^ (1 + 1)) _) (by norm_num)
        have h_ideal_hyp_152 : IsMatrixAbsMatrixLePred (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_eq_lem_1546 h_step_hyp_24804) matrix_eq_zero_lem_168) h_step_hyp_33798
        have h_step_hyp_9642 : IsMatrixAbsMatrixLePred (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_eq_lem_1546 h_step_hyp_33798) matrix_eq_zero_lem_168) h_step_hyp_24804
        exact supp_coeff_le_of_mvpoly_poly_lem_80 _ (show 6 ≤ 8 by norm_num) (matrix_linear_prop_of_abs_lem_6 h_mem_hyp_2608 h_step_hyp_6388 (by simp; positivity) (matrix_abs_le_lem_8 (pow_nonneg h_mem_hyp_2608 5)) h_eq_hyp_8490
          (matrix_linear_prop_of_matrix_lem_72 h_mem_hyp_2592 h_ideal_hyp_152 h_step_hyp_9642))
      · rw [matrix_linear_eq_lem_5534, hφ 0 0 _ 0 matrix_linear_le_lem_1696, matrix_linear_eq_lem_9388, matrix_eq_lem_2622, matrix_eq_lem_806, h_step_hyp_15584]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), matrix_eq_zero_lem_96]; simp [matrixLinearDef_962]
    ·
      refine submodule_mem_lem_42 _ (fun S => combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef 0 0 0 S * (combinatorics_graph_eq_lem_20 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [matrix_linear_eq_lem_13418]; exact artin_galois_eq_zero_lem_368
      · intro x y; beta_reduce; rw [← h_step_hyp_512, matrix_linear_eq_lem_9472]; simp
      · intro s x; beta_reduce; rw [← conj_smul, matrix_linear_eq_lem_9388]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have h_step_hyp_56436 : IsMatrixAbsMatrixLePred (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans h_ideal_eq_hyp_24
      refine submodule_matrix_abs_exists_lem_2 1 one_ne_zero (h_step_hyp_49390 0 0 0 _ 𝔥.zero_mem MatrixLinearNs540.zero_mem hS₁) (matrixLinearDef_1142 0 0 0 S₂) ?_ ?_
      · exact supp_coeff_le_of_mvpoly_poly_lem_80 _ (show 2 ≤ 8 by norm_num) (matrix_linear_prop_of_abs_lem_6 h_mem_hyp_2608 h_step_hyp_6388 (by rw [abs_zero]; exact pow_nonneg h_mem_hyp_2608 _) (matrix_abs_le_lem_8 (pow_nonneg h_mem_hyp_2608 1))
          (matrix_abs_le_lem_8 (pow_nonneg h_mem_hyp_2608 1)) h_step_hyp_56436)
      · rw [matrix_linear_eq_lem_5534, hφ 0 0 0 _ matrix_linear_le_lem_1696, one_smul]; simp [matrixLinearDef_962]
  ·
    intro N γ 𝔮 val_fld_1926 hγ h_eq_hyp_1808 h_mem_hyp_1386 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have val_fld_4070 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have val_fld_1540 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_mem_hyp_2608 : 0 ≤ Y := by positivity
    have h_ideal_eq_hyp_24 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (artinGaloisDef_1040 (g + r)) : ℤ) ≤ Y := by
      simp only [artinGaloisDef_1040, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have h_step_hyp_49466 : IsMatrixAbsMatrixLePred (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_ideal_eq_hyp_24
    have h_step_hyp_51846 : IsMatrixAbsMatrixLePred (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := h_eq_hyp_1808 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_ideal_eq_hyp_24
    have IsConvexMeasureExistsPred82 : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have h_zmod_eq_hyp_20 : combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = 1 := by
      rw [show combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (matrix_linear_eq_of_matrix_lem_1034 _ _).symm, IsConvexMeasureExistsPred82]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h_step_hyp_8310 : combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = 1 := by
      rw [show combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (matrix_linear_eq_of_matrix_lem_1034 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (combinatoricsGraphDef_32 γ.1)⁻¹ = combinatoricsGraphDef_32 γ⁻¹.1 := Matrix.inv_eq_left_inv h_zmod_eq_hyp_20
    intro A hA
    have hA' : combinatoricsGraphDef_32 γ.1 * A * (combinatoricsGraphDef_32 γ.1)⁻¹ ∈ val_fld_1926.toSubmodule := (h_mem_hyp_1386 A).1 hA
    have h_step_hyp_16948 : combinatoricsGraphDef_32 γ⁻¹.1 * (combinatoricsGraphDef_32 γ.1 * A * (combinatoricsGraphDef_32 γ.1)⁻¹) * combinatoricsGraphDef_32 γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_zmod_eq_hyp_20, Matrix.one_mul, Matrix.mul_assoc, h_zmod_eq_hyp_20, Matrix.mul_one]
    rw [← h_step_hyp_16948]
    refine submodule_mem_lem_42 _ (fun X => combinatoricsGraphDef_32 γ⁻¹.1 * X * combinatoricsGraphDef_32 γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have val_fld_1154 : IsMatrixAbsMatrixLePred (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans h_ideal_eq_hyp_24
      refine submodule_matrix_abs_exists_lem_2 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (h_mem_hyp_1386 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_step_hyp_8310, Matrix.one_mul, Matrix.mul_assoc, h_step_hyp_8310, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard (matrix_linear_prop_of_matrix_card_lem_4 h_mem_hyp_2608 hcard h_step_hyp_51846 val_fld_1154) h_step_hyp_49466 i j
        exact hb.trans (matrix_linear_le_lem_1064 g r N (by norm_num))
      · rw [one_smul, matrix_linear_eq_of_matrix_lem_1034, matrix_linear_eq_of_matrix_lem_1034]; rfl
end OptimalSubvarieties.MatrixLinearNs74
