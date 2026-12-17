import Proofs.NumberField.NumberFieldMatrixFinrank17

open scoped Kronecker
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs2956
open aux_sym_4249 Matrix

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def matrixDef_116 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def AuxNs99 (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem le_of_matrix_lem {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_4112]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem aux_le_lem_6595 {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_12521]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem aux_lem_1283 [DecidableEq n] (X : M.Sub (ι × n)) : AuxNs99 X 1 := by
  rw [AuxNs99, one_kronecker_one, AuxStruct26.Sub.aux_lem_78]

theorem AuxNs99.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : AuxNs99 X T) (h' : AuxNs99 X T') :
    AuxNs99 X (T + T') := by
  rw [AuxNs99, kronecker_add]
  exact (le_of_matrix_lem _ _ X).trans (sup_le h h')

theorem AuxNs99.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : AuxNs99 X T) (s : K) : AuxNs99 X (s • T) := by
  rw [AuxNs99, kronecker_smul]
  exact (aux_le_lem_6595 s _ X).trans h

theorem matrix_eq_lem_200 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem AuxNs99.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : AuxNs99 X T) (h' : AuxNs99 X T') :
    AuxNs99 X (T * T') := by
  rw [AuxNs99, matrix_eq_lem_200, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact (AuxStruct26.Sub.aux_lem_91 _ h').trans h

section finrankSubmoduleLinIndepDef_2
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem matrix_lem_69 [DecidableEq n] : V * (1 : Matrix n n K) = diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem eq_of_matrix_lem_928 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem eq_of_matrix_lem_691 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem eq_of_matrix_lem_938 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end finrankSubmoduleLinIndepDef_2

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem aux_lem_31664 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, AuxNs99 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, AuxNs99 X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k => (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, AuxNs99 X D ∧ V * D = diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, aux_lem_1283 X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, h_step_23407⟩ := ih
      have h1 := eq_of_matrix_lem_691 V (hχ (c i j)) (eq_of_matrix_lem_938 V (-χ j (c i j)) (matrix_lem_69 V))
      have h2 := eq_of_matrix_lem_928 V (eq_of_matrix_lem_938 V (χ i (c i j) - χ j (c i j))⁻¹ h1) h_step_23407
      refine ⟨_, (((hX _).add ((aux_lem_1283 X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, h_step_23407⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, h_step_23407.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have aux_sym_8036 := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ aux_sym_8036
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem matrix_eq_lem_80 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    aux_sym_47 M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = aux_sym_47 M.W (matrixDef_116 ι (V i)) x k := by
  simp only [aux_sym_9294, kroneckerMap_apply, matrixDef_116, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem aux_eq_lem_10594 (s : K) (v : n → K) : matrixDef_116 ι (fun l => s * v l) = s • matrixDef_116 ι v := by
  ext k p
  simp only [matrixDef_116, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem matrix_eq_lem_131 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, AuxNs99 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = AuxStruct26.Sub.aux_decl_151 fun i => X.map (matrixDef_116 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine AuxStruct26.Sub.aux_sym_46.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (matrix_eq_lem_80 V x k i).symm
  · intro z hz
    have hz' := fun i => AuxStruct26.Sub.aux_sym_46.1 hz i
    choose y hy hyz using hz'
    choose D hD h_step_23407 using aux_lem_31664 ρ V χ c X hX hχ hc
    refine ⟨∑ i, aux_sym_47 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, aux_sym_47 M.W ((1 : Matrix ι ι K) ⊗ₖ V) (aux_sym_47 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i)) (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • aux_sym_47 M.W (matrixDef_116 ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l => (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← aux_sym_10662, ← matrix_eq_lem_200, h_step_23407 i, matrix_eq_lem_80, row, aux_eq_lem_10594, aux_eq_lem_12521, Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem matrix_sum_eq_lem_8 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, AuxNs99 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, aux_sym_3844.aux_sym_6360 (X.map (matrixDef_116 ι (V i))) := by
  rw [matrix_eq_lem_131 ρ V χ c X hX hχ hc, aux_sym_3844.sum_eq_lem_443]

theorem matrix_le_lem_30 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0) (h_step_34477 : AuxNs99 X A) :
    aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤ aux_sym_3844.aux_sym_6360 X := by
  have h := aux_sym_3844.eq_of_matrix_lem_354 ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ AuxStruct26.Sub.aux_sym_254 ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf h_step_34477 (AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_)
    rw [AuxStruct26.Sub.aux_eq_lem_195, ← matrix_eq_lem_200, hA, kronecker_zero, AuxStruct26.Sub.matrix_eq_lem_244]
  linarith [aux_sym_3844.aux_sym_4351.monotone hle]

theorem matrix_le_lem_9 {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K} (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, matrix_eq_lem_200, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact aux_sym_3844.le_of_matrix_lem_64 _ _

end aux_sym_5167.aux_sym_10058.AuxNs2956
