module
public import Proofs.NumberField.NumberFieldMvpolyPoly53
public import Proofs.Matrix.MatrixDetFinrankEq11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157

section AuxNs1834

variable {F : Type} [Field F] [NumberField F]

private def auxDef_11059 (n : ℕ) : ℝ := Real.log n.factorial + n.factorial * n

private theorem aux_le_lem_3982 (n : ℕ) : 0 ≤ auxDef_11059 n :=
  add_nonneg (Real.log_nonneg (by exact_mod_cast n.factorial_pos)) (by positivity)

private theorem det_le_of_matrix_lem_22 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n F) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, ht (M i j) ≤ B) : ht M.det ≤ auxDef_11059 (Fintype.card n) * (B + 1) := by
  have h_step_12338 : ∀ σ : Equiv.Perm n, ht (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ Fintype.card n * B := by
    intro σ
    have hp : ht (∏ i, M (σ i) i) ≤ Fintype.card n * B :=
      (sum_prod_le_of_finset_lem_9 _ _).trans (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hp
  rw [Matrix.det_apply]
  refine (sum_le_of_finset_lem_83 _ _).trans ?_
  have hs := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h_step_12338 σ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at hs
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card n).factorial by exact_mod_cast Nat.factorial_pos _)
  rw [Finset.card_univ, Fintype.card_perm]
  unfold auxDef_11059
  nlinarith [mul_nonneg hl hB,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card n).factorial) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]

private theorem card_le_of_matrix_lin_indep_lem {r m : Type*} [Fintype r] [Finite m] (A : Matrix m r F) (b : m → F)
    (c : r → F) {B : ℝ} (hB : 0 ≤ B) (hA : LinearIndependent F A.col) (hAB : ∀ i j, ht (A i j) ≤ B)
    (hb : ∀ i, ht (b i) ≤ B) (h : A.mulVec c = b) (j : r) :
    ht (c j) ≤ 2 * auxDef_11059 (Fintype.card r) * (B + 1) := by
  classical
  obtain ⟨I, hI⟩ := det_ne_zero_lem_39 A hA
  set M := A.submatrix I id
  have h_step_22929 : M.mulVec c = fun i => b (I i) := by
    ext i; rw [← h]; rfl
  have hc : M.det • c = M.cramer (fun i => b (I i)) := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← h_step_22929, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcj : c j = (M.updateCol j fun i => b (I i)).det / M.det := by
    rw [← Matrix.cramer_apply, ← hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h1 := det_le_of_matrix_lem_22 M hB fun i k => hAB (I i) k
  have h2 := det_le_of_matrix_lem_22 (M.updateCol j fun i => b (I i)) hB fun i k => by
    rw [Matrix.updateCol_apply]; split_ifs
    exacts [hb _, hAB _ _]
  rw [hcj]
  linarith [aux_le_lem_9477 (M.updateCol j fun i => b (I i)).det M.det]

end AuxNs1834

theorem number_field_matrix_le_lem_10 (r : Type*) [Fintype r] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (m : Type) [Finite m] (A : Matrix m r F) (b : m → F) (c : r → F) (B : ℝ),
      0 ≤ B → LinearIndependent F A.col → (∀ i j, ht (A i j) ≤ B) → (∀ i, ht (b i) ≤ B) → A.mulVec c = b →
      ∀ j, ht (c j) ≤ C * (B + 1) :=
  ⟨2 * auxDef_11059 (Fintype.card r), by linarith [aux_le_lem_3982 (Fintype.card r)],
    fun _ _ _ _ _ A b c _ hB hA hAB hb h j => card_le_of_matrix_lin_indep_lem A b c hB hA hAB hb h j⟩

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem AuxNs2579.mem_of_matrix_lin_indep_lem {m r : Type*} [Finite m] [Fintype r] (A : Matrix m r (AuxNs2579 F H))
    (b : m → AuxNs2579 F H) (c : r → ∀ o, F o)
    (h : ∀ o, (∀ j, c j o = 0) ∨ (LinearIndependent (F o) (A.map (AuxNs2579.aux_sym_42 o)).col ∧
      (A.map (AuxNs2579.aux_sym_42 o)).mulVec (fun j => c j o) = fun i => (b i).1 o)) (j : r) :
    c j ∈ AuxNs2579 F H := by
  obtain ⟨K, hK, hx⟩ := AuxNs2579.aux_sym_385 (Sum.elim (fun p : m × r => A p.1 p.2) b)
  set C := 2 * auxDef_11059 (Fintype.card r)
  have hC : 0 ≤ C := by linarith [aux_le_lem_3982 (Fintype.card r)]
  refine AuxNs2579.aux_iff_lem_47.2 ⟨C * (K + 1), fun o => ?_⟩
  have hM : 1 ≤ max 1 (H o) := le_max_left _ _
  rcases h o with h0 | ⟨hA, h_step_30459⟩
  · rw [h0 j, aux_sym_2091]; positivity
  · have := card_le_of_matrix_lin_indep_lem _ _ _ (by positivity) hA (fun i k => hx (Sum.inl (i, k)) o)
      (fun i => hx (Sum.inr i) o) h_step_30459 j
    refine this.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hM hC]

end aux_sym_5167.aux_sym_3096
