module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

variable {K : Type} [Field K] {N k : ℕ}

private lemma sum_mem_lem_1910 (h : WittSubspaceStruct274) {ι : Type} (s : Finset ι)
    (f : ι → (Fin k → ℤ) → K) (hf : ∀ t ∈ s, IsCoreArithmeticExistsPred326 (f t)) :
    IsCoreArithmeticExistsPred326 fun n => ∑ t ∈ s, f t n := by
  have hs := Finset.sum_induction f (fun g => IsCoreArithmeticExistsPred326 g)
    (fun a b ha hb => (h K k).2.2.1 a b ha hb) ((h K k).1 0) hf
  convert hs using 1
  funext n
  simp [Finset.sum_apply]

private lemma matrix_linear_eq_of_matrix_lem_268 (h : WittSubspaceStruct274)
    {M M' : (Fin k → ℤ) → Matrix (Fin N) (Fin N) K}
    (hM : ∀ a b, IsCoreArithmeticExistsPred326 fun n => M n a b)
    (hM' : ∀ a b, IsCoreArithmeticExistsPred326 fun n => M' n a b) (a b : Fin N) :
    IsCoreArithmeticExistsPred326 fun n => (M n * M' n) a b := by
  simp only [Matrix.mul_apply]
  exact sum_mem_lem_1910 h _ (fun t n => M n a t * M' n t b)
    fun t _ => (h K k).2.2.2 _ _ (hM a t) (hM' t b)

private lemma matrix_eq_lem_1732 (h : WittSubspaceStruct274)
    (A : (Matrix (Fin N) (Fin N) K)ˣ) (hA : IsMatrixMatrixExistsPred2 (A : Matrix (Fin N) (Fin N) K))
    (i : Fin k) (a b : Fin N) :
    IsCoreArithmeticExistsPred326 fun n : Fin k → ℤ =>
      ((A ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) a b := by
  obtain ⟨P, μ, h_step_hyp_32498⟩ := hA
  have hμ : ∀ t, μ t ≠ 0 := by
    intro t ht
    have diff_det_eq_of_matrix_lem_6 := Matrix.isUnits_det_units A
    rw [h_step_hyp_32498, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ t) ht] at diff_det_eq_of_matrix_lem_6
    simp at diff_det_eq_of_matrix_lem_6
  obtain ⟨u, hu⟩ : ∃ u : Fin N → Kˣ, ∀ t, (u t : K) = μ t :=
    ⟨fun t => Units.mk0 _ (hμ t), fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin N → Kˣ) →* (Matrix (Fin N) (Fin N) K)ˣ,
      ∀ v, (φ v : Matrix (Fin N) (Fin N) K) = Matrix.diagonal fun t => (v t : K) :=
    ⟨(Units.map (Matrix.diagonalRingHom (Fin N) K : (Fin N → K) →* Matrix (Fin N) (Fin N) K)).comp
      MulEquiv.piUnits.symm.toMonoidHom, fun _ => rfl⟩
  have hA' : A = P * φ u * P⁻¹ := by
    ext : 1
    rw [Units.val_mul, Units.val_mul, hφ, h_step_hyp_32498]
    congr 2
    exact Matrix.diagonal_eq_diagonal_iff.mpr fun t => (hu t).symm
  have key : ∀ n : Fin k → ℤ, ((A ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)
      = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal (fun t => ((u t ^ n i : Kˣ) : K)) *
        ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) := by
    intro n
    rw [hA', conj_zpow, ← map_zpow, Units.val_mul, Units.val_mul, hφ]
    rfl
  simp only [key]
  have hdiag : ∀ a b, IsCoreArithmeticExistsPred326 fun n : Fin k → ℤ =>
      (Matrix.diagonal (fun t => ((u t ^ n i : Kˣ) : K))) a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      exact (h K k).2.1 i (u a)
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact (h K k).1 0
  exact matrix_linear_eq_of_matrix_lem_268 h
    (M := fun _ => (P : Matrix (Fin N) (Fin N) K) * _)
    (M' := fun _ => ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K))
    (matrix_linear_eq_of_matrix_lem_268 h (M := fun _ => (P : Matrix (Fin N) (Fin N) K))
      (fun a b => (h K k).1 _) hdiag) (fun a b => (h K k).1 _) a b

private lemma matrix_abs_eq_lem_52 (h : WittSubspaceStruct274) :
    ∀ (j : ℕ) (F : Fin j → (Fin k → ℤ) → Matrix (Fin N) (Fin N) K),
      (∀ l a b, IsCoreArithmeticExistsPred326 fun n => F l n a b) →
        ∀ a b, IsCoreArithmeticExistsPred326 fun n => (List.ofFn fun l => F l n).prod a b
  | 0, F, _, a, b => by
    simpa using (h K k).1 ((1 : Matrix (Fin N) (Fin N) K) a b)
  | j + 1, F, hF, a, b => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact matrix_linear_eq_of_matrix_lem_268 h (hF 0)
      (matrix_abs_eq_lem_52 h j _ fun l => hF l.succ) a b

theorem matrix_linear_eq_lem_7180 : IsWittSubspaceEqPred470 := by
  unfold IsWittSubspaceEqPred470 MvpolyPolyMatrixStruct56
  intro h K _ N k B A hA G
  have hW : ∀ a b, IsCoreArithmeticExistsPred326 fun n => matrixMatrixDef_36 B A n a b := by
    intro a b
    unfold matrixMatrixDef_36
    exact matrix_linear_eq_of_matrix_lem_268 h (fun a b => (h K k).1 (B 0 a b))
      (matrix_abs_eq_lem_52 h k
        (fun l n => ((A l ^ n l : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) *
          B l.succ)
        fun l => matrix_linear_eq_of_matrix_lem_268 h (matrix_eq_lem_1732 h (A l) (hA l) l)
          fun a b => (h K k).1 (B l.succ a b)) a b
  induction G using MvPolynomial.induction_on with
  | C c => simpa using (h K k).1 c
  | add p q hp hq =>
    convert (h K k).2.2.1 _ _ hp hq using 1
    funext n
    simp
  | mul_X p x hp =>
    convert (h K k).2.2.2 _ _ hp (hW x.1 x.2) using 1
    funext n
    simp

end Arithmetic2.Roth.Subspace2
