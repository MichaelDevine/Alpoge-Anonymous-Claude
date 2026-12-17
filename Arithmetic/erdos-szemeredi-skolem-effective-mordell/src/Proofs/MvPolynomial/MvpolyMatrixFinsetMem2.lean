module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

variable {K : Type} [Field K] {N k : ℕ}

private lemma sum_mem_of_finset_lem_67 (h : auxDef_11334) {ι : Type} (s : Finset ι)
    (f : ι → (Fin k → ℤ) → K) (hf : ∀ t ∈ s, auxDef_8814 (f t)) :
    auxDef_8814 fun n => ∑ t ∈ s, f t n := by
  have hs := Finset.sum_induction f (fun g => auxDef_8814 g)
    (fun a b ha hb => (h K k).2.2.1 a b ha hb) ((h K k).1 0) hf
  convert hs using 1
  funext n
  simp [Finset.sum_apply]

private lemma of_matrix_lem_64 (h : auxDef_11334)
    {M M' : (Fin k → ℤ) → Matrix (Fin N) (Fin N) K}
    (hM : ∀ a b, auxDef_8814 fun n => M n a b)
    (hM' : ∀ a b, auxDef_8814 fun n => M' n a b) (a b : Fin N) :
    auxDef_8814 fun n => (M n * M' n) a b := by
  simp only [Matrix.mul_apply]
  exact sum_mem_of_finset_lem_67 h _ (fun t n => M n a t * M' n t b)
    fun t _ => (h K k).2.2.2 _ _ (hM a t) (hM' t b)

private lemma matrix_lem_82 (h : auxDef_11334)
    (A : (Matrix (Fin N) (Fin N) K)ˣ) (hA : matrixDef_80 (A : Matrix (Fin N) (Fin N) K))
    (i : Fin k) (a b : Fin N) :
    auxDef_8814 fun n : Fin k → ℤ =>
      ((A ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) a b := by
  obtain ⟨P, μ, h_step_28649⟩ := hA
  have hμ : ∀ t, μ t ≠ 0 := by
    intro t ht
    have aux_sym_6395 := Matrix.isUnits_det_units A
    rw [h_step_28649, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ t) ht] at aux_sym_6395
    simp at aux_sym_6395
  obtain ⟨u, hu⟩ : ∃ u : Fin N → Kˣ, ∀ t, (u t : K) = μ t :=
    ⟨fun t => Units.mk0 _ (hμ t), fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin N → Kˣ) →* (Matrix (Fin N) (Fin N) K)ˣ,
      ∀ v, (φ v : Matrix (Fin N) (Fin N) K) = Matrix.diagonal fun t => (v t : K) :=
    ⟨(Units.map (Matrix.diagonalRingHom (Fin N) K : (Fin N → K) →* Matrix (Fin N) (Fin N) K)).comp
      MulEquiv.piUnits.symm.toMonoidHom, fun _ => rfl⟩
  have hA' : A = P * φ u * P⁻¹ := by
    ext : 1
    rw [Units.val_mul, Units.val_mul, hφ, h_step_28649]
    congr 2
    exact Matrix.diagonal_eq_diagonal_iff.mpr fun t => (hu t).symm
  have key : ∀ n : Fin k → ℤ, ((A ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)
      = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal (fun t => ((u t ^ n i : Kˣ) : K)) *
        ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) := by
    intro n
    rw [hA', conj_zpow, ← map_zpow, Units.val_mul, Units.val_mul, hφ]
    rfl
  simp only [key]
  have hdiag : ∀ a b, auxDef_8814 fun n : Fin k → ℤ =>
      (Matrix.diagonal (fun t => ((u t ^ n i : Kˣ) : K))) a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      exact (h K k).2.1 i (u a)
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact (h K k).1 0
  exact of_matrix_lem_64 h
    (M := fun _ => (P : Matrix (Fin N) (Fin N) K) * _)
    (M' := fun _ => ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K))
    (of_matrix_lem_64 h (M := fun _ => (P : Matrix (Fin N) (Fin N) K))
      (fun a b => (h K k).1 _) hdiag) (fun a b => (h K k).1 _) a b

private lemma matrix_list_lem (h : auxDef_11334) :
    ∀ (j : ℕ) (F : Fin j → (Fin k → ℤ) → Matrix (Fin N) (Fin N) K),
      (∀ l a b, auxDef_8814 fun n => F l n a b) →
        ∀ a b, auxDef_8814 fun n => (List.ofFn fun l => F l n).prod a b
  | 0, F, _, a, b => by
    simpa using (h K k).1 ((1 : Matrix (Fin N) (Fin N) K) a b)
  | j + 1, F, hF, a, b => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact of_matrix_lem_64 h (hF 0)
      (matrix_list_lem h j _ fun l => hF l.succ) a b

theorem aux_lem_16857 : auxDef_4059 := by
  unfold auxDef_4059 mvpolyMatrixEvalDef_2
  intro h K _ N k B A hA G
  have hW : ∀ a b, auxDef_8814 fun n => matrixListProdDef B A n a b := by
    intro a b
    unfold matrixListProdDef
    exact of_matrix_lem_64 h (fun a b => (h K k).1 (B 0 a b))
      (matrix_list_lem h k
        (fun l n => ((A l ^ n l : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) *
          B l.succ)
        fun l => of_matrix_lem_64 h (matrix_lem_82 h (A l) (hA l) l)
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

end aux_sym_5167.AuxNs191.AuxNs380
