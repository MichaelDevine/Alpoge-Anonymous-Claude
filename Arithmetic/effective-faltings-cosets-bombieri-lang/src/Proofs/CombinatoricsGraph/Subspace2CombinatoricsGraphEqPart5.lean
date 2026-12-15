module
public import Proofs.WittSubspace.Subspace2InfPlaceFin

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

theorem combinatorics_graph_eq_lem_5864 (I : Fin (n.choose s)) : StrictMono (matrixDef_912 n s I) := by
  unfold matrixDef_912
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem witt_subspace_eq_lem_142 (I : Fin (n.choose s)) :
    Set.range (matrixDef_912 n s I) = (((cardDef_70 n s).symm I).1 : Set (Fin n)) := by
  unfold matrixDef_912
  exact Finset.range_orderEmbOfFin _ _

theorem det_prod_eq_of_matrix_lem_6 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem det_eq_zero_of_matrix_inj_lem (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, coeff_ne_zero_of_val_lem⟩ := h
  exact det_zero_of_row_eq coeff_ne_zero_of_val_lem (by funext k; simp [hij])

theorem det_prod_eq_of_matrix_sum_lem_4 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
    (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem inj_eq_lem_398 :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => matrixDef_912 n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (matrixDef_912 n s I) = Set.range (matrixDef_912 n s J) := by
    rw [← σ.surjective.range_comp (matrixDef_912 n s I), ← τ.surjective.range_comp (matrixDef_912 n s J), h]
  have hIJ : I = J := by
    apply (cardDef_70 n s).symm.injective
    rw [witt_subspace_eq_lem_142, witt_subspace_eq_lem_142] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((combinatorics_graph_eq_lem_5864 I).injective hi)
  subst hst
  rfl

theorem combinatorics_graph_eq_of_inj_lem {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), matrixDef_912 n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (cardDef_70 n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, matrixDef_912 n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (matrixDef_912 n s I) := by
      rw [witt_subspace_eq_lem_142, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem det_prod_prop_of_matrix_lem_2 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (matrixDef_912 n s I)).det * (B.submatrix (matrixDef_912 n s I) id).det := by
  rw [det_prod_eq_of_matrix_lem_6]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (matrixDef_912 n s I)).det * (B.submatrix (matrixDef_912 n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((matrixDef_912 n s I ∘ σ) i)) * (B.submatrix (matrixDef_912 n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← det_prod_eq_of_matrix_sum_lem_4 A B (matrixDef_912 n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((matrixDef_912 n s p.1 ∘ p.2) i)) * (B.submatrix (matrixDef_912 n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ inj_eq_lem_398 _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := combinatorics_graph_eq_of_inj_lem hi
          exact absurd ⟨p, hp⟩ hr
        · rw [det_eq_zero_of_matrix_inj_lem B hi, mul_zero]

theorem combinatorics_graph_eq_of_matrix_lem_78 (M N : Matrix (Fin n) (Fin n) R) :
    matrixMatrixDef_300 s (M * N) = matrixMatrixDef_300 s M * matrixMatrixDef_300 s N := by
  ext I J
  simp only [matrixMatrixDef_300, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, det_prod_prop_of_matrix_lem_2]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem matrix_eq_lem_1100 : matrixMatrixDef_300 s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [matrixMatrixDef_300]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (matrixDef_912 n s I) (matrixDef_912 n s I) = 1 := by
      ext a b
      simp [one_apply, (combinatorics_graph_eq_lem_5864 I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (matrixDef_912 n s I) ⊆ Set.range (matrixDef_912 n s J) := by
      intro hs
      rw [witt_subspace_eq_lem_142, witt_subspace_eq_lem_142, Finset.coe_subset] at hs
      apply h
      apply (cardDef_70 n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((cardDef_70 n s).symm J).2.trans ((cardDef_70 n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem det_eq_of_matrix_lem_34 (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    finrankSubmoduleMatrixDef (fun b => M *ᵥ u b) = matrixMatrixDef_300 s M *ᵥ finrankSubmoduleMatrixDef u := by
  funext I
  have key : finrankSubmoduleMatrixDef (fun b => M *ᵥ u b) I =
      (M.submatrix (matrixDef_912 n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [finrankSubmoduleMatrixDef]
    congr 1
  rw [key, det_prod_prop_of_matrix_lem_2]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [matrixMatrixDef_300, finrankSubmoduleMatrixDef, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem combinatorics_graph_eq_lem_1382 : MatrixStruct120 := fun _ _ _ _ M N =>
  ⟨combinatorics_graph_eq_of_matrix_lem_78 M N, matrix_eq_lem_1100, fun u => det_eq_of_matrix_lem_34 M u⟩

end Arithmetic2.Roth.Subspace2
