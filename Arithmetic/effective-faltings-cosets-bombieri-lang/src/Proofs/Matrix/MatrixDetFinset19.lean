module
public import Proofs.Galois.GaloisNumberFieldPlace

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

theorem aux_lem_30741 (I : Fin (n.choose s)) : StrictMono (aux_decl_1017 n s I) := by
  unfold aux_decl_1017
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem aux_eq_lem_867 (I : Fin (n.choose s)) :
    Set.range (aux_decl_1017 n s I) = (((auxDef_9226 n s).symm I).1 : Set (Fin n)) := by
  unfold aux_decl_1017
  exact Finset.range_orderEmbOfFin _ _

theorem det_sum_eq_of_matrix_lem_10 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem det_eq_zero_of_matrix_lem_3 (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, aux_sym_8036⟩ := h
  exact det_zero_of_row_eq aux_sym_8036 (by funext k; simp [hij])

theorem det_sum_of_matrix_lem_5 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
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

theorem aux_injective_lem_297 :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => aux_decl_1017 n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (aux_decl_1017 n s I) = Set.range (aux_decl_1017 n s J) := by
    rw [← σ.surjective.range_comp (aux_decl_1017 n s I), ← τ.surjective.range_comp (aux_decl_1017 n s J), h]
  have hIJ : I = J := by
    apply (auxDef_9226 n s).symm.injective
    rw [aux_eq_lem_867, aux_eq_lem_867] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((aux_lem_30741 I).injective hi)
  subst hst
  rfl

theorem aux_eq_lem_354 {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), aux_decl_1017 n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (auxDef_9226 n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, aux_decl_1017 n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (aux_decl_1017 n s I) := by
      rw [aux_eq_lem_867, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem det_sum_eq_of_matrix_lem_3 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (aux_decl_1017 n s I)).det * (B.submatrix (aux_decl_1017 n s I) id).det := by
  rw [det_sum_eq_of_matrix_lem_10]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (aux_decl_1017 n s I)).det * (B.submatrix (aux_decl_1017 n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((aux_decl_1017 n s I ∘ σ) i)) * (B.submatrix (aux_decl_1017 n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← det_sum_of_matrix_lem_5 A B (aux_decl_1017 n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((aux_decl_1017 n s p.1 ∘ p.2) i)) * (B.submatrix (aux_decl_1017 n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ aux_injective_lem_297 _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := aux_eq_lem_354 hi
          exact absurd ⟨p, hp⟩ hr
        · rw [det_eq_zero_of_matrix_lem_3 B hi, mul_zero]

theorem eq_of_matrix_lem_521 (M N : Matrix (Fin n) (Fin n) R) :
    matrixDetDef_40 s (M * N) = matrixDetDef_40 s M * matrixDetDef_40 s N := by
  ext I J
  simp only [matrixDetDef_40, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, det_sum_eq_of_matrix_lem_3]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem matrix_eq_lem_126 : matrixDetDef_40 s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [matrixDetDef_40]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (aux_decl_1017 n s I) (aux_decl_1017 n s I) = 1 := by
      ext a b
      simp [one_apply, (aux_lem_30741 I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (aux_decl_1017 n s I) ⊆ Set.range (aux_decl_1017 n s J) := by
      intro hs
      rw [aux_eq_lem_867, aux_eq_lem_867, Finset.coe_subset] at hs
      apply h
      apply (auxDef_9226 n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((auxDef_9226 n s).symm J).2.trans ((auxDef_9226 n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem eq_of_matrix_lem_189 (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    aux_sym_245 (fun b => M *ᵥ u b) = matrixDetDef_40 s M *ᵥ aux_sym_245 u := by
  funext I
  have key : aux_sym_245 (fun b => M *ᵥ u b) I =
      (M.submatrix (aux_decl_1017 n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [aux_sym_245]
    congr 1
  rw [key, det_sum_eq_of_matrix_lem_3]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [matrixDetDef_40, aux_sym_245, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem aux_lem_7943 : matrixDef_335 := fun _ _ _ _ M N =>
  ⟨eq_of_matrix_lem_521 M N, matrix_eq_lem_126, fun u => eq_of_matrix_lem_189 M u⟩

end aux_sym_5167.AuxNs191.AuxNs380
