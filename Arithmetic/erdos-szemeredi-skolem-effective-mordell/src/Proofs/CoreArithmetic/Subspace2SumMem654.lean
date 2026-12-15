module

public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

namespace Arithmetic2.Roth.Subspace2
open NumberField

private lemma sum_mem_lem_654 {K : Type} [AddCommMonoid K] {r : ℕ} (I : Finset (Fin r))
    (j₀ : Fin r) (g : Fin r → K) :
    ∑ i, g ((I.erase j₀).equivFin.symm i) = ∑ j ∈ I.erase j₀, g j := by
  rw [Equiv.sum_comp (I.erase j₀).equivFin.symm (fun s => g s)]
  exact Finset.sum_coe_sort _ g

theorem card_eq_zero_lem_6 : IsWittSubspaceEqPred1006 := by
  intro h_step_hyp_29298 h_step_hyp_55440 K _ _ T r a I j₀ prop_fld_236
  classical
  by_cases ha : a j₀ = 0
  · refine Set.finite_empty.subset ?_
    rintro x ⟨-, -, -, artin_galois_exists_of_submodule_matrix_lem⟩
    exact artin_galois_exists_of_submodule_matrix_lem.2.1 j₀ prop_fld_236 (by simp [ha])
  let e : Fin (I.erase j₀).card ≃ {j // j ∈ I.erase j₀} := (I.erase j₀).equivFin.symm
  let a' : Fin (I.erase j₀).card → K := fun i => -a (e i) / a j₀
  obtain ⟨A, hA⟩ := h_step_hyp_29298 (I.erase j₀).card (Module.finrank ℚ K)
  let C : ℝ := A * (1 + formHeight a' + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T))
  let f : (Fin r → K) → (Fin (I.erase j₀).card → K) := fun x i => x (e i)
  have h_step_hyp_44910 : ∀ i, ((e i : {j // j ∈ I.erase j₀}) : Fin r) ∈ I :=
    fun i => Finset.mem_of_mem_erase (e i).2
  refine Set.Finite.of_finite_image (f := f) ((h_step_hyp_55440 K _ C).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx0, -, hxu, artin_galois_exists_of_submodule_matrix_lem⟩, rfl⟩
    have h_le_hyp_7034 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
      have h := artin_galois_exists_of_submodule_matrix_lem.2.2.1
      simp only at h
      rw [← Finset.add_sum_erase I _ prop_fld_236, hx0, mul_one] at h
      linear_combination h
    have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ J : Finset (Fin (I.erase j₀).card),
        ∑ i ∈ J, a' i * f x i = -(a j₀)⁻¹ * ∑ i ∈ J, a (e i) * x (e i) := by
      intro J
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a', f]
      ring
    refine hA K rfl T a' (f x) (fun i => hxu _ (h_step_hyp_44910 i)) ?_ ?_
    · rw [nat_deg_eq_of_mvpoly_poly_lem_12,
        sum_mem_lem_654 I j₀ (fun j => a j * x j), h_le_hyp_7034, neg_mul_neg, inv_mul_cancel₀ ha]
    · intro J matrix_eq_zero_lem_168 h
      let emb : Fin (I.erase j₀).card ↪ Fin r :=
        e.toEmbedding.trans (Function.Embedding.subtype _)
      have h_subset_hyp_4 : J.map emb ⊂ I := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨j₀, prop_fld_236, ?_⟩
        · intro j hj
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
          exact h_step_hyp_44910 i
        · intro hj
          obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hj
          exact Finset.ne_of_mem_erase (e i).2 hi
      have coeff_ne_zero_of_val_lem := artin_galois_exists_of_submodule_matrix_lem.2.2.2 _ h_subset_hyp_4 (matrix_eq_zero_lem_168.map)
      rw [Finset.sum_map] at coeff_ne_zero_of_val_lem
      rw [nat_deg_eq_of_mvpoly_poly_lem_12] at h
      exact coeff_ne_zero_of_val_lem ((mul_eq_zero.1 h).resolve_left (by simpa using ha))
  · rintro x ⟨hx0, hx1, -, -⟩ y ⟨hy0, hy1, -, -⟩ hxy
    funext j
    by_cases h_le_hyp_2860 : j ∈ I
    · by_cases hj : j = j₀
      · rw [hj, hx0, hy0]
      · have hm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨hj, h_le_hyp_2860⟩
        have := congrFun hxy (e.symm ⟨j, hm⟩)
        simpa [f] using this
    · rw [hx1 j h_le_hyp_2860, hy1 j h_le_hyp_2860]

end Arithmetic2.Roth.Subspace2
