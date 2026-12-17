module

public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

private lemma sum_eq_of_finset_lem_50 {K : Type} [AddCommMonoid K] {r : ℕ} (I : Finset (Fin r))
    (j₀ : Fin r) (g : Fin r → K) :
    ∑ i, g ((I.erase j₀).equivFin.symm i) = ∑ j ∈ I.erase j₀, g j := by
  rw [Equiv.sum_comp (I.erase j₀).equivFin.symm (fun s => g s)]
  exact Finset.sum_coe_sort _ g

theorem aux_lem_6095 : auxDef_8895 := by
  intro h_step_25877 h_step_49087 K _ _ T r a I j₀ aux_sym_1391
  classical
  by_cases ha : a j₀ = 0
  · refine Set.finite_empty.subset ?_
    rintro x ⟨-, -, -, aux_sym_2099⟩
    exact aux_sym_2099.2.1 j₀ aux_sym_1391 (by simp [ha])
  let e : Fin (I.erase j₀).card ≃ {j // j ∈ I.erase j₀} := (I.erase j₀).equivFin.symm
  let a' : Fin (I.erase j₀).card → K := fun i => -a (e i) / a j₀
  obtain ⟨A, hA⟩ := h_step_25877 (I.erase j₀).card (Module.finrank ℚ K)
  let C : ℝ := A * (1 + aux_sym_9179 a' + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T))
  let f : (Fin r → K) → (Fin (I.erase j₀).card → K) := fun x i => x (e i)
  have h_step_39648 : ∀ i, ((e i : {j // j ∈ I.erase j₀}) : Fin r) ∈ I :=
    fun i => Finset.mem_of_mem_erase (e i).2
  refine Set.Finite.of_finite_image (f := f) ((h_step_49087 K _ C).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx0, -, hxu, aux_sym_2099⟩, rfl⟩
    have h_step_25190 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
      have h := aux_sym_2099.2.2.1
      simp only at h
      rw [← Finset.add_sum_erase I _ aux_sym_1391, hx0, mul_one] at h
      linear_combination h
    have aux_sym_3318 : ∀ J : Finset (Fin (I.erase j₀).card),
        ∑ i ∈ J, a' i * f x i = -(a j₀)⁻¹ * ∑ i ∈ J, a (e i) * x (e i) := by
      intro J
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a', f]
      ring
    refine hA K rfl T a' (f x) (fun i => hxu _ (h_step_39648 i)) ?_ ?_
    · rw [aux_sym_3318,
        sum_eq_of_finset_lem_50 I j₀ (fun j => a j * x j), h_step_25190, neg_mul_neg, inv_mul_cancel₀ ha]
    · intro J aux_sym_5952 h
      let emb : Fin (I.erase j₀).card ↪ Fin r :=
        e.toEmbedding.trans (Function.Embedding.subtype _)
      have h_step_1327 : J.map emb ⊂ I := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨j₀, aux_sym_1391, ?_⟩
        · intro j hj
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
          exact h_step_39648 i
        · intro hj
          obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hj
          exact Finset.ne_of_mem_erase (e i).2 hi
      have aux_sym_8036 := aux_sym_2099.2.2.2 _ h_step_1327 (aux_sym_5952.map)
      rw [Finset.sum_map] at aux_sym_8036
      rw [aux_sym_3318] at h
      exact aux_sym_8036 ((mul_eq_zero.1 h).resolve_left (by simpa using ha))
  · rintro x ⟨hx0, hx1, -, -⟩ y ⟨hy0, hy1, -, -⟩ hxy
    funext j
    by_cases h_step_10507 : j ∈ I
    · by_cases hj : j = j₀
      · rw [hj, hx0, hy0]
      · have hm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨hj, h_step_10507⟩
        have := congrFun hxy (e.symm ⟨j, hm⟩)
        simpa [f] using this
    · rw [hx1 j h_step_10507, hy1 j h_step_10507]

end aux_sym_5167.AuxNs191.AuxNs380
