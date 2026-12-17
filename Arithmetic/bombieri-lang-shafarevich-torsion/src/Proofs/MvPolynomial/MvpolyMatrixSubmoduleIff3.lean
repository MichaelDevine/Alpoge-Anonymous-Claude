module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule

public section

noncomputable section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open Matrix

variable {R R' m n : Type*} [CommRing R] [CommRing R'] [Finite m] [Fintype n]

private theorem iff_of_matrix_ideal_lem (f : R →+* R') (M : Matrix m n R) (𝔞 : Ideal R)
    (h : ∀ v : m → R, (∃ u, M *ᵥ u = v) ↔ ∀ k, v k ∈ 𝔞) (v : m → R') :
    (∃ u, M.map f *ᵥ u = v) ↔ ∀ k, v k ∈ 𝔞.map f := by
  classical
  have := Fintype.ofFinite m
  constructor
  · rintro ⟨u, rfl⟩ k
    have hcol : ∀ l, M k l ∈ 𝔞 := fun l => (h (M.col l)).1 ⟨_, mulVec_single_one M l⟩ k
    simp only [mulVec, dotProduct, map_apply]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (hcol l))
  · intro aux_sym_6589
    let P := LinearMap.range (M.map f).mulVecLin
    have h_step_13455 (k : m) : 𝔞.map f ≤ P.comap (LinearMap.single R' (fun _ : m => R') k) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      obtain ⟨u, hu⟩ := (h (Pi.single k a)).2 fun k' => by
        rcases eq_or_ne k' k with rfl | hk
        · simpa using ha
        · simp [hk, 𝔞.zero_mem]
      refine ⟨f ∘ u, funext fun i => ?_⟩
      rw [mulVecLin_apply, ← RingHom.map_mulVec, hu]
      rcases eq_or_ne i k with rfl | hi
      · simp
      · simp [hi]
    obtain ⟨u, hu⟩ : v ∈ P := by
      rw [← Finset.univ_sum_single v]
      exact Submodule.sum_mem _ fun k _ => h_step_13455 k (aux_sym_6589 k)
    exact ⟨u, hu⟩

theorem aux_lem_26065 : mvpolyMatrixIdealDef_12.{u} :=
  fun _ _ _ _ _ φ C 𝔞 h => iff_of_matrix_ideal_lem (MvPolynomial.map φ) (C.diff 0) 𝔞 h

end aux_sym_5167.aux_sym_6953.AuxNs41
