import Proofs.MvPolynomial.MvpolyMatrixDetEq7

noncomputable section

open Matrix aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.MvpolyMatrixNs16

namespace aux_sym_5167.AuxNs5459.AuxNs376.MatrixDetNs60

private lemma submodule_lin_indep_eq_of_finrank_lem_2 {c P : ℕ} (W : Submodule ℂ (AuxStruct22 P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → AuxStruct22 P, LinearIndependent ℂ s ∧ (∀ i, s i ∈ W) ∧
      Submodule.span ℂ (Set.range s) = W := by
  let b := Module.finBasisOfFinrankEq ℂ W hW
  refine ⟨fun i => (b i : AuxStruct22 P), b.linearIndependent.map' W.subtype (Submodule.ker_subtype W),
    fun i => (b i).2, ?_⟩
  have h : Set.range (fun i => (b i : AuxStruct22 P)) = W.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  rw [h, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem submodule_complex_eq_of_finrank_lem {c P : ℕ} (W : Submodule ℂ (AuxStruct22 P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → AuxStruct22 P, Submodule.span ℂ (Set.range s) = W := by
  obtain ⟨s, -, -, hs⟩ := submodule_lin_indep_eq_of_finrank_lem_2 W hW
  exact ⟨s, hs⟩

theorem matrix_det_ne_zero_of_finrank_lem_2 {c R P : ℕ} (V : Fin R → AuxStruct22 P)
    (hV : Module.finrank ℂ (Submodule.span ℂ (Set.range V)) = c + 1) :
    ∃ p : (Fin (c + 1) → Fin R) × (Fin (c + 1) → Fin P), (Matrix.of fun a b => V (p.1 a) (p.2 b)).det ≠ 0 := by
  obtain ⟨s, hli, h_step_12165, -⟩ := submodule_lin_indep_eq_of_finrank_lem_2 _ hV
  choose lam aux_sym_6910 using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_step_12165 a)
  obtain ⟨β, hβ⟩ := aux_ne_zero_lem_465 s hli
  by_contra aux_sym_3246
  simp only [not_exists, not_not] at aux_sym_3246
  apply hβ
  have hM : (Matrix.of fun a b => s a (β b)) = Matrix.of lam * Matrix.of (fun i b => V i (β b)) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← aux_sym_6910 a]
    simp [Finset.sum_apply]
  rw [hM, ← Matrix.det_transpose, Matrix.transpose_mul, det_sum_eq_of_matrix_lem_28]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h : (Matrix.of fun a b => (Matrix.of (fun i b => V i (β b)))ᵀ a (p b)) =
      (Matrix.of fun a b => V (p a) (β b))ᵀ := by
    ext a b; simp
  rw [h, Matrix.det_transpose, show (Matrix.of fun a b => V (p a) (β b)).det = 0 from aux_sym_3246 (p, β), mul_zero]

theorem lin_indep_complex_eq_zero_of_finrank_lem {c P : ℕ} (W : Submodule ℂ (AuxStruct22 P)) (hW : Module.finrank ℂ W = c + 1)
    (a e : AuxStruct22 P) (he : e ∈ W) (hae : a ⬝ᵥ e = 1) :
    ∃ f : Fin c → AuxStruct22 P, LinearIndependent ℂ f ∧ ∀ j, f j ∈ W ∧ a ⬝ᵥ f j = 0 := by
  let φ : W →ₗ[ℂ] ℂ :=
    { toFun := fun w => a ⬝ᵥ (w : AuxStruct22 P)
      map_add' := fun x y => by simp [dotProduct_add]
      map_smul' := fun r x => by simp [dotProduct_smul] }
  have hrange : LinearMap.range φ = ⊤ := by
    refine eq_top_iff.2 fun t _ => ⟨t • ⟨e, he⟩, ?_⟩
    simp [φ, dotProduct_smul, hae]
  have hk : Module.finrank ℂ (LinearMap.ker φ) = c := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, hW] at h
    omega
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker φ) hk
  refine ⟨fun j => ((b j : W) : AuxStruct22 P), ?_, fun j => ⟨(b j : W).2, ?_⟩⟩
  · exact (b.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _)).map' W.subtype
      (Submodule.ker_subtype W)
  · have h := (b j).2
    rw [LinearMap.mem_ker] at h
    exact h

end aux_sym_5167.AuxNs5459.AuxNs376.MatrixDetNs60
