import Proofs.MatrixLinear.MatrixLinearNs1116MatrixLinearEq

noncomputable section

open Matrix Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.MatrixLinearNs1116

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs2908

private lemma lin_indep_submodule_mem_of_finrank_lem {c P : ℕ} (W : Submodule ℂ (Space2 P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → Space2 P, LinearIndependent ℂ s ∧ (∀ i, s i ∈ W) ∧
      Submodule.span ℂ (Set.range s) = W := by
  let b := Module.finBasisOfFinrankEq ℂ W hW
  refine ⟨fun i => (b i : Space2 P), b.linearIndependent.map' W.subtype (Submodule.ker_subtype W),
    fun i => (b i).2, ?_⟩
  have h : Set.range (fun i => (b i : Space2 P)) = W.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  rw [h, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem submodule_eq_of_finrank_lem {c P : ℕ} (W : Submodule ℂ (Space2 P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → Space2 P, Submodule.span ℂ (Set.range s) = W := by
  obtain ⟨s, -, -, hs⟩ := lin_indep_submodule_mem_of_finrank_lem W hW
  exact ⟨s, hs⟩

theorem matrix_det_ne_zero_of_finrank_submodule_lem {c R P : ℕ} (V : Fin R → Space2 P)
    (hV : Module.finrank ℂ (Submodule.span ℂ (Set.range V)) = c + 1) :
    ∃ p : (Fin (c + 1) → Fin R) × (Fin (c + 1) → Fin P), (Matrix.of fun a b => V (p.1 a) (p.2 b)).det ≠ 0 := by
  obtain ⟨s, hli, h_step_hyp_13802, -⟩ := lin_indep_submodule_mem_of_finrank_lem _ hV
  choose lam val_fld_4140 using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_step_hyp_13802 a)
  obtain ⟨β, hβ⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 s hli
  by_contra core_arithmetic_eq_lem_7230
  simp only [not_exists, not_not] at core_arithmetic_eq_lem_7230
  apply hβ
  have hM : (Matrix.of fun a b => s a (β b)) = Matrix.of lam * Matrix.of (fun i b => V i (β b)) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← val_fld_4140 a]
    simp [Finset.sum_apply]
  rw [hM, ← Matrix.det_transpose, Matrix.transpose_mul, matrix_det_prod_eq_lem_72]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h : (Matrix.of fun a b => (Matrix.of (fun i b => V i (β b)))ᵀ a (p b)) =
      (Matrix.of fun a b => V (p a) (β b))ᵀ := by
    ext a b; simp
  rw [h, Matrix.det_transpose, show (Matrix.of fun a b => V (p a) (β b)).det = 0 from core_arithmetic_eq_lem_7230 (p, β), mul_zero]

theorem lin_indep_eq_zero_of_finrank_submodule_lem {c P : ℕ} (W : Submodule ℂ (Space2 P)) (hW : Module.finrank ℂ W = c + 1)
    (a e : Space2 P) (he : e ∈ W) (hae : a ⬝ᵥ e = 1) :
    ∃ f : Fin c → Space2 P, LinearIndependent ℂ f ∧ ∀ j, f j ∈ W ∧ a ⬝ᵥ f j = 0 := by
  let φ : W →ₗ[ℂ] ℂ :=
    { toFun := fun w => a ⬝ᵥ (w : Space2 P)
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
  refine ⟨fun j => ((b j : W) : Space2 P), ?_, fun j => ⟨(b j : W).2, ?_⟩⟩
  · exact (b.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _)).map' W.subtype
      (Submodule.ker_subtype W)
  · have h := (b j).2
    rw [LinearMap.mem_ker] at h
    exact h

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs2908
