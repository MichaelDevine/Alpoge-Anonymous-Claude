module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5895
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aeval_eq_of_mvpoly_ring_hom_lem_9 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (w : σ → A)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem of_ring_hom_lem_156 {τ A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Function.Injective φ) {y : τ → A} {x : A} {g : ℕ} (h : aux_sym_9536 g (fun t => φ (y t)) (φ x)) :
    aux_sym_9536 g y x := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨H, h_step_8519, h_step_53716, hφ ?_⟩
  rw [map_zero, ← aeval_eq_of_mvpoly_ring_hom_lem_9, ← hH]
  refine congrArg (fun v => aeval v H) (funext fun o => ?_)
  cases o <;> rfl

theorem aux_lem_22119 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {x : A} {g : ℕ}
    (h : aux_sym_6190 g fun _ : Unit => x) (y : τ → B) : aux_sym_9536 g y (φ x) := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨rename (fun _ => none) H, fun h0 => h_step_8519 (rename_injective _ (fun _ _ _ => rfl)
    (h0.trans (map_zero _).symm)), h_step_53716.rename _, ?_⟩
  rw [aeval_rename]
  have h1 := aeval_eq_of_mvpoly_ring_hom_lem_9 φ (fun _ : Unit => x) H
  rw [hH, map_zero] at h1
  exact h1

theorem aux_lem_13324 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : aux_sym_9536 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, (mvpoly_lem_226 _).aux_sym_60 (mvpoly_lem_226 _), by simp⟩
  have h1 := congrArg (MvPolynomial.eval fun o : Option τ => if o = none then (1 : ℤ) else 0) h
  simp at h1

theorem aux_lem_15362 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : aux_sym_9536 g y a) : aux_sym_9536 g (y ∘ e) a := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_step_8519 ?_, h_step_53716.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem aux_eq_lem_1443 {F L E ι : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (v : L →ₐ[F] E) (x : ι → L) (h : ∀ y, v y ∈ IntermediateField.adjoin F (Set.range fun i => v (x i))) :
    IntermediateField.adjoin F (Set.range x) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : v y ∈ (IntermediateField.adjoin F (Set.range x)).map v := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact h y
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
  rwa [v.toRingHom.injective hzy] at hz

end AuxNs3019.AuxNs3294.AuxNs5895
