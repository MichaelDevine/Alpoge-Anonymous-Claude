import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixDefs3

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225.aux_sym_170 (detISupProdDef auxDef_245 aux_sym_10587 top)

namespace MatrixDetNs31

variable {P : Type} [AuxNs32 P] {V : P → Type}

theorem aux_lem_13049 (al : aux_decl_1014) {f g : ∀ π (τ : AuxNs147 (V π)), τ.k} (p : P → Prop) [∀ π, Decidable (p π)]
    (hf : aux_sym_9507 V f) (hg : aux_sym_9507 V g) : aux_sym_9507 V fun π τ => if p π then f π τ else g π τ := by
  refine al.cases p ?_ ?_
  · convert al.pull (ρ := fun π : {π // p π} => π.1) hf AuxNs5212.id'.val using 2 with π
    exact funext fun τ => if_pos π.2
  · convert al.pull (ρ := fun π : {π // ¬p π} => π.1) hg AuxNs5212.id'.val using 2 with π
    exact funext fun τ => if_neg π.2

theorem of_matrix_lem_183 (al : aux_decl_1014) {r : P → ℕ} (M : ∀ π (τ : AuxNs147 (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : AuxNs147 (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : aux_sym_9507 V fun π τ => M π τ (i π) (j π)) (hp : aux_sym_9507 V fun π τ => p π τ (i π)) :
    aux_sym_9507 V fun π τ => (M π τ).updateCol (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateCol_apply]
  exact aux_lem_13049 al _ hp hM

theorem of_matrix_lem_328 (al : aux_decl_1014) {r : P → ℕ} (M : ∀ π (τ : AuxNs147 (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : AuxNs147 (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : aux_sym_9507 V fun π τ => M π τ (i π) (j π)) (hp : aux_sym_9507 V fun π τ => p π τ (j π)) :
    aux_sym_9507 V fun π τ => (M π τ).updateRow (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateRow_apply]
  exact aux_lem_13049 al _ hp hM

theorem aux_lem_29146 (al : aux_decl_1014) (aux_sym_1403 : aux_decl_504) : matrixDef_182 := by
  intro P _ V J r A ω hr aux_sym_5952 hA hω
  have h1 : aux_sym_87 V fun π τ => detISupProdDef τ.v (A π τ) (ω π τ) :=
    (aux_sym_1403.many (I := fun π => Fin (r π) → J π)
      (f := fun π τ σ => τ.v ((A π τ).submatrix id σ).det * ∏ j, ω π τ (σ j)) ((AuxNs1384.fin hr).aux_lem_54 aux_sym_5952)
      fun _ _ ρ hρ σ => aux_sym_1403.mul
        (aux_sym_1403.atom (al.det (M := fun π τ => (A (ρ π) τ).submatrix id (σ π)) (hr.comp hρ) fun _ _ ρ' h_step_39170 j =>
          hA _ (fun π => ρ (ρ' π)) (hρ.comp h_step_39170) fun π => ((j π).1, σ (ρ' π) (j π).2)))
        ((aux_sym_1403.many (f := fun π τ j => ω (ρ π) τ (σ π j)) (AuxNs1384.fin (hr.comp hρ)) fun _ _ ρ' h_step_39170 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp h_step_39170) fun π => σ (ρ' π) (j π)).2.2 fun _ => Finset.univ)).1
  have h2 : aux_sym_87 V fun π τ => top τ.v (A π τ) (ω π τ) :=
    (aux_sym_1403.many (I := fun π => Fin (r π) × J π) (f := fun π τ q => τ.v (A π τ q.1 q.2) * ω π τ q.2)
      ((AuxNs1384.fin hr).aux_decl_100 aux_sym_5952) fun _ _ ρ hρ q => aux_sym_1403.mul (aux_sym_1403.atom (hA _ ρ hρ q)) (hω _ ρ hρ fun π => (q π).2)).1
  refine ⟨h1, aux_sym_1403.mul (aux_sym_1403.pow (aux_sym_1403.max aux_sym_1403.one h2) hr) (aux_sym_1403.max aux_sym_1403.one (aux_sym_1403.inv h1)), fun p hp => ?_⟩
  simp only [aux_sym_10587, div_eq_mul_inv]
  exact aux_sym_1403.mul (aux_sym_1403.many (I := fun π => (Fin (r π) → J π) × Fin (r π))
      (f := fun π τ x => τ.v (((A π τ).submatrix id x.1).updateCol x.2 (p π τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω π τ (x.1 j)) (((AuxNs1384.fin hr).aux_lem_54 aux_sym_5952).aux_decl_100 (AuxNs1384.fin hr))
      fun _ _ ρ hρ x => aux_sym_1403.mul
        (aux_sym_1403.atom (al.det (M := fun π τ => ((A (ρ π) τ).submatrix id (x π).1).updateCol (x π).2 (p (ρ π) τ))
          (hr.comp hρ) fun _ _ ρ' h_step_39170 j => of_matrix_lem_183 al
            (fun π τ => (A (ρ (ρ' π)) τ).submatrix id (x (ρ' π)).1) (fun π τ => p (ρ (ρ' π)) τ) _ _ _
            (hA _ (fun π => ρ (ρ' π)) (hρ.comp h_step_39170) fun π => ((j π).1, (x (ρ' π)).1 (j π).2))
            (al.pull hp.2 ((hρ.comp h_step_39170).aux_lem_24839 fun π => (j π).1))))
        ((aux_sym_1403.many (f := fun π τ j => ω (ρ π) τ ((x π).1 j)) (AuxNs1384.fin (hr.comp hρ)) fun _ _ ρ' h_step_39170 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp h_step_39170) fun π => (x (ρ' π)).1 (j π)).2.2
            fun π => Finset.univ.erase (x π).2)).1 (aux_sym_1403.inv h1)

theorem aux_lem_23548 (al : aux_decl_1014) (aux_sym_1403 : aux_decl_504) : auxDef_3977 := fun _ _ _ _ _ _ b ξ j hs hw =>
  aux_sym_1403.pow (aux_sym_1403.many (f := fun π τ l => τ.v (τ.φ (ξ π (j π)) - τ.φ (b π l))) (AuxNs1384.fin hs) fun _ _ ρ _ l =>
    aux_sym_1403.atom (al.sub (al.atom fun π => ξ (ρ π) (j (ρ π))) (al.atom fun π => b (ρ π) (l π)))).2.1 hw

end MatrixDetNs31

theorem aux_sym_2614 : auxDef_9716 := fun al aux_sym_1403 => ⟨MatrixDetNs31.aux_lem_29146 al aux_sym_1403, MatrixDetNs31.aux_lem_23548 al aux_sym_1403⟩

end aux_sym_5167.aux_sym_7037
