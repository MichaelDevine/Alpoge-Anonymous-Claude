import Proofs.ArtinGalois.EffectiveFormTensorLiouville22

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin.LinearRecurrenceNs8 (detProdDef coreArithmeticDef_98 val_lt_lem_294 top)

namespace CoreArithmeticNs2284

variable {P : Type} [PolynomialRingsNs10 P] {V : P → Type}

theorem core_arithmetic_eq_lem_10084 (al : ArtinGaloisStruct668) {f g : ∀ π (τ : ConvexMeasureNs42 (V π)), τ.k} (p : P → Prop) [∀ π, Decidable (p π)]
    (hf : WittSubspaceNs1056 V f) (hg : WittSubspaceNs1056 V g) : WittSubspaceNs1056 V fun π τ => if p π then f π τ else g π τ := by
  refine al.cases p ?_ ?_
  · convert al.pull (ρ := fun π : {π // p π} => π.1) hf ArtinGaloisNs2378.id'.val using 2 with π
    exact funext fun τ => if_pos π.2
  · convert al.pull (ρ := fun π : {π // ¬p π} => π.1) hg ArtinGaloisNs2378.id'.val using 2 with π
    exact funext fun τ => if_neg π.2

theorem core_arithmetic_eq_of_matrix_lem_412 (al : ArtinGaloisStruct668) {r : P → ℕ} (M : ∀ π (τ : ConvexMeasureNs42 (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : ConvexMeasureNs42 (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : WittSubspaceNs1056 V fun π τ => M π τ (i π) (j π)) (hp : WittSubspaceNs1056 V fun π τ => p π τ (i π)) :
    WittSubspaceNs1056 V fun π τ => (M π τ).updateCol (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateCol_apply]
  exact core_arithmetic_eq_lem_10084 al _ hp hM

theorem core_arithmetic_eq_of_matrix_lem_744 (al : ArtinGaloisStruct668) {r : P → ℕ} (M : ∀ π (τ : ConvexMeasureNs42 (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : ConvexMeasureNs42 (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : WittSubspaceNs1056 V fun π τ => M π τ (i π) (j π)) (hp : WittSubspaceNs1056 V fun π τ => p π τ (j π)) :
    WittSubspaceNs1056 V fun π τ => (M π τ).updateRow (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateRow_apply]
  exact core_arithmetic_eq_lem_10084 al _ hp hM

theorem core_arithmetic_eq_lem_22538 (al : ArtinGaloisStruct668) (mvpolyPolyDef_182 : ArtinGaloisStruct62) : MatrixStruct60 := by
  intro P _ V J r A ω hr matrix_eq_zero_lem_168 hA hω
  have h1 : CombinatoricsGraphNs4 V fun π τ => detProdDef τ.v (A π τ) (ω π τ) :=
    (mvpolyPolyDef_182.many (I := fun π => Fin (r π) → J π)
      (f := fun π τ σ => τ.v ((A π τ).submatrix id σ).det * ∏ j, ω π τ (σ j)) ((FewOptimal.fin hr).polynomial_rings_eq_lem_20 matrix_eq_zero_lem_168)
      fun _ _ ρ hρ σ => mvpolyPolyDef_182.mul
        (mvpolyPolyDef_182.atom (al.det (M := fun π τ => (A (ρ π) τ).submatrix id (σ π)) (hr.comp hρ) fun _ _ ρ' h_le_hyp_10960 j =>
          hA _ (fun π => ρ (ρ' π)) (hρ.comp h_le_hyp_10960) fun π => ((j π).1, σ (ρ' π) (j π).2)))
        ((mvpolyPolyDef_182.many (f := fun π τ j => ω (ρ π) τ (σ π j)) (FewOptimal.fin (hr.comp hρ)) fun _ _ ρ' h_le_hyp_10960 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp h_le_hyp_10960) fun π => σ (ρ' π) (j π)).2.2 fun _ => Finset.univ)).1
  have h2 : CombinatoricsGraphNs4 V fun π τ => top τ.v (A π τ) (ω π τ) :=
    (mvpolyPolyDef_182.many (I := fun π => Fin (r π) × J π) (f := fun π τ q => τ.v (A π τ q.1 q.2) * ω π τ q.2)
      ((FewOptimal.fin hr).sum_prod_mem_of_mvpoly_poly_lem matrix_eq_zero_lem_168) fun _ _ ρ hρ q => mvpolyPolyDef_182.mul (mvpolyPolyDef_182.atom (hA _ ρ hρ q)) (hω _ ρ hρ fun π => (q π).2)).1
  refine ⟨h1, mvpolyPolyDef_182.mul (mvpolyPolyDef_182.pow (mvpolyPolyDef_182.max mvpolyPolyDef_182.one h2) hr) (mvpolyPolyDef_182.max mvpolyPolyDef_182.one (mvpolyPolyDef_182.inv h1)), fun p hp => ?_⟩
  simp only [val_lt_lem_294, div_eq_mul_inv]
  exact mvpolyPolyDef_182.mul (mvpolyPolyDef_182.many (I := fun π => (Fin (r π) → J π) × Fin (r π))
      (f := fun π τ x => τ.v (((A π τ).submatrix id x.1).updateCol x.2 (p π τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω π τ (x.1 j)) (((FewOptimal.fin hr).polynomial_rings_eq_lem_20 matrix_eq_zero_lem_168).sum_prod_mem_of_mvpoly_poly_lem (FewOptimal.fin hr))
      fun _ _ ρ hρ x => mvpolyPolyDef_182.mul
        (mvpolyPolyDef_182.atom (al.det (M := fun π τ => ((A (ρ π) τ).submatrix id (x π).1).updateCol (x π).2 (p (ρ π) τ))
          (hr.comp hρ) fun _ _ ρ' h_le_hyp_10960 j => core_arithmetic_eq_of_matrix_lem_412 al
            (fun π τ => (A (ρ (ρ' π)) τ).submatrix id (x (ρ' π)).1) (fun π τ => p (ρ (ρ' π)) τ) _ _ _
            (hA _ (fun π => ρ (ρ' π)) (hρ.comp h_le_hyp_10960) fun π => ((j π).1, (x (ρ' π)).1 (j π).2))
            (al.pull hp.2 ((hρ.comp h_le_hyp_10960).polynomial_rings_eq_lem_5544 fun π => (j π).1))))
        ((mvpolyPolyDef_182.many (f := fun π τ j => ω (ρ π) τ ((x π).1 j)) (FewOptimal.fin (hr.comp hρ)) fun _ _ ρ' h_le_hyp_10960 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp h_le_hyp_10960) fun π => (x (ρ' π)).1 (j π)).2.2
            fun π => Finset.univ.erase (x π).2)).1 (mvpolyPolyDef_182.inv h1)

theorem core_arithmetic_eq_lem_18156 (al : ArtinGaloisStruct668) (mvpolyPolyDef_182 : ArtinGaloisStruct62) : ArtinGaloisStruct188 := fun _ _ _ _ _ _ b ξ j hs hw =>
  mvpolyPolyDef_182.pow (mvpolyPolyDef_182.many (f := fun π τ l => τ.v (τ.φ (ξ π (j π)) - τ.φ (b π l))) (FewOptimal.fin hs) fun _ _ ρ _ l =>
    mvpolyPolyDef_182.atom (al.sub (al.atom fun π => ξ (ρ π) (j (ρ π))) (al.atom fun π => b (ρ π) (l π)))).2.1 hw

end CoreArithmeticNs2284

theorem core_arithmetic_eq_lem_5706 : IsArtinGaloisEqPred1502 := fun al mvpolyPolyDef_182 => ⟨CoreArithmeticNs2284.core_arithmetic_eq_lem_22538 al mvpolyPolyDef_182, CoreArithmeticNs2284.core_arithmetic_eq_lem_18156 al mvpolyPolyDef_182⟩

end Arithmetic2.EffectiveForm
