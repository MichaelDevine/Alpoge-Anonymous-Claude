import Proofs.CoreArithmetic.EffectiveFormCoreArithmeticEqPart14

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.Data2 Parshin.AbelianHeightsNs112.MatrixLinearNs28 CoreArithmeticNs2284
open Parshin.LinearRecurrenceNs8 (detProdDef)

namespace CoreArithmeticNs2438

variable {P : Type} [PolynomialRingsNs10 P] {V : P → Type} (al : ArtinGaloisStruct668) (mvpolyPolyDef_182 : ArtinGaloisStruct62) (mm : MatrixStruct60) (matrix_linear_mem_lem_2754 : ArtinGaloisStruct188)
  {g r s M : P → ℕ}

theorem artin_galois_mem_lem_582 (hg : ArtinGaloisNs2378 g) (w : ℕ) : ArtinGaloisNs2378 fun π => dim (g π) w := (ArtinGaloisNs2378.const _).mul hg.core_arithmetic_prop_lem_12

theorem matrix_eq_lem_2394 (hr : ArtinGaloisNs2378 r) (hM : ArtinGaloisNs2378 M) : FewOptimal fun π => MatrixLinearNs1254 (r π) (M π) :=
  ((FewOptimal.fin hr).polynomial_rings_eq_lem_20 (FewOptimal.fin hM)).sum_prod_mem_of_mvpoly_poly_lem (FewOptimal.fin hr)

include al

theorem core_arithmetic_eq_of_matrix_lem_688 (hr : ArtinGaloisNs2378 r) (A A' : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (x : ∀ π, MatrixLinearNs1254 (r π) (M π))
    (j : ∀ π, Fin (M π)) : WittSubspaceNs1056 V fun π τ => sumDef ((A π).map τ.φ) ((A' π).map τ.φ) (x π) (j π) :=
  al.det (M := fun π τ => (((A π).map τ.φ).submatrix id (x π).1).updateCol (x π).2 fun l => (A' π).map τ.φ l (j π))
    hr fun _ _ ρ _ i => core_arithmetic_eq_of_matrix_lem_412 al (fun π τ => ((A (ρ π)).map τ.φ).submatrix id (x (ρ π)).1)
      (fun π τ l => (A' (ρ π)).map τ.φ l (j (ρ π))) _ _ _
      (al.atom fun π => A (ρ π) (i π).1 ((x (ρ π)).1 (i π).2)) (al.atom fun π => A' (ρ π) (i π).1 (j (ρ π)))

theorem core_arithmetic_eq_lem_15264 (hg : ArtinGaloisNs2378 g) (z : ∀ π, AbelianHeightsNs136 (V π) (g π) (s π) (M π)) (t : ∀ π, CoreArithmeticNs1322 (g π) (M π))
    (j : ∀ π, Fin (M π)) : WittSubspaceNs1056 V fun π τ => ((z π).map τ.φ).row (t π) (j π) :=
  have h := artin_galois_mem_lem_582 hg
  al.mul (al.sub
    (al.mul (core_arithmetic_eq_of_matrix_lem_688 al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).1) j)
      (core_arithmetic_eq_of_matrix_lem_688 al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).2.1) j))
    (al.mul (core_arithmetic_eq_of_matrix_lem_688 al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).2.1) j)
      (core_arithmetic_eq_of_matrix_lem_688 al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).1) j)))
    (core_arithmetic_eq_of_matrix_lem_688 al (h 17) (fun π => (z π).C) (fun π => (z π).C) (fun π => (t π).2.2) j)

include mvpolyPolyDef_182 matrix_linear_mem_lem_2754

theorem core_arithmetic_eq_of_matrix_lem_278 (hr : ArtinGaloisNs2378 r) (hs : ArtinGaloisNs2378 s) (hM : ArtinGaloisNs2378 M) (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π))
    (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) (w : ℕ) (x : ∀ π, MatrixLinearNs1254 (r π) (M π)) :
    CombinatoricsGraphNs4 V fun π τ => subsetEqualIndicator τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w) (x π) :=
  mvpolyPolyDef_182.inv (mvpolyPolyDef_182.many (f := fun π τ j => τ.v (sumDef ((A π).map τ.φ) ((A π).map τ.φ) (x π) j) *
    wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w j) (FewOptimal.fin hM) fun _ _ ρ hρ j => mvpolyPolyDef_182.mul
      (mvpolyPolyDef_182.atom (core_arithmetic_eq_of_matrix_lem_688 al (hr.comp hρ) (fun π => A (ρ π)) (fun π => A (ρ π)) (fun π => x (ρ π)) j))
      (matrix_linear_mem_lem_2754 _ _ _ _ (fun _ => w) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (.const w))).1

theorem core_arithmetic_eq_lem_22480 (hg : ArtinGaloisNs2378 g) (hs : ArtinGaloisNs2378 s) (hM : ArtinGaloisNs2378 M) (z : ∀ π, AbelianHeightsNs136 (V π) (g π) (s π) (M π))
    (t : ∀ π, CoreArithmeticNs1322 (g π) (M π)) : CombinatoricsGraphNs4 V fun π τ => ((z π).map τ.φ).tensorLiouvilleDef_24 τ.v (t π) :=
  have h := artin_galois_mem_lem_582 hg
  mvpolyPolyDef_182.mul (mvpolyPolyDef_182.mul
    (core_arithmetic_eq_of_matrix_lem_278 al mvpolyPolyDef_182 matrix_linear_mem_lem_2754 (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).1)
    (core_arithmetic_eq_of_matrix_lem_278 al mvpolyPolyDef_182 matrix_linear_mem_lem_2754 (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).2.1))
    (core_arithmetic_eq_of_matrix_lem_278 al mvpolyPolyDef_182 matrix_linear_mem_lem_2754 (h 17) hs hM (fun π => (z π).C) (fun π => (z π).b) (fun π => (z π).ξ) 17 fun π => (t π).2.2)

include mm

omit al mvpolyPolyDef_182 in
theorem core_arithmetic_eq_of_matrix_lem_794 (hr : ArtinGaloisNs2378 r) (hs : ArtinGaloisNs2378 s) (hM : ArtinGaloisNs2378 M) (z : ∀ π, AbelianHeightsNs136 (V π) (g π) (s π) (M π)) (w : ℕ)
    (A : ∀ π (τ : ConvexMeasureNs42 (V π)), Matrix (Fin (r π)) (Fin (M π)) τ.k)
    (hA : IsArtinGaloisPropPred106 (fun π => Fin (r π) × Fin (M π)) fun _ _ ρ j =>
      WittSubspaceNs1056 (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) :
    CombinatoricsGraphNs4 V fun π τ => detProdDef τ.v (A π τ) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) :=
  (mm P V _ r A (fun π τ => wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) hr (FewOptimal.fin hM) hA fun _ _ ρ hρ j =>
    matrix_linear_mem_lem_2754 _ _ _ _ (fun _ => w) (fun π => (z (ρ π)).b) (fun π => (z (ρ π)).ξ) j (hs.comp hρ) (.const w)).1

theorem core_arithmetic_eq_lem_20812 (hg : ArtinGaloisNs2378 g) (hs : ArtinGaloisNs2378 s) (hM : ArtinGaloisNs2378 M) (z : ∀ π, AbelianHeightsNs136 (V π) (g π) (s π) (M π)) :
    CombinatoricsGraphNs4 V fun π τ => ((z π).map τ.φ).matrix_linear_mem_of_mvpoly_poly_lem_134 τ.v :=
  have h := artin_galois_mem_lem_582 hg
  (mvpolyPolyDef_182.many (I := fun π => Fin (dim (g π) 32) → CoreArithmeticNs1322 (g π) (M π))
    (f := fun π τ a => detProdDef τ.v (((z π).map τ.φ).row.submatrix a id) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ 32) *
      ∏ i, ((z π).map τ.φ).tensorLiouvilleDef_24 τ.v (a i))
    ((FewOptimal.fin (h 32)).polynomial_rings_eq_lem_20 ((matrix_eq_lem_2394 (h 7) hM).sum_prod_mem_of_mvpoly_poly_lem ((matrix_eq_lem_2394 (h 7) hM).sum_prod_mem_of_mvpoly_poly_lem (matrix_eq_lem_2394 (h 17) hM))))
    fun _ _ ρ hρ a => mvpolyPolyDef_182.mul
      (core_arithmetic_eq_of_matrix_lem_794 mm matrix_linear_mem_lem_2754 ((h 32).comp hρ) (hs.comp hρ) (hM.comp hρ) (fun π => z (ρ π)) 32
        (fun π τ => ((z (ρ π)).map τ.φ).row.submatrix (a π) id) fun _ _ ρ' h_le_hyp_10960 j =>
          core_arithmetic_eq_lem_15264 al (hg.comp (hρ.comp h_le_hyp_10960)) (fun π => z (ρ (ρ' π))) (fun π => a (ρ' π) (j π).1) fun π => (j π).2)
      ((mvpolyPolyDef_182.many (f := fun π τ i => ((z (ρ π)).map τ.φ).tensorLiouvilleDef_24 τ.v (a π i)) (FewOptimal.fin ((h 32).comp hρ))
        fun _ _ ρ' h_le_hyp_10960 i => core_arithmetic_eq_lem_22480 al mvpolyPolyDef_182 matrix_linear_mem_lem_2754 (hg.comp (hρ.comp h_le_hyp_10960)) (hs.comp (hρ.comp h_le_hyp_10960)) (hM.comp (hρ.comp h_le_hyp_10960))
          (fun π => z (ρ (ρ' π))) fun π => a (ρ' π) (i π)).2.2 fun _ => Finset.univ)).1

end CoreArithmeticNs2438

open CoreArithmeticNs2438 in
theorem core_arithmetic_eq_lem_4448 : IsArtinGaloisEqPred996 := fun al mvpolyPolyDef_182 tr mm matrix_linear_mem_lem_2754 _ _ _ _ _ _ z hg hs hM =>
  ⟨tr.neg (tr.log (core_arithmetic_eq_of_matrix_lem_794 mm matrix_linear_mem_lem_2754 hg hs hM z 1 (fun π τ => (z π).V₁.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₁ (j π).1 (j π).2)),
    tr.neg (tr.log (core_arithmetic_eq_of_matrix_lem_794 mm matrix_linear_mem_lem_2754 (artin_galois_mem_lem_582 hg 2) hs hM z 2 (fun π τ => (z π).V₂.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₂ (j π).1 (j π).2)),
    tr.max tr.zero (tr.neg (tr.log (core_arithmetic_eq_lem_20812 al mvpolyPolyDef_182 mm matrix_linear_mem_lem_2754 hg hs hM z)))⟩

end Arithmetic2.EffectiveForm
