module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394
open MvPolynomial Pointwise

theorem polynomial_rings_prop_of_mvpoly_poly_lem_198 (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) {ArtinGaloisNs444 ArtinGaloisNs2586 : S.G.CoreArithmeticNs62 Ω} {ξ η : Fin (S.r + 1) → Ω} (h_step_hyp_48220 : ArtinGaloisNs444.ConvexMeasureNs74 ξ)
    (hQW : ArtinGaloisNs2586.ConvexMeasureNs74 η) (h_mem_hyp_3902 : ∀ l, ξ l ∈ A) (h_step_hyp_22602 : ∀ l, η l ∈ A) {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)}
    (hH : S.abelianHeightsDef_224 (ArtinGaloisNs444 - ArtinGaloisNs2586) = H) (hstab : H ≤ S.artinGaloisDef_1462 ArtinGaloisNs444) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous2 σ) (h_step_hyp_47160 : ArtinGaloisNs444.ArtinGaloisNs2186 σ) {P Q : S.G.CoreArithmeticNs62 S.E}
    (hP : P.ConvexMeasureNs74 fun l => φ ⟨ξ l, h_mem_hyp_3902 l⟩) (hQ : Q.ConvexMeasureNs74 fun l => φ ⟨η l, h_step_hyp_22602 l⟩) :
    P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).ArtinGaloisNs2186 σ := by
  classical
  have h_step_hyp_1944 : ∀ (t : Fin (S.r + 1) → A) (q : MvPolynomial (Fin (S.r + 1)) S.E),
      aeval (fun l => (t l : Ω)) q = 0 → aeval (fun l => φ (t l)) q = 0 := by
    intro t q hq
    have h2 : A.val (aeval t q) = aeval (fun l => (t l : Ω)) q :=
      DFunLike.congr_fun (MvPolynomial.comp_aeval t A.val) q
    have h1 : aeval t q = 0 := Subtype.val_injective (by
      change A.val (aeval t q) = A.val 0
      rw [h2, hq, map_zero])
    have h3 : φ (aeval t q) = aeval (fun l => φ (t l)) q := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ) q
    rw [← h3, h1, map_zero]
  have hspec : ∀ {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] (X : S.G.CoreArithmeticNs62 K) (p : S.G.CoreArithmeticNs62 S.E)
      (t : Fin (S.r + 1) → K) (s : Fin (S.r + 1) → S.E), X.ConvexMeasureNs74 t → p.ConvexMeasureNs74 s →
      (∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval t q = 0 → aeval s q = 0) → X.Specialises S.E p := by
    intro K _ _ _ X p t s hX hp h q e hq h0
    have h_le_hyp_5456 : Homogeneous2 (fun _ : Unit => q) := fun _ => ⟨e, hq⟩
    have h1 := (hX.ideal_iff_lem_104 h_le_hyp_5456).1 (fun _ => h0) ()
    exact (hp.ideal_iff_lem_104 h_le_hyp_5456).2 (fun _ => h q h1) ()
  obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := S.convex_measure_eq_of_measurable_lem_46 A.val Subtype.val_injective φ
  have hPJ : (ArtinGaloisNs444, P) ∈ J := (matrix_eq_zero_lem_168 _ _).2 ⟨fun l => ⟨ξ l, h_mem_hyp_3902 l⟩, h_step_hyp_48220, hP⟩
  have h_le_hyp_10838 : (ArtinGaloisNs2586, Q) ∈ J := (matrix_eq_zero_lem_168 _ _).2 ⟨fun l => ⟨η l, h_step_hyp_22602 l⟩, hQW, hQ⟩
  obtain ⟨t, h_le_hyp_8222, h_step_hyp_9678⟩ := (matrix_eq_zero_lem_168 _ _).1 (J.sub_mem hPJ h_le_hyp_10838)
  have hPQ : P - Q ∈ H := by
    have h : P - Q ∈ S.abelianHeightsDef_224 (ArtinGaloisNs444 - ArtinGaloisNs2586) := hspec _ _ _ _ h_le_hyp_8222 h_step_hyp_9678 fun q hq => h_step_hyp_1944 t q hq
    rwa [hH] at h
  refine ⟨hPQ, fun b hb => ?_⟩
  have h_mem_hyp_4252 : P ∈ S.abelianHeightsDef_224 ArtinGaloisNs444 :=
    hspec _ _ _ _ h_step_hyp_48220 hP fun q hq => h_step_hyp_1944 (fun l => ⟨ξ l, h_mem_hyp_3902 l⟩) q hq
  have hc : b - (P - Q) ∈ H := H.sub_mem hb hPQ
  have hbs : (b - (P - Q)) +ᵥ S.abelianHeightsDef_224 ArtinGaloisNs444 = S.abelianHeightsDef_224 ArtinGaloisNs444 := AddAction.mem_stabilizer_iff.1 (hstab hc)
  have hQb : Q + b ∈ S.abelianHeightsDef_224 ArtinGaloisNs444 := by
    have h : b - (P - Q) + P = Q + b := by abel
    rw [← hbs, ← h]
    exact Set.vadd_mem_vadd_set h_mem_hyp_4252
  intro i
  obtain ⟨e, he⟩ := hσ i
  have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_step_hyp_47160 i)
  rwa [aeval_map_algebraMap] at h

end Corollaries.LogCotangent.ArtinGaloisNs2394
