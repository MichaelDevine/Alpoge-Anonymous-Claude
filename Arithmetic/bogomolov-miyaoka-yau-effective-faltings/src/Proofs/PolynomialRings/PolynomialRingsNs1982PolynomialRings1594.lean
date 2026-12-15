module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1982
open MvPolynomial Pointwise

theorem polynomial_rings_prop_lem_1594 (S : MatrixLinearNs708) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {ArtinGaloisNs444 : S.G.CoreArithmeticNs62 Ω} {ξ : Fin (S.r + 1) → Ω} (h_step_hyp_48220 : ArtinGaloisNs444.ConvexMeasureNs74 ξ)
    {IsPolynomialRingsExistsPred166 : S.G.CoreArithmeticNs62 C} {η : Fin (S.r + 1) → C} (h_ne_zero_hyp_1238 : IsPolynomialRingsExistsPred166.ConvexMeasureNs74 η) (h_step_hyp_34904 : PolynomialRingsNs808 C ξ η)
    {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)}
    (hH : S.abelianHeightsDef_224 (ArtinGaloisNs444 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) IsPolynomialRingsExistsPred166) = H)
    (hstab : H ≤ S.artinGaloisDef_1462 ArtinGaloisNs444) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous2 σ)
    (h_step_hyp_47160 : ArtinGaloisNs444.ArtinGaloisNs2186 σ) (A : Subalgebra S.E Ω) (φ : A →ₐ[S.E] S.E) (h_mem_hyp_3902 : ∀ l, ξ l ∈ A)
    (h_step_hyp_22602 : ∀ l, algebraMap C Ω (η l) ∈ A) {P Q : S.G.CoreArithmeticNs62 S.E} (hP : P.ConvexMeasureNs74 fun l => φ ⟨ξ l, h_mem_hyp_3902 l⟩)
    (hQ : Q.ConvexMeasureNs74 fun l => φ ⟨algebraMap C Ω (η l), h_step_hyp_22602 l⟩) : P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).ArtinGaloisNs2186 σ := by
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
  have h_le_hyp_10838 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) IsPolynomialRingsExistsPred166, Q) ∈ J :=
    (matrix_eq_zero_lem_168 _ _).2 ⟨fun l => ⟨algebraMap C Ω (η l), h_step_hyp_22602 l⟩, S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_ne_zero_hyp_1238, hQ⟩
  obtain ⟨t, h_le_hyp_8222, h_step_hyp_9678⟩ := (matrix_eq_zero_lem_168 _ _).1 (J.sub_mem hPJ h_le_hyp_10838)
  refine ⟨?_, fun b hb => ?_⟩
  · have h : P - Q ∈ S.abelianHeightsDef_224 (ArtinGaloisNs444 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) IsPolynomialRingsExistsPred166) :=
      hspec _ _ _ _ h_le_hyp_8222 h_step_hyp_9678 fun q hq => h_step_hyp_1944 t q hq
    rw [hH] at h
    exact h
  ·
    have h_mem_hyp_2912 : Q ∈ S.abelianHeightsDef_224 ArtinGaloisNs444 := by
      refine hspec _ _ _ _ h_step_hyp_48220 hQ fun q hq => h_step_hyp_1944 (fun l => ⟨algebraMap C Ω (η l), h_step_hyp_22602 l⟩) q ?_
      have h1 : aeval η (map (algebraMap S.E C) q) = 0 := h_step_hyp_34904 _ (by rw [aeval_map_algebraMap]; exact hq)
      rw [aeval_map_algebraMap] at h1
      change aeval (algebraMap C Ω ∘ η) q = 0
      rw [aeval_algebraMap_apply, h1, map_zero]
    have hbs : b +ᵥ S.abelianHeightsDef_224 ArtinGaloisNs444 = S.abelianHeightsDef_224 ArtinGaloisNs444 := AddAction.mem_stabilizer_iff.1 (hstab hb)
    have hQb : Q + b ∈ S.abelianHeightsDef_224 ArtinGaloisNs444 := by
      rw [← hbs, add_comm]
      exact Set.vadd_mem_vadd_set h_mem_hyp_2912
    intro i
    obtain ⟨e, he⟩ := hσ i
    have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_step_hyp_47160 i)
    rwa [aeval_map_algebraMap] at h

end Corollaries.LogCotangent.PolynomialRingsNs1982
