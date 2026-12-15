module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.PolynomialRings.LogCotangentArtinGaloisEq
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs876
open Arithmetic2.V.EffectiveForm

theorem mvpoly_poly_eq_lem_1104 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) {S : MatrixLinearNs708} {g : ℕ} {θ : S.k}
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.PolynomialRingsNs1844 (G g) θ P o ξ C) {x : C} (hx : AlgOfSize (G (G g)) Γ.u x) :
    AlgOfSize (G^[3] g) (fun t : T => ξ t) (algebraMap C Ω x) := by
  have hL : PolynomialRingsNs10.CoreArithmeticNs134 G := hT.1
  let E : ArtinGaloisNs758 :=
    { K := Ω
      τ := Fin Γ.a ⊕ Γ.T
      y := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) (fun t : Γ.T => ξ t)
      indep := Γ.basis.1 }
  have hcard := Γ.card
  have val_fld_5822 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ Γ.T)
  have val_fld_6406 : T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ T)
  have h_step_hyp_40434 : G g + 1 ≤ G (G g) := hG.artin_galois_le_lem_3310 1 (G g)
  have sumDef_588 : E.ConvexMeasureNs1988 (G (G g)) fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    refine ⟨?_, ?_, fun o => ?_⟩
    · simp only [E, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · simp only [Fintype.card_option, Fintype.card_coe]
      omega
    · rcases o with _ | t
      · exact PolynomialRingsNs1062.artin_galois_eq_lem_8608 (fun t : Γ.T => ξ t) hx
      · exact (Γ.size t).mono (by omega)
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent ℚ fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    intro hind
    have hE := (AlgebraicIndependent.option_iff.1 ((S.artin_galois_iff_lem_510 _).2 hind)).2
    exact hE (hbasis.isAlgebraic.isAlgebraic _)
  exact hL.dependent E (G (G g)) (Option T) _ sumDef_588 h_lin_indep_not_hyp

end Corollaries.LogCotangent.PolynomialRingsNs876
