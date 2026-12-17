module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24
public import Proofs.MvPolynomial.MvpolyAlgHomFinset9
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.Norm.NormMod3
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2694
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_13589 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) {S : AuxNs1802} {g : ℕ} {θ : S.k}
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.AuxNs5504 (G g) θ P o ξ C) {x : C} (hx : aux_sym_9536 (G (G g)) Γ.u x) :
    aux_sym_9536 (G^[3] g) (fun t : T => ξ t) (algebraMap C Ω x) := by
  have hL : AuxNs32.AuxNs263 G := hT.1
  let E : AuxNs1828 :=
    { K := Ω
      τ := Fin Γ.a ⊕ Γ.T
      y := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) (fun t : Γ.T => ξ t)
      indep := Γ.basis.1 }
  have hcard := Γ.card
  have aux_sym_9572 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ Γ.T)
  have aux_sym_10464 : T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ T)
  have h_step_35702 : G g + 1 ≤ G (G g) := hG.aux_le_lem_9459 1 (G g)
  have aux_sym_9871 : E.AuxStruct302 (G (G g)) fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    refine ⟨?_, ?_, fun o => ?_⟩
    · simp only [E, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · simp only [Fintype.card_option, Fintype.card_coe]
      omega
    · rcases o with _ | t
      · exact AuxNs3186.aux_lem_27106 (fun t : Γ.T => ξ t) hx
      · exact (Γ.size t).mono (by omega)
  have h_step_32633 : ¬ AlgebraicIndependent ℚ fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    intro hind
    have hE := (AlgebraicIndependent.option_iff.1 ((S.aux_iff_lem_1309 _).2 hind)).2
    exact hE (hbasis.isAlgebraic.isAlgebraic _)
  exact hL.dependent E (G (G g)) (Option T) _ aux_sym_9871 h_step_32633

end AuxNs3019.AuxNs3294.AuxNs2694
