module
public import Proofs.ArtinGalois.MatrixLinearNs1138ArtinGaloisEq
public import Proofs.PolynomialRings.MatrixLinearNs1138PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.MatrixLinearNs1138
open Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs Arithmetic2.V Module

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

variable [NumberField k]

theorem artin_galois_exists_lem_554 (hE : PolynomialRingsStruct268) (hD : AbelianHeightsStruct226) (A : V.SchemesCurvesNs8)
    (h : Algebra.IsAlgebraic (IsAbsExistsPred276 A) V.K) :
    ∃ (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K),
      (∀ i, 0 < m i ∧ A.AbelianHeightsNs520 (m i) (s i) ∧ A.AbelianHeightsNs520 (m i) (s' i) ∧ s' i ≠ 0) ∧
        AlgebraicIndependent k fun i => s i / s' i := by
  obtain ⟨_, _, 𝒜, -, -⟩ := hE k V Empty Empty.elim
  have hτ := polynomial_rings_eq_lem_5910 hD 𝒜
  let S : Set V.K :=
    {f | ∃ m, 0 < m ∧ ∃ s s', A.AbelianHeightsNs520 m s ∧ A.AbelianHeightsNs520 m s' ∧ s' ≠ 0 ∧ f = s / s'}
  have hK : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h
  obtain ⟨u, h_step_hyp_39884, hu⟩ := exists_isTranscendenceBasis_subset (R := k) S
  obtain ⟨e⟩ := Cardinal.eq.mp (hτ.cardinalMk_eq hu)
  choose m hm s s' hs hs' h0 he using fun i => h_step_hyp_39884 (e i).2
  refine ⟨m, s, s', fun i => ⟨hm i, hs i, hs' i, h0 i⟩, ?_⟩
  have h_eq_hyp_9734 : (fun i => s i / s' i) = ((↑) : u → V.K) ∘ e := funext fun i => (he i).symm
  rw [h_eq_hyp_9734]
  exact hu.1.comp e e.injective

end Arithmetic2.CompleteVarieties.MatrixLinearNs1138
