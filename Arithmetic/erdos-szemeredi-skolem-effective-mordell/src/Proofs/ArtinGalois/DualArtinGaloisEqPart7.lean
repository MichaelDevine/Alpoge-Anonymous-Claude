module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.MatrixLinear.DualRelationsMatrixDetSum
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsExists
public import Proofs.ConvexMeasure.AbelianHeightsMeasurableAbsEq
public import Proofs.ConvexMeasure.AbelianHeightsCoeffNormSum
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings1952
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois3076

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Module

namespace ArtinGaloisNs1014

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem artin_galois_eq_of_coeff_lem (m : AbelianHeightsNs168 L F g) {φ : F} {x : Fin g → F} (hφ : (m.coeff : F) = φ)
    (hx : ∀ j, (m.coord j : F) = x j) (σ : L →+* ℂ) : IsCoeffEqPred6 σ φ x = m.IsCoeffNormSumEqPred σ := by
  have hR := coeff_eq_lem_582 abs_eq_zero_lem_54
  have key : ∀ m' : AbelianHeightsNs168 L F g, (m'.coeff : F) = φ → (∀ j, (m'.coord j : F) = x j) →
      m'.IsCoeffNormSumEqPred σ = m.IsCoeffNormSumEqPred σ := by
    intro m' h₁ h₂
    obtain ⟨n, n', hmn, hc₁, h_inj_hyp_234, h_step_hyp_56166, hc₂, h_step_hyp_22368, heq⟩ := polynomial_rings_eq_lem_1900 g L F m m'
    rw [hR g L F m n hmn hc₁ h_inj_hyp_234 σ, hR g L F m' n' h_step_hyp_56166 hc₂ h_step_hyp_22368 σ]
    refine (hR g L F n n' heq.le (fun j => ?_) ?_ σ).symm
    · rw [← hc₁ j, ← hc₂ j, hx j, h₂ j]
    · rw [← h_inj_hyp_234, ← h_step_hyp_22368, hφ, h₁]
  unfold IsCoeffEqPred6
  refine le_antisymm (iInf₂_le m ⟨hφ, hx⟩) (le_iInf₂ fun m' h => (key m' h.1 h.2).ge)

theorem artin_galois_eq_lem_5640 (m : AbelianHeightsNs168 L F g) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))) F := by
  set E := IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))
  haveI : Algebra.IsAlgebraic E F := m.isTranscendenceBasis.isAlgebraic_field
  obtain ⟨S, hS⟩ := m.ring_fg
  have hL : IntermediateField.adjoin L (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    haveI := m.isFractionRing
    have mem : ∀ r : m.ring, (r : F) ∈ IntermediateField.adjoin L (S : Set F) := fun r =>
      IntermediateField.algebra_adjoin_le_adjoin L (S : Set F) (by rw [hS]; exact r.2)
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) f
    exact div_mem (mem a) (mem b)
  have hE : IntermediateField.adjoin E (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin L (S : Set F) := by rw [hL]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin L (S : Set F) ≤ (IntermediateField.adjoin E (S : Set F)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E (S : Set F) hs
    exact hle hf
  have hfin := IntermediateField.finiteDimensional_adjoin (K := E) (S := (S : Set F))
    fun s _ => (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  rw [hE] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem artin_galois_eq_lem_10074 {x : Fin g → F} (hx : LinearRecurrenceNs4 L x) :
    ∃ S : Finset F, IntermediateField.adjoin L (S : Set F) = ⊤ := by
  classical
  set E := IntermediateField.adjoin L (Set.range x)
  haveI : FiniteDimensional E F := hx.2
  let b := Module.finBasis E F
  refine ⟨Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F), ?_⟩
  rw [eq_top_iff]
  intro f _
  set A := IntermediateField.adjoin L ((Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F) : Finset F) : Set F)
  have h_step_hyp_8266 : ∀ e : E, (e : F) ∈ A := fun e =>
    IntermediateField.adjoin.mono L (Set.range x) _ (fun y ⟨j, hj⟩ => by simp [← hj]) e.2
  have h_mvpoly_poly_mem_hyp_4 : ∀ i, (b i : F) ∈ A := fun i => IntermediateField.subset_adjoin L _ (by simp)
  rw [← b.sum_repr f]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (h_step_hyp_8266 _) (h_mvpoly_poly_mem_hyp_4 i)

end ArtinGaloisNs1014

open ArtinGaloisNs1014 in
public theorem artin_galois_eq_lem_9184 : IsCoreArithmeticEqPred2286 := by
  intro L F _ _ _ g
  refine ⟨fun m => ⟨⟨m.isTranscendenceBasis.1, artin_galois_eq_lem_5640 m⟩,
    fun σ => artin_galois_eq_of_coeff_lem m rfl (fun _ => rfl) σ⟩, fun φ x hx hφ => ?_⟩
  obtain ⟨S, hS⟩ := artin_galois_eq_lem_10074 hx
  obtain ⟨m, matrix_linear_eq_lem_10524, hcf⟩ := artin_galois_eq_lem_10528 L F g S hS x φ
    (MatrixLinearRelationsNs.polynomial_rings_prop_lem_908 hx) hφ
  refine ⟨⟨m, hcf, matrix_linear_eq_lem_10524⟩, fun σ c hc => ?_⟩
  rw [artin_galois_eq_of_coeff_lem m hcf matrix_linear_eq_lem_10524 σ, ← coeff_norm_sum_eq_lem_2 g L F m c hc σ]
  refine artin_galois_eq_of_coeff_lem (m.smul c hc) ?_ matrix_linear_eq_lem_10524 σ
  simp [AbelianHeightsNs168.smul, hcf]

end Arithmetic2.AbelianHeights.Dual
