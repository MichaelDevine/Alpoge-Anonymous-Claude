module
public import Proofs.General.AuxLemmas259
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq3
public import Proofs.Measure.MeasureMvpolyPolyNeZero
public import Proofs.Measure.MeasurableMeasureMvpolyEqZero
public import Proofs.Measure.MeasureIntegralRingHom
public import Proofs.General.SubalgebraCoeff
public import Proofs.IntermediateField.IntermediateFieldSubalgebraCoeff

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Module

namespace AuxNs2346

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem eq_of_ring_hom_complex_lem_7 (m : AuxNs1953 L F g) {φ : F} {x : Fin g → F} (hφ : (m.coeff : F) = φ)
    (hx : ∀ j, (m.coord j : F) = x j) (σ : L →+* ℂ) : ringHomComplexEnnrealDef σ φ x = m.integralRingHomAlgHomDef σ := by
  have hR := aux_lem_18462 aux_lem_6035
  have key : ∀ m' : AuxNs1953 L F g, (m'.coeff : F) = φ → (∀ j, (m'.coord j : F) = x j) →
      m'.integralRingHomAlgHomDef σ = m.integralRingHomAlgHomDef σ := by
    intro m' h₁ h₂
    obtain ⟨n, n', hmn, hc₁, h_step_38976, h_step_49730, hc₂, h_step_19779, heq⟩ := aux_lem_8815 g L F m m'
    rw [hR g L F m n hmn hc₁ h_step_38976 σ, hR g L F m' n' h_step_49730 hc₂ h_step_19779 σ]
    refine (hR g L F n n' heq.le (fun j => ?_) ?_ σ).symm
    · rw [← hc₁ j, ← hc₂ j, hx j, h₂ j]
    · rw [← h_step_38976, ← h_step_19779, hφ, h₁]
  unfold ringHomComplexEnnrealDef
  refine le_antisymm (iInf₂_le m ⟨hφ, hx⟩) (le_iInf₂ fun m' h => (key m' h.1 h.2).ge)

theorem aux_lem_18064 (m : AuxNs1953 L F g) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))) F := by
  set E := IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))
  haveI : Algebra.IsAlgebraic E F := m.isTranscendenceBasis.isAlgebraic_field
  obtain ⟨S, hS⟩ := m.fld_143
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

theorem finset_eq_lem_161 {x : Fin g → F} (hx : AuxNs146 L x) :
    ∃ S : Finset F, IntermediateField.adjoin L (S : Set F) = ⊤ := by
  classical
  set E := IntermediateField.adjoin L (Set.range x)
  haveI : FiniteDimensional E F := hx.2
  let b := Module.finBasis E F
  refine ⟨Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F), ?_⟩
  rw [eq_top_iff]
  intro f _
  set A := IntermediateField.adjoin L ((Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F) : Finset F) : Set F)
  have h_step_7257 : ∀ e : E, (e : F) ∈ A := fun e =>
    IntermediateField.adjoin.mono L (Set.range x) _ (fun y ⟨j, hj⟩ => by simp [← hj]) e.2
  have h_step_11398 : ∀ i, (b i : F) ∈ A := fun i => IntermediateField.subset_adjoin L _ (by simp)
  rw [← b.sum_repr f]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (h_step_7257 _) (h_step_11398 i)

end AuxNs2346

open AuxNs2346 in
public theorem aux_lem_29031 : auxDef_10755 := by
  intro L F _ _ _ g
  refine ⟨fun m => ⟨⟨m.isTranscendenceBasis.1, aux_lem_18064 m⟩,
    fun σ => eq_of_ring_hom_complex_lem_7 m rfl (fun _ => rfl) σ⟩, fun φ x hx hφ => ?_⟩
  obtain ⟨S, hS⟩ := finset_eq_lem_161 hx
  obtain ⟨m, aux_sym_8282, hcf⟩ := aux_lem_33284 L F g S hS x φ
    (AuxNs1400.aux_lem_14336 hx) hφ
  refine ⟨⟨m, hcf, aux_sym_8282⟩, fun σ c hc => ?_⟩
  rw [eq_of_ring_hom_complex_lem_7 m hcf aux_sym_8282 σ, ← aux_lem_11800 g L F m c hc σ]
  refine eq_of_ring_hom_complex_lem_7 (m.smul c hc) ?_ aux_sym_8282 σ
  simp [AuxNs1953.smul, hcf]

end aux_sym_5167.aux_sym_6953.Dual
