import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def aux_sym_857 (hr : galoisNumberFieldPlaceDef) (ψ : Gal(L/K) →* ℂˣ) : aux_sym_851 K :=
  (hr K L ψ).choose

variable (K L) in
def aux_decl_572 : Finset (Gal(L/K) →* ℂˣ) :=
  (Set.finite_univ : (Set.univ : Set (Gal(L/K) →* ℂˣ)).Finite).toFinset

def complex_sum_aux_2 (hr : galoisNumberFieldPlaceDef) (σ : Gal(L/K)) (n : ℕ) : ℂ :=
  ∑ ψ ∈ aux_decl_572 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (aux_sym_857 hr ψ).aux_sym_184 n

open scoped Classical in
def idealLogFinsetDef_2 (σ : Gal(L/K)) (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ then
      Real.log (Ideal.absNorm v.asIdeal) else 0

def idealDef_27 (σ : Gal(L/K)) (n : ℕ) : ℕ :=
  {v ∈ galoisNumberFieldIdealDef σ | Ideal.absNorm v.asIdeal = n}.ncard

end

end AuxNs4586
end AuxNs288
