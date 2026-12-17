module

public import Proofs.NumberField.NumberFieldLinearMapAlgHom
public import Proofs.Galois.GaloisNumberFieldTraceLe

@[expose] public section

namespace aux_sym_10207.AuxNs5906

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem finrank_complex_of_galois_lem [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsArtinEulerPolynomial ρ v (P v)) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (aux_sym_8200 : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) :
    algHomComplexDerivDef (complexDef_448 ρ) (Module.finrank ℂ ρ.invariants) f := by
  refine ⟨hf, fun s hs => ?_⟩
  have h2 := (aux_sym_8200 s hs).unique (AuxNs135.ideal_complex_of_galois_lem ρ P hP hs)
  have aux_sym_8036 : (s - 1) ^ Module.finrank ℂ ρ.invariants ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_)
    rw [h] at hs
    simp at hs
  rwa [div_eq_iff aux_sym_8036] at h2

end

end aux_sym_10207.AuxNs5906
