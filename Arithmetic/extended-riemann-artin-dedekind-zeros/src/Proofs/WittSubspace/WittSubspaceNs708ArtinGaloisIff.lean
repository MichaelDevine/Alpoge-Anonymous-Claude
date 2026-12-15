import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart6

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640.WittSubspaceNs708

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem artin_galois_iff_of_ideal_coeff_lem (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ g : Kˣ →* Multiplicative ℤ, g.ker ≤ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p 0 := by
  obtain ⟨φ, -, det_exists_lem_30, -⟩ := ArtinGaloisNs1706.WittSubspaceNs1036.Local2.ArtinGaloisNs2988.artin_galois_prop_of_ideal_surj_lem (K := K) (M := K) 1 p hp
    (Equiv.refl _) (fun Q => by ext x; simp [Ideal.mem_comap])
  have hsub : ∀ Q : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}, Q.1 = p := by
    intro Q
    have h := Q.2.2
    simpa [Ideal.under] using h
  let CoreArithmeticNs3418 : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    ⟨p, hp, by simp [Ideal.under]⟩
  refine ⟨(Pi.evalMonoidHom (fun _ => Multiplicative ℤ) CoreArithmeticNs3418).comp φ, ?_⟩
  intro x hx
  have hQ : ∀ Q, Q = CoreArithmeticNs3418 := fun Q => Subtype.ext (hsub Q)
  have h1 : φ x = 1 := by
    funext Q
    rw [hQ Q]
    exact MonoidHom.mem_ker.mp hx
  exact (det_exists_lem_30 x).1 h1 CoreArithmeticNs3418

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640.WittSubspaceNs708
