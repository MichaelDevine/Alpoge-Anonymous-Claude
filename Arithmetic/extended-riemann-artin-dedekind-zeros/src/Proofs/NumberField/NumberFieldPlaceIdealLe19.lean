import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldSubmodule3

namespace AuxNs288.AuxNs3937.AuxNs1215.AuxNs4151

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem of_ideal_lem_103 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ g : Kˣ →* Multiplicative ℤ, g.ker ≤ AuxNs3766.AuxNs5869.idealSubgroupDef K p 0 := by
  obtain ⟨φ, -, aux_sym_5181, -⟩ := AuxNs3766.AuxNs5869.aux_sym_141.AuxNs6527.ideal_iff_of_comap_lem (K := K) (M := K) 1 p hp
    (Equiv.refl _) (fun Q => by ext x; simp [Ideal.mem_comap])
  have hsub : ∀ Q : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}, Q.1 = p := by
    intro Q
    have h := Q.2.2
    simpa [Ideal.under] using h
  let aux_sym_9284 : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    ⟨p, hp, by simp [Ideal.under]⟩
  refine ⟨(Pi.evalMonoidHom (fun _ => Multiplicative ℤ) aux_sym_9284).comp φ, ?_⟩
  intro x hx
  have hQ : ∀ Q, Q = aux_sym_9284 := fun Q => Subtype.ext (hsub Q)
  have h1 : φ x = 1 := by
    funext Q
    rw [hQ Q]
    exact MonoidHom.mem_ker.mp hx
  exact (aux_sym_5181 x).1 h1 aux_sym_9284

end

end AuxNs288.AuxNs3937.AuxNs1215.AuxNs4151
