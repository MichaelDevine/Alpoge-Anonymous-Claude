import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open MvPolynomial

private lemma aeval_eq_of_ring_hom_lem {R S γ : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : γ → R)
    (P : MvPolynomial γ ℤ) : f (aeval x P) = aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aux_lem_8651 : mvpolyRingHomAevalDef_10 := by
  intro F _ 𝒢 γ c P hc
  let c' : γ → 𝒢.z.A := fun k => ⟨c k, hc k⟩
  have hsub : (aeval c' P : 𝒢.K) = aeval c P := by
    exact aeval_eq_of_ring_hom_lem 𝒢.z.A.subtype c' P
  have hmem : aeval c P ∈ 𝒢.z.A := hsub ▸ (aeval c' P).2
  refine ⟨hmem, ?_, fun K' _ j => aeval_eq_of_ring_hom_lem j c P⟩
  have aux_sym_1515 : ∀ y (h : y ∈ 𝒢.z.A), 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := fun y h => by
    simp [aux_sym_5167.V.AuxStruct13.val, h]
  have hcomp : 𝒢.z.val ∘ c = 𝒢.z.φ ∘ c' := funext fun k => aux_sym_1515 (c k) (hc k)
  rw [hcomp, aux_sym_1515 _ hmem, ← aeval_eq_of_ring_hom_lem 𝒢.z.φ c' P]
  congr 1
  exact Subtype.ext hsub.symm

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
