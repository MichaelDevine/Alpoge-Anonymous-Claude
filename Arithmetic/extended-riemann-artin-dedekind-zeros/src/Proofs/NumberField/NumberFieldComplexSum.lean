module

public import Proofs.Galois.GaloisNumberFieldPlace33
public import Proofs.Finrank.FinrankSubgroupComplex
public import Proofs.NumberField.NumberFieldPlaceIdeal15
public import Proofs.Galois.GaloisNumberFieldPlace34
public import Proofs.Calculus.PrimeComplexDeriv3
public import Proofs.NumberField.NumberFieldComplexDeriv3

@[expose] public section

namespace aux_sym_10207

open NumberField IsDedekindDomain

noncomputable section

open scoped Classical in
def complexDef_449 {H : Type*} [Group H] (ψ : H →* ℂˣ) : ℕ :=
  if ψ = 1 then 1 else 0

def complexSumDef_23 {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∀ θ : G → ℂ, complexSumDef_73 θ → 0 ≤ (∑ g, θ g * χ g).re

end

end aux_sym_10207
