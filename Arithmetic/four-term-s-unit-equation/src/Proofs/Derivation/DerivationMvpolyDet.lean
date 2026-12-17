module
public import Proofs.Derivation.DerivationMvpolyMatrixMem

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs32

def derivationMvpolyDetDef_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j : {i // i ∉ T}, D k (ρ j) = if k = j then (mvpolyMatrixFinsetDef_7 T ρ).det else 0

def auxDef_9479 : Prop := mvpolyDetFinsetDef → derivationMvpolyDetDef_2 → AuxNs905 →
  mvpolyFinsetCoeffDef_2 → AuxNs2955 → mvpolyDef_202

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
