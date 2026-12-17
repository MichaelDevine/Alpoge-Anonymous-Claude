import Proofs.NumberField.NumberFieldMvpolyCoeff

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

def wittRingHomAlgHomDef_4 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    AuxStruct4 K (fun _ : ι × Fin d => n) →ₐ[K] AuxStruct4 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c q.2 a) * aux_sym_3790 p
        (fun _ : ι × Fin d => n) K (q.1, a))

end aux_sym_5167
