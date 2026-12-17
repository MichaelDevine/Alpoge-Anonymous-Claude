import Proofs.Scheme.SchemeRingHomSubgroupDefs

namespace AuxNs1944

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def AuxNs216 (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def AuxNs4256.AuxNs2701 (A : AuxNs4256 F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) : Prop :=
  ∀ ψ ∈ aux_sym_34 (Set.range i), AuxNs216 e 1 ψ → ∀ P : A.aux_sym_7939 i, P ^ N = 1 → AuxNs3684 ψ P P

end

def numberFieldRingHomAlgHomDef_25 : Prop :=
  ∀ (M : AuxStruct297) [NumberField M] (A : AuxNs4256 M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : aux_sym_4014 →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p → A.AuxNs2701 (algebraMap M aux_sym_4014) e N

end AuxNs1944
