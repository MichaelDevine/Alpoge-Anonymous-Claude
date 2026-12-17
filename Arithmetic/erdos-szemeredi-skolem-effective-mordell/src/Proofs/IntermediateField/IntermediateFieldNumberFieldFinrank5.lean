module
public import Proofs.Scheme.SchemeIntermediateFieldNumberField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886
open NumberField IsDedekindDomain Module

def finrankDef_32 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  numberFieldFinrankDef_82 C fun K _ _ _ m H => m.ringHomComplexLogDef ≤ ((finrank ℚ K * H : ℝ) : EReal)

def AuxNs5070 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AuxNs6036 K)
  (S : Finset (HeightOneSpectrum (𝓞 K))) (m : AuxNs1953 K A.auxDef_212 A.dim), A.dim = g ∧
    A.matrixRingHomComplexDef_12 ∧ (∀ w ∉ S, A.algHomDef_122 w) ∧ m.AuxNs315 ∧
    ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L), ∃ (A' : AuxNs6036 L)
      (ψ : A.auxDef_212 →+* A'.auxDef_212), IsCompositumInternal a (algebraMap K _) (algebraMap L _) ψ

end aux_sym_5167.aux_sym_6953.AuxNs4886
