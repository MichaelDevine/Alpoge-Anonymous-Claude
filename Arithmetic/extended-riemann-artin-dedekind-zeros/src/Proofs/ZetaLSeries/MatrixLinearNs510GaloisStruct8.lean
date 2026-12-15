module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038

@[expose] public section

namespace AnalyticZeroFree.MatrixLinearNs510

open NumberField Polynomial

def GaloisStruct8 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    ConvexMeasureNs632 (idealDiscrPrimeDef L) (primeAbsDef_8 L) δ

instance h_step_hyp_4636 (N : ℕ) [NeZero N] :
    IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := by
  have h : @IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) _ _ (CyclotomicField.algebra N ℚ) :=
    inferInstance
  convert h
  exact Subsingleton.elim _ _

instance h_step_hyp_3550 (N : ℕ) [NeZero N] : IsGalois ℚ (CyclotomicField N ℚ) :=
  IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)

instance h_step_hyp_23334 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

noncomputable def zetaLseriesDef_10 (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) : ℂ :=
  χ ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N)

end AnalyticZeroFree.MatrixLinearNs510
