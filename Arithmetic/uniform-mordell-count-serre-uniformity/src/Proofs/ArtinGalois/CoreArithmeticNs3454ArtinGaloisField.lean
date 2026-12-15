module
public import Proofs.WittSubspace.CurvesDefsBase

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open NumberField Module Polynomial IntermediateField Arithmetic2.V AbcStatement Corollaries.Curves

def ArtinGaloisFieldNs8 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  IsModel G t y → ∀ (Γ : Finset K) (h_step_hyp_45954 : Finset k), ∃ (Γ₀ : Finset k) (B : k[X]), h_step_hyp_45954 ⊆ Γ₀ ∧ B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (suppCoeffSumDef_12 z₀ B).eval t' ≠ 0 → ∃ z : CoreArithmeticNs62 K F, IsTendstoExistsPred6 z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y'

def ArtinGaloisValNs : Prop := ArtinGaloisFieldNs8 → CoreArithmeticNs24

def MatrixLinearPointNs2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : CombinatoricsGraphNs10 k K), IsModel G t y → 𝓑.t = t → ∃ (Γ : Finset k) (Γ' : Finset K),
    ∀ (F : Type) [Field F] [CharZero F] (z : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z Γ → ∀ (K' : Type) [Field K'] [Algebra F K']
      (t' y' : K'), IsModel (spec z G) t' y' → ∀ w : CoreArithmeticNs62 K K', IsTendstoExistsPred6 w Γ' →
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) →
        w.val t = t' → w.val y = y' →
          ∃ (h_step_hyp_29208 : CombinatoricsGraphNs10 F K') (e : 𝓑.WittSubspaceNs16 ≃ h_step_hyp_29208.WittSubspaceNs16), h_step_hyp_29208.t = t' ∧ ∀ a, w.val (𝓑.s a) = h_step_hyp_29208.s (e a)

def ArtinGaloisStruct270 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : CombinatoricsGraphNs10 k K), MatrixLinearNs232 k K → IsModel G t y → 𝓑.t = t → 𝓑.Smooth2 → ∀ Γ'' : Finset K,
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z Γ → ∀ (K' : Type) [Field K']
      [Algebra F K'] (t' y' : K'), IsModel (spec z G) t' y' → ∃ w : CoreArithmeticNs62 K K', IsTendstoExistsPred6 w Γ'' ∧
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) ∧
        w.val t = t' ∧ w.val y = y' ∧ ∀ a, LinearRecurrenceNs F t' (w.val (𝓑.s a))

def SchemesCurvesNs214 : Prop := CombinatoricsGraphNs30 → CoreArithmeticNs24 → ArtinGaloisStruct270

def CoreArithmeticNs3192 : Prop := MatrixLinearPointNs2 → SchemesCurvesNs214 → IsWittSubspaceEqPred430

end Arithmetic2.CoreArithmeticNs3454
