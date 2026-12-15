module
public import Proofs.ArtinGalois.CurvesCardStruct24
public import Proofs.CoreArithmetic.CurvesSumStruct122

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

def CombinatoricsGraphValuesNs2 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K),
    Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          (∀ j b (k : ℕ), w (value_2 (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) ∧ (∀ j, w (value_2 (q j) 𝓑.t) ≤ 1) ∧
          (∀ j, ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, w (((e : ℕ) : F) - value_2 (q j) 𝓑.t)⁻¹ ≤ 1) ∧
          w ((Matrix.of fun j b => value_2 (q j) (𝓑.s b)).det)⁻¹ ≤ 1

def CardStruct144 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty))
  (z : CoreArithmeticNs62 P.L F) (w : AbsoluteValue F ℝ) (L : ℕ), (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q →
    ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) → IsNonarchimedean w → w (L.factorial : F) = 1 →
    (∀ j b (k : ℕ), w (value_2 (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) → (∀ j, w (value_2 (q j) 𝓑.t) ≤ 1) →
    (∀ j, ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, w (((e : ℕ) : F) - value_2 (q j) 𝓑.t)⁻¹ ≤ 1) →
    w ((Matrix.of fun j b => value_2 (q j) (𝓑.s b)).det)⁻¹ ≤ 1 →
      ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ (D : ℕ) β, 4 * D ≤ L →
        w ((absZmodDef_42 z (mvpolyPolyDef_744 P e D)).coeff β) ≤ 1

def IsCoreArithmeticEqPred1902 : Prop :=
  SchemesCurvesNs258 → SumStruct122 → ∀ G G' : ℕ → ℕ, Lift G G' → IsConvexMeasureExistsPred98 G → CombinatoricsGraphValuesNs2 G'

def IsCoreArithmeticEqPred216 : Prop :=
  IsCoreArithmeticEqPred1568 → IsCoreArithmeticEqPred1902 → CardStruct144 → IsArtinGaloisEqPred42

end Corollaries.Curves
