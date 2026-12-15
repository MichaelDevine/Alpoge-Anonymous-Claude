module
public import Proofs.AbelianHeights.LangLogHeightFinrank

@[expose] public section

namespace Arithmetic2.V.Bounded2.ExplicitInequalities

open AbcStatement NumberField Height Module Arithmetic2.V.EffectiveForm

def coreArithmeticDef_2198 (d b : ℕ) : ℕ := 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d

def coreArithmeticDef_2678 (G : ℕ → ℕ) : ℕ → ℕ := jump (jump^[3] G)

def coreArithmeticDef_172 (G : ℕ → ℕ) : ℕ → ℕ := (coreArithmeticDef_2678 G)^[99]

def coreArithmeticDef_562 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := d * (E g * B + E (g + d) * (1 + Δ))

def coreArithmeticDef_452 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := (coreArithmeticDef_2198 d (coreArithmeticDef_562 E g d Δ B) + 1) ^ (g + 1)

def coreArithmeticDef_1668 (G : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := coreArithmeticDef_452 (coreArithmeticDef_172 G) g d Δ B

def IsDiscrFinrankAbsLePred (E : ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m 0 f),
    IsWittSubspaceLePred70 g P T → IsWittSubspaceLePred178 g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) → ∀ (d Δ B : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      |(discr F : ℝ)| ≤ Δ →
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (E g) (y ∘ T) ∧ P.IsPrimeSpectrumIdealNormIdealLtPred4 y ≤ B}.Finite ∧
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (E g) (y ∘ T) ∧ P.IsPrimeSpectrumIdealNormIdealLtPred4 y ≤ B}.ncard ≤
        K g d Δ B

end Arithmetic2.V.Bounded2.ExplicitInequalities
