module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank
public import Proofs.Weierstrass.WeierstrassCoprimeLog

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

def auxDef_6633 (C : ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (3 * C (4 * n + 5) + 14) * (12 * n + 18) ^ 2

def auxDef_8172 : Prop :=
  ∀ C : ℕ → ℕ, weierstrassLogDef_10 C → ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (auxDef_6633 C n)

def computableDef_63 : Prop := ∀ C : ℕ → ℕ, Computable C → Computable (auxDef_6633 C)

def weierstrassComplexNormDef : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    curveArea_2 W ≤ 1152 * π * auxDef_564 W ^ (-(1 / 6 : ℝ)) * (1 + log (auxDef_564 W / ‖W.Δ‖))

def weierstrassCoprimeLogDef_2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimalInternal W ∧
      aux_sym_5228 W ≤ 4 * aux_sym_9553 (a * b * c) ∧
      log c ≤ (2 + η) * faltingsHeightIntInternal W + (log 8 / 6 + (2 + η) *
        (1 / 2 * log (1152 * π) + η / (6 * (2 + η)) / 2 - 1 / 2 -
          1 / 2 * log (η / (6 * (2 + η)))))

def auxDef_3498 : Prop := weierstrassCoprimeDef → weierstrassComplexDef → weierstrassComplexNormDef → weierstrassCoprimeLogDef_2

def auxDef_10062 : Prop := weierstrassCoprimeLogDef_2 → auxDef_8172

end AuxNs3019
