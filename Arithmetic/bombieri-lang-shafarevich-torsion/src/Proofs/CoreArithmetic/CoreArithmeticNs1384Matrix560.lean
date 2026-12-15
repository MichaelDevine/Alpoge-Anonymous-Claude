import Proofs.SchemesCurves.CoreArithmeticNs1384Algebraic2

namespace CoreArithmeticNs1384

open NumberField Module

abbrev matrixDef_560 := ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (SearchProcedure (Fin n → ℚ))

def IsComputableIffPred8 (Φ : matrixDef_560) : Prop := ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (SearchProcedure (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def IsCoreArithmeticExistsPred174 (Φ : matrixDef_560) : Prop := ∀ (K : Ground) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, CombinatoricsGraphNs914 β T → δ ≠ 0 →
  (∀ x ∈ Φ T (β.equivFun δ) b, (∃ A : AbelianVariety K, CoreArithmeticNs3336 (β.equivFun.symm ·) x A) ∧
    ∀ A : AbelianVariety K, CoreArithmeticNs3336 (β.equivFun.symm ·) x A → A.AbsStruct18 b δ ∧
      ∀ B : AbelianVariety K, CategoryTheory.Iso B.toGrp A.toGrp → CoreArithmeticNs3336 (β.equivFun.symm ·) x B) ∧
    ∀ A : AbelianVariety K, A.AbsStruct18 b δ → ∃! x, x ∈ Φ T (β.equivFun δ) b ∧ CoreArithmeticNs3336 (β.equivFun.symm ·) x A

end CoreArithmeticNs1384
