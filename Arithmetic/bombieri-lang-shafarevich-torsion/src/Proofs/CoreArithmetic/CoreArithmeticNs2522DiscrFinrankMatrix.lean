import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixLinearNs726
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs3030

namespace CoreArithmeticNs2522

open Matrix SchemesCurvesGaloisNs4 NumberField

def IsDiscrFinrankMatrixLePred (b n : ℕ) (P : ∀ {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e g}, SchemesCurvesNs684 A e g → Prop) : Prop :=
  ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) (g : ℕ) (F : SchemesCurvesNs684 A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 A w) → P F

def CombinatoricsGraphNs90 {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop := CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ matrixMatrixDef_12 Ω) ∧ ∀ z ∈ matrixMatrixDef_12 Ω, k • N *ᵥ z ∈ Λ

def IsMatrixComputableExistsPred : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → MatrixLinearNs2824 Λ W → MatrixLinearNs2484 (matrixMatrixDef_136 W) j →
  CoreArithmeticNs2872 j (-J (Fin h) ℤ) t → CombinatoricsGraphNs90 Λ Ω t.factorial → CoreArithmeticNs3030 Ω W (H t).factorial

variable (β : ℕ → ℕ)

def CoreArithmeticNs1858 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IsDiscrFinrankLePred (β n) n fun {g} Λ =>
  ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
    MatrixLinearNs2824 Λ Ω ∧ AbelianHeightsNs294 (H n) Ω ∧ MatrixLinearNs2484 (matrixMatrixDef_136 Ω) j ∧ CoreArithmeticNs2872 j (-J _ ℤ) (H n)

def IsComputableExistsPred202 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, IsDiscrFinrankLePred (β n) n fun Λ =>
  ∀ Ω, CombinatoricsGraphNs90 Λ Ω k.factorial → AbelianHeightsNs294 (H n k) Ω

def IsComputableExistsPred172 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IsDiscrFinrankMatrixLePred (β n) n fun F =>
  CoreArithmeticNs522 F.complex (H n).factorial ∧ ∃ E, MatrixLinearNs780 F.complex E (H n).factorial

def IsComputableExistsPred26 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IsDiscrFinrankMatrixLePred (β n) n fun F =>
  ∀ χ, MatrixLinearNs316 χ → ∃ E, MatrixLinearNs780 F.complex E (H n).factorial ∧ ∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E

def IsMatrixComputableCardExistsPred6 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ ∀ n k,
  ∃ S : ∀ g, Finset (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ × Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ), (∀ g, (S g).card ≤ B n k) ∧
    IsDiscrFinrankMatrixLePred (β n) n fun {_ _ _ g} F => ∀ E, MatrixLinearNs780 F.complex E k.factorial →
      ∃ x ∈ S g, ∃ a, IsUnit a ∧ CombinatoricsGraphNs14 F.complex x.1 a ∧ aᵀ * x.2 * a = E

def IsComputableExistsPred220 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ β n, CoreArithmeticNs2442 g (min (β n) n) n (B n)

end CoreArithmeticNs2522
