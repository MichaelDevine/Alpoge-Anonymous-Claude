import Proofs.CoreArithmetic.CoreArithmeticUnitPart40
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix124
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic640

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ}

def matrixDef_804 (t : Option (matrixDef_580 g)) (x : Fin g → ℝ) : ℂ := t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def matrixMatrixDef_232 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (t : Option (matrixDef_580 g)) : ℂ :=
  matrixMatrixDef_18 Ω a (matrixDef_804 t)

noncomputable def detMatrixDef_2 (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (matrixDef_580 g) → V (Fin g)) : ℂ :=
  (of fun s t => matrixMatrixDef_232 Ω (A s) t).det

noncomputable def coreArithmeticDef_2526 (b : MatrixLinearNs1568 (Fin g) M) : ℂ := ex (artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).1 ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2)

@[ext] structure CoreArithmeticNs160 (g M : ℕ) where
  map : MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M
  phase : MatrixLinearNs1568 (Fin g) M → ℂ
  surjective : Function.Surjective map
  combinatorics_graph_eq_lem_258 : ∀ b, phase b ^ (4 * M ^ 2) = 1
  IsAbsExistsPred210 : ∀ χ, PolynomialRingsNs452 χ → PolynomialRingsNs452 (map ∘ χ)

namespace CoreArithmeticNs160

variable (s : CoreArithmeticNs160 g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : MatrixLinearNs1568 (Fin g) M) : ℂ :=
  s.phase b * matrixDef_668 M Ω (s.map b)

noncomputable def sum_eq_lem_32 (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * matrixDetMatrixDef_8 M Ω (s.map ∘ f)) ^ 4

def CoreArithmeticNs3616 (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ matrixDef_668 M Ω = c • s.null W ∧
  (fun f => matrixDetMatrixDef_8 M Ω f ^ 4) = c ^ (4 * abelianHeightsDef_282 g) • s.sum_eq_lem_32 W

def CoreArithmeticNs44 : Prop := (∀ Ω, MatrixLinearNs1282 Ω → ∃ W, MatrixLinearNs1282 W ∧ s.CoreArithmeticNs3616 Ω W) ∧ ∀ W, MatrixLinearNs1282 W → ∃ Ω, MatrixLinearNs1282 Ω ∧ s.CoreArithmeticNs3616 Ω W

end CoreArithmeticNs160

end CoreArithmeticNs2522
