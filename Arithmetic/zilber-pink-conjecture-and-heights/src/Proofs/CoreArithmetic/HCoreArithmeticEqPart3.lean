import Proofs.MatrixLinear.MatrixLinearNs1846NormSum14
import Proofs.CoreArithmetic.AbCoreArithmeticNs3762

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.Ab.H
export PureShimura.MatrixLinearNs1846 (CombinatoricsGraphNs186 CoreArithmeticNs86 FinrankSubmoduleAbsStruct2 CombinatoricsGraphNs12 CoreArithmeticNs3798 MvpolyPolyStruct108 IsDetExistsPred2 IsSubmoduleExistsPred60 CardStruct2 IsSubmoduleLogAbsExistsPred coreArithmeticDef_2398 MatrixLinearNs70 PolynomialRingsNs852 IsMatrixLinearExistsPred276 IsValExistsPred110 IsMatrixLinearLtPred50 IsMatrixLinearExistsPred270 ConvexMeasureNs1988 IsArtinGaloisExistsPred38 IsDetAbsExistsPred2 IsMatrixLinearExistsPred560 IsLinIndepExistsPred22)
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 ConvexMeasureNs412)
open NormedSpace (exp)
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem core_arithmetic_eq_lem_6486 (h : CoreArithmeticNs86 β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : CoreArithmeticNs86 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact MatrixLinearNs1846.P.mono (MatrixLinearNs1846.P.pow (a j) k) l⟩
theorem core_arithmetic_eq_lem_17718 (h : CoreArithmeticNs86 β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : CoreArithmeticNs86 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact MatrixLinearNs1846.P.mono (a i) l⟩
end
variable {D H : PolynomialRingsNs280} {l l' : CoreArithmeticNs1920 D.n ℚ} {y z : IsPolynomialRingsEqPred490 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : matrixLinearDef_768 D.n}
  {t : CoreArithmeticNs1920 D.n ℚ} {B B' : ℕ}

end PureShimura.MatrixLinearNs1676.Ab.H
