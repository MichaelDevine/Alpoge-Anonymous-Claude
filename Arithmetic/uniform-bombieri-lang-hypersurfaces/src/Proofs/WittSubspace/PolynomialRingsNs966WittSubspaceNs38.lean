import Proofs.ArtinGalois.MilnorWoodInjStruct
import Proofs.WittSubspace.CurvesInjAbsStruct6
import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

noncomputable section

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open MatrixLinearNs110

def WittSubspaceNs38 (P : ℕ → ℕ → ℝ → ℝ → Prop) (G : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → P d g (1 / (g + 1)) (G g)

def IsWittSubspaceEqPred142 (P Q : ℕ → ℕ → ℝ → ℝ → Prop) : Prop := ∀ G G', Lift G G' → WittSubspaceNs38 P G → WittSubspaceNs38 Q G'

def convexMeasureDef_696 (d : ℕ) : ℝ := 2 ^ (d + 2) ^ 3

def IsFinPlaceDiscrNatDegNeZeroPred (d : ℕ) (ε B : ℝ) : Prop := ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    IsProdEqPred16 f α → w (q : K) ≤ core_arithmetic_eq_lem_70 w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def IsCoreArithmeticLePred398 : Prop := ∀ (d : ℕ) (f : ℤ[X]), f ≠ 0 → f.natDegree = d →
  |(f.discr : ℝ)| ≤ convexMeasureDef_696 d * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ convexMeasureDef_696 d * size f) ∧
    (∀ α : Fin d → ℂ, IsProdEqPred16 f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ convexMeasureDef_696 d * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ convexMeasureDef_696 d * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def IsNormProdExistsPred : Prop := ∀ d : ℕ, 2 ≤ d → ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ convexMeasureDef_696 d * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def IsMvpolyPolyDiscrExistsPred10 : Prop := ∀ (d : ℕ) (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ convexMeasureDef_696 d * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def IsWittSubspaceEqPred440 : Prop := IsWittSubspaceEqPred142 DiscrFinrankLogStruct36 DiscrFinrankLogStruct18
def IsWittSubspaceEqPred910 : Prop := IsWittSubspaceEqPred142 DiscrFinrankLogStruct36 fun d _ => IsInjAbsProdLePred d
def IsWittSubspaceEqPred770 : Prop := IsWittSubspaceEqPred142 DiscrFinrankLogStruct18 fun d _ => IsFinPlaceDiscrNatDegNeZeroPred d
def IsWittSubspaceEqPred146 : Prop := IsWittSubspaceEqPred142 (fun d _ => IsFinPlaceDiscrNatDegNeZeroPred d) fun d _ => IsDiscrNatDegNormNeZeroPred4 d
def IsWittSubspaceEqPred1480 : Prop := IsWittSubspaceEqPred142 (fun d _ => IsDiscrNatDegNormNeZeroPred4 d) fun d _ => IsDiscrNatDegNormNeZeroPred2 d
def IsWittSubspaceEqPred130 : Prop := IsCoreArithmeticLePred398 → IsWittSubspaceEqPred142 (fun d _ => IsDiscrNatDegNormNeZeroPred4 d) fun d _ ε B => IsDiscrNatDegNormNeZeroPred d ε B⁻¹
def IsWittSubspaceLePred120 : Prop := IsCoreArithmeticLePred398 → IsNormProdExistsPred →
  IsWittSubspaceEqPred142 (fun d _ => IsDiscrNatDegNormNeZeroPred4 d) fun d _ ε B => 3 ≤ d → IsMvpolyPolyDiscrNeZeroPred2 d ε B
def IsWittSubspaceLePred110 : Prop := IsCoreArithmeticLePred398 → IsMvpolyPolyDiscrExistsPred10 →
  IsWittSubspaceEqPred142 (fun d _ ε B => 3 ≤ d → IsMvpolyPolyDiscrNeZeroPred2 d ε B) fun d _ ε B => 3 ≤ d → IsMvpolyPolyCoprimeNeZeroPred d ε B
def IsWittSubspaceLtPred62 : Prop := Curves.InjAbsStruct6 → Curves.FinrankInjAbsStruct →
  IsWittSubspaceEqPred142 DiscrFinrankLogStruct18 fun d r ε B => ∀ m, m ∣ d → d < m * (d - 2) → DiscrFinrankLogStruct20 d m r ε B
def IsWittSubspaceLePred168 : Prop :=
  IsWittSubspaceEqPred142 (fun d _ ε B => 3 ≤ d → IsMvpolyPolyCoprimeNeZeroPred d ε B) fun d _ ε B => 3 ≤ d → ∀ m, 0 < m → IsMvpolyPolyCoprimeNeZeroPred2 d m ε B

end Arithmetic2.MilnorWood.PolynomialRingsNs966
