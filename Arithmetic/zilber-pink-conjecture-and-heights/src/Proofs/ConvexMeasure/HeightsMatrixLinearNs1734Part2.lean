module
public import Proofs.ConvexMeasure.HeightsMatrixLinear14
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs964Part2
public import Proofs.ConvexMeasure.HeightsArtinGalois1548Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

abbrev MatrixLinearNs1734 : Type := ℕ → S.A.M.Sub Unit

theorem ConvexMeasureStruct94 :
    ∃ (N : Type) (_ : CoreArithmeticExtendNs4 N), Nonempty (CoreArithmeticExtendNs4.TensorLiouvilleNs12 R.U (fun _ => S.A.M.Sub Unit) N) := by
  obtain ⟨N, ⟨U⟩⟩ := ConvexMeasureNs826.ConvexMeasureStruct94 R.U (fun _ => S.A.M) _ fun _ => le_rfl
  exact ⟨_, inferInstance, ⟨U.tensorLiouvilleDef_124 Unit⟩⟩

def ConvexMeasureStruct42 : Type := S.ConvexMeasureStruct94.choose

instance : CoreArithmeticExtendNs4 S.ConvexMeasureStruct42 := S.ConvexMeasureStruct94.choose_spec.choose

def IrredStruct2 : CoreArithmeticExtendNs4.TensorLiouvilleNs12 R.U (fun _ => S.A.M.Sub Unit) S.ConvexMeasureStruct42 :=
  S.ConvexMeasureStruct94.choose_spec.choose_spec.some

abbrev IsSubmoduleIffPred : LatticeHom S.MatrixLinearNs1734 S.ConvexMeasureStruct42 := S.IrredStruct2.cls

theorem convex_measure_eq_lem_4752 (T T' : S.MatrixLinearNs1734) : S.IsSubmoduleIffPred (T ⊔ T') = S.IsSubmoduleIffPred T ⊔ S.IsSubmoduleIffPred T' :=
  map_sup _ _ _

theorem convex_measure_eq_lem_2728 (T T' : S.MatrixLinearNs1734) : S.IsSubmoduleIffPred (T ⊓ T') = S.IsSubmoduleIffPred T ⊓ S.IsSubmoduleIffPred T' :=
  map_inf _ _ _

def core_arithmetic_eq_zero_lem_8 (T : S.ConvexMeasureStruct42) : S.MatrixLinearNs1734 := (S.IrredStruct2.surj T).choose

theorem convex_measure_eq_lem_5514 (T : S.ConvexMeasureStruct42) : S.IsSubmoduleIffPred (S.core_arithmetic_eq_zero_lem_8 T) = T :=
  (S.IrredStruct2.surj T).choose_spec

def matrix_linear_eq_lem_11786 (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def IsCoreArithmeticEqPred10 (x : S.X) : FilteredRingGrading S.ConvexMeasureStruct42 := S.IrredStruct2.convexMeasureDef_2 (S.matrix_linear_eq_lem_11786 (S.rep x))

structure WittSubspaceNs282 (T : S.MatrixLinearNs1734) : Prop where
  word : ∀ i, S.A.ConvexMeasureNs104 (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def convexMeasureDef_852 (T : S.MatrixLinearNs1734) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • FilteredRingGrading.propIndicator (T i)).convex_measure_eq_lem_126 (-(⌊(S.lam i : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (T i)⌋ : ℤ))

open Classical in
def core_arithmetic_eq_lem_154 (T : S.MatrixLinearNs1734) : S.X := if h : ∃ x : S.X, S.CoreArithmeticNs42 (S.convexMeasureDef_852 T) x.1 then h.choose else 0

def matrix_linear_le_lem_12 (T : S.MatrixLinearNs1734) : ℝ := tendstoDef_26 R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : ConvexMeasureNs2052) : CoreArithmeticNs226 := .inf (u₀ R)

def convexMeasureDef_440 (x z : S.X) : ℝ := S.matrixLinearDef_14.convexMeasureDef_398 (P₀ R) x (S.matrixLinearDef_14.ν (P₀ R) z)

def ArtinGaloisNs2456 (z : S.X) (T : S.MatrixLinearNs1734) : ℝ := S.matrix_linear_le_lem_12 T + S.convexMeasureDef_440 (S.core_arithmetic_eq_lem_154 T) z

def CoreArithmeticNs236 (z : S.X) (T : S.MatrixLinearNs1734) : Prop := S.WittSubspaceNs282 T ∧ S.ArtinGaloisNs2456 z T = 0

def logPrimeSumDef (T T' : S.MatrixLinearNs1734) : ℝ :=
  tendstoDef_26 R.U fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ (T i) (T' i)) / (S.lam i * R.J i)

def logSumDef_22 (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.IsPolynomialRingsExistsPred102 ℓ U)
      ((S.A.pl ℓ).T.coreArithmeticDef_804 (φ * m.factorization ℓ) (S.A.IsPolynomialRingsExistsPred102 ℓ U'))).toReal

def mvpolyPolySuppDef (u : ℕ → ℕ) (g : ℝ) (T T' : S.MatrixLinearNs1734) : ℝ :=
  tendstoDef_26 R.U fun i => S.logSumDef_22 (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev MatrixLinearNs812 : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure ConvexMeasureNs1036 (T : S.MatrixLinearNs1734) (V : S.MatrixLinearNs812) : Prop where
  tm : S.WittSubspaceNs282 T
  sum_ne_zero_of_abs_lem : Tendsto (fun p : ℕ × Nat.Primes => ConvexMeasureNs2062.convexMeasureDef_34 (S.A.red p.2 (T p.1)) (V p))
    R.primeDef_32 (𝓝 0)

end ConvexMeasureNs30

def IsConvexMeasureLePred70 {L : Type*} [CoreArithmeticExtendNs4 L] (y y' : FilteredRingGrading L) : Prop :=
  ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end PlacedTensorLiouville.Heights
