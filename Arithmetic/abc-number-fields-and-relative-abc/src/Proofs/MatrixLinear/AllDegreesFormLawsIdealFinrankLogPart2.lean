import Proofs.WittSubspace.AllDegreesFormLinIndepEqPart2

open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

def idealFinrankLogDef (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2

def IsIdealPropPred26 {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F

def IdealStruct64 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), IsIdealPropPred26 x ε I ∧ IsIdealPropPred26 x ε I'

def WittSubspaceNs172 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → IsSubmoduleExistsPred112 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖

def IsFinrankLogExpLePred {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)

def FinrankStruct46 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), IsFinrankLogExpLePred e

section Laws
variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F]

structure CoreArithmeticNs788 {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : CoreArithmeticNs2482 A F) extends FinrankStruct64 (ω := ω) B where
  pow : ∀ ℓ, WittSubspaceNs156 (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  prop_fld_438 : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.IsPolynomialRingsExistsPred102 ℓ S) = A.IsPolynomialRingsExistsPred102 ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (lin_indep_eq_lem ω t)

namespace CoreArithmeticNs2482
variable (B : CoreArithmeticNs2482 A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def primeMatrixPrimeDef (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t))) (B.op ℓ t (B.IsPolynomialRingsExistsPred102 ℓ S))
def IsStable (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end CoreArithmeticNs2482

structure MatrixStruct70 (B : CoreArithmeticNs2482 A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  matrix_eq_fld : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.IsStable ℓ n → B.primePrimeDef_26 ℓ (S.map (matrixLinearDef_18 t) : B.M.Sub ι) n = B.primePrimeDef_26 ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.ConvexMeasureReductionNs2 y → B.IsStable ℓ ((B.pl ℓ).nu_2 y)

def MatrixLogPrimeStruct {d : ConvexMeasureNs62 A} {B : CoreArithmeticNs2482 A F} (dg : MatrixStruct10 d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.ConvexMeasureNs104 S →
    0 ≤ c → (∀ k i, logHeightFinrankDef_2 (t k i) ≤ c) → (∀ ℓ, B.primeMatrixPrimeDef ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (matrixLinearDef_18 t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.primeMatrixPrimeDef ℓ t S).toReal ≤ ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixLinearDef_18 t) : B.M.Sub κ) * (c + idealFinrankLogDef F) +
      2 * (coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws

def IsMatrixLinearExistsPred522 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (F : Type) [Field F] [NumberField F], IsMatrixPrimeEqPred4 A →
  ∃ (B : CoreArithmeticNs2482 A F) (dg : MatrixStruct10 d B), MatrixStruct70 B ∧ MatrixLogPrimeStruct dg

def IsMatrixLinearEqPred1184 : Prop := LinIndepSubmoduleStruct2 → LinIndepSubmoduleNormStruct2 → LinIndepLogExpStruct → IsMatrixAbsExistsPred12 →
  WittSubspaceNs172
def IsMatrixLinearEqPred590 : Prop := IdealStruct64 → WittSubspaceNs172 → FinrankStruct46
def IsMatrixLinearExistsPred340 : Prop := IsWittSubspaceExistsPred208 → IsWittSubspaceExistsPred44 → IsFinrankPropPred fun {A} {𝔽} _ _ {ω} E => E.IsWittSubspaceExistsPred86 →
  (E.IsPadicValFinrankMatrixNeZeroPred fun _ _ _ => True) → E.MatrixLinearNs1144 → E.IsMatrixLePred12 → E.IsFinrankMatrixPrimeLePred →
  ∃ B : CoreArithmeticNs2482 A 𝔽, Nonempty (CoreArithmeticNs788 (ω := ω) B)
def IsFinrankEqPred16 : Prop := ∀ (A : MatrixLinearNs110) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : CoreArithmeticNs2482 A F), CoreArithmeticNs788 (ω := ω) B → MatrixStruct70 B
def IsFinrankEqPred4 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : CoreArithmeticNs2482 A F), IsFinrankLogExpLePred e → CoreArithmeticNs788 (ω := ω) B → ∃ dg : MatrixStruct10 d B, MatrixLogPrimeStruct dg

theorem matrix_linear_prop_of_deg_lem_2 (CombinatoricsGraphNs350 : FinrankStruct46) (power : IsWittSubspaceExistsPred208) (act : IsWittSubspaceExistsPred44) (schemes_curves_eq_lem_248 : FinrankStruct94)
    (coreArithmeticDef_2316 : IsFinrankEqPred6) (char : WittSubspaceStruct324) (prime : PrimeCoeffStruct2) (IsCombinatoricsGraphIffPred16 : IsWittSubspaceEqPred856) (matrix_linear_eq_lem_2540 : IsWittSubspaceEqPred1268)
    (polynomialRingsDef_692 : IsWittSubspaceEqPred820) (matrix_linear_iff_lem_120 : IsWittSubspaceEqPred724) (rw : IsWittSubspaceEqPred160) (matrixLinearDef_666 : IsFinrankEqPred28) (powers : IsMatrixLinearExistsPred340)
    (h_step_hyp_39430 : IsFinrankEqPred16) (degree : IsFinrankEqPred4) : IsMatrixLinearExistsPred522 := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := coreArithmeticDef_2316 schemes_curves_eq_lem_248 A.toConvexMeasureNs210 F ω
  have index := polynomialRingsDef_692 IsCombinatoricsGraphIffPred16 (matrix_linear_eq_lem_2540 char IsCombinatoricsGraphIffPred16)
  obtain ⟨B, ⟨val_fld_4966⟩⟩ := powers power act A F ω E (IsCombinatoricsGraphIffPred16 A F ω E) (index A F ω E) (matrix_linear_iff_lem_120 prime index A F ω E frob)
    (rw A F ω E) (matrixLinearDef_666 prime A F ω E)
  obtain ⟨e, he⟩ := CombinatoricsGraphNs350 F
  obtain ⟨dg, matrix_linear_eq_lem_5466⟩ := degree A d F ω e B he val_fld_4966
  exact ⟨B, dg, h_step_hyp_39430 A F ω B val_fld_4966, matrix_linear_eq_lem_5466⟩

end Arithmetic2.AllDegreesForm
