import Proofs.WittSubspace.AllDegreesFormPair

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

def lin_indep_eq_lem {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R := Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def matrixMatrixDef_176 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) : Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure WittSubspaceNs156 (T T' : Closed2) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) = (e ι S).map (matrixMatrixDef_176 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.tensorLiouvilleDef_10 t) = (e κ S).tensorLiouvilleDef_10 (matrixMatrixDef_176 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  tensorPower : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.tensorPower t S) = T.tensorPower t (e ι S)

def IsWittSubspaceExistsPred208 : Prop := ∀ (T : Closed2) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : Closed2, Nonempty (WittSubspaceNs156 T T' n)

def IsWittSubspaceExistsPred44 : Prop := ∀ (T T' : Closed2) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (h : WittSubspaceNs156 T T' n)
  (a : T.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16)), ∃ a' : T'.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16), ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a'.app g S) = a.app g (h.e ι S)

structure MatrixLinearStableNs {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : ConvexMeasureNs826.{0} ℚ)
    (N : ConvexMeasureNs826.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  matrixLinearDef_900 : ∀ {ι} [Fintype ι] (S : N.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (e ι S) = Fintype.card n * ConvexMeasureNs826.matrixLinearDef_900 S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) = (e ι S).map (lin_indep_eq_lem b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.tensorLiouvilleDef_10 t) = (e κ S).tensorLiouvilleDef_10 (lin_indep_eq_lem b t)
  combinatorics_graph_eq_lem_462 : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def FinrankStruct94 : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : ConvexMeasureNs826.{0} ℚ), ∃ N : ConvexMeasureNs826.{0} 𝔽, Nonempty (MatrixLinearStableNs b M N)

structure WittSubspaceNs622 (A : ConvexMeasureNs210 ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : ConvexMeasureNs210 𝔽
  st : MatrixLinearStableNs b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  matrix_linear_eq_lem_2918 : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def IsFinrankEqPred6 : Prop := FinrankStruct94 → ∀ (A : ConvexMeasureNs210 ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (WittSubspaceNs622 A 𝔽 ω)

section WittSubspaceNs1034
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω)

def WittSubspaceNs622.IsWittSubspaceExistsPred86 : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.ConvexMeasureNs104 S → A.ConvexMeasureNs104 (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.ConvexMeasureNs104 U → E.B.ConvexMeasureNs104 (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.ConvexMeasureNs104 S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε

def WittSubspaceNs622.IsPadicValFinrankMatrixNeZeroPred (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.matrixMatrixPrimeDef ℓ (lin_indep_eq_lem ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * ConvexMeasureNs826.matrixLinearDef_900 S)

def matrixZmodDef_6 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (PrimeZmodPrimeStruct π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.tensor_liouville_le_lem_2 (ω i.2) else 0

def WittSubspaceNs622.zmodZmodDef (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (matrixZmodDef_6 ω π ι)

def WittSubspaceNs622.MatrixLinearNs1144 : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res π.1).M) (E.zmodZmodDef π S) = ConvexMeasureNs826.matrixLinearDef_900 S

def WittSubspaceNs622.IsMatrixLePred12 : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.zmodZmodDef π ((E.B.act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (E.zmodZmodDef π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.zmodZmodDef π (S.convex_measure_eq_lem_4092 S' : E.B.M.Sub (ι ⊕ κ)) = (E.zmodZmodDef π S).convex_measure_eq_lem_4092 (E.zmodZmodDef π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.zmodZmodDef π S).map (t.map π.tensor_liouville_le_lem_2) ≤ E.zmodZmodDef π (S.map (matrixLinearDef_18 t))) ∧
  ∀ U, E.zmodZmodDef π (E.ext Unit U) = A.red π.1 U

def WittSubspaceNs622.IsFinrankMatrixPrimeLePred : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittSubspaceNs46 P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.zmodZmodDef ⟨P, τ⟩ (S.map (matrixMatrixDef_262 𝔽 t))) ((E.zmodZmodDef ⟨P, τ⟩ S).map (matrixMatrixDef_262 _ t)) ≤
      A.matrixMatrixPrimeDef P (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end WittSubspaceNs1034

def IsFinrankPropPred (Q : ∀ {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω → Prop) : Prop :=
  ∀ (A : MatrixLinearNs110) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω), Q E

def WittSubspaceStruct324 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * logHeightFinrankDef_2 a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * artinGaloisDef q) → ∀ a, a ≠ 0 → χ a = c * logNorm a

def PrimeCoeffStruct2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* WittSubspaceNs46 P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.tensor_liouville_le_lem_2 ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* WittSubspaceNs46 P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def PrimeStruct120 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* PrimeZmodPrimeStruct P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* WittSubspaceNs46 P, Pair.tensor_liouville_le_lem_2 ⟨P, τ⟩ = ψ

def IsWittSubspaceEqPred392 : Prop := PrimeCoeffStruct2 → PrimeStruct120 → ArtinGaloisNs1008
def IsWittSubspaceEqPred856 : Prop := IsFinrankPropPred fun E => E.IsWittSubspaceExistsPred86
def IsWittSubspaceEqPred1268 : Prop := WittSubspaceStruct324 → IsWittSubspaceEqPred856 → IsFinrankPropPred fun E => E.IsPadicValFinrankMatrixNeZeroPred fun _ _ S => E.B.ConvexMeasureNs104 S
def IsWittSubspaceEqPred820 : Prop := IsWittSubspaceEqPred856 → (IsFinrankPropPred fun E => E.IsPadicValFinrankMatrixNeZeroPred fun _ _ S => E.B.ConvexMeasureNs104 S) →
  IsFinrankPropPred fun E => E.IsPadicValFinrankMatrixNeZeroPred fun _ _ _ => True
def IsWittSubspaceEqPred724 : Prop := PrimeCoeffStruct2 → (IsFinrankPropPred fun E => E.IsPadicValFinrankMatrixNeZeroPred fun _ _ _ => True) →
  IsFinrankPropPred fun {A} _ _ _ _ E => IsMatrixPrimeEqPred4 A → E.MatrixLinearNs1144
def IsWittSubspaceEqPred160 : Prop := IsFinrankPropPred fun E => E.IsMatrixLePred12
def IsFinrankEqPred28 : Prop := PrimeCoeffStruct2 → IsFinrankPropPred fun E => E.IsFinrankMatrixPrimeLePred

structure FinrankStruct64 {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : CoreArithmeticNs2482 A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : MatrixLinearStableNs b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.ConvexMeasureNs104 S → A.ConvexMeasureNs104 (st.e ι S)
  matrix_linear_eq_lem_2918 : ∀ U, st.e Unit (B.ext U) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.matrixMatrixPrimeDef ℓ t S = A.matrixMatrixPrimeDef ℓ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

def IsWittSubspaceExistsPred114 : Prop := IsWittSubspaceExistsPred208 → IsWittSubspaceExistsPred44 → IsFinrankPropPred fun {A} {𝔽} _ _ {ω} E => E.IsWittSubspaceExistsPred86 →
  (E.IsPadicValFinrankMatrixNeZeroPred fun _ _ _ => True) → E.MatrixLinearNs1144 → E.IsMatrixLePred12 → E.IsFinrankMatrixPrimeLePred →
  ∃ B : CoreArithmeticNs2482 A 𝔽, Nonempty (FinrankStruct64 (ω := ω) B)

def IsFinrankEqPred12 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (B : CoreArithmeticNs2482 A 𝔽), FinrankExpStruct2 𝔽 ω → FinrankStruct64 (ω := ω) B →
  Nonempty (MatrixStruct10 d B)

theorem witt_subspace_prop_of_deg_lem (basis : MatrixLinearStruct174) (power : IsWittSubspaceExistsPred208) (act : IsWittSubspaceExistsPred44) (schemes_curves_eq_lem_248 : FinrankStruct94)
    (coreArithmeticDef_2316 : IsFinrankEqPred6) (char : WittSubspaceStruct324) (prime : PrimeCoeffStruct2) (IsCombinatoricsGraphIffPred16 : IsWittSubspaceEqPred856) (matrix_linear_eq_lem_2540 : IsWittSubspaceEqPred1268)
    (polynomialRingsDef_692 : IsWittSubspaceEqPred820) (matrix_linear_iff_lem_120 : IsWittSubspaceEqPred724) (rw : IsWittSubspaceEqPred160) (matrixLinearDef_666 : IsFinrankEqPred28) (arith : IsWittSubspaceExistsPred114)
    (degree : IsFinrankEqPred12) : IsWittSubspaceExistsPred132 := by
  intro A d 𝔽 _ _ frob
  obtain ⟨ω, good⟩ := basis 𝔽
  obtain ⟨E⟩ := coreArithmeticDef_2316 schemes_curves_eq_lem_248 A.toConvexMeasureNs210 𝔽 ω
  have all := polynomialRingsDef_692 IsCombinatoricsGraphIffPred16 (matrix_linear_eq_lem_2540 char IsCombinatoricsGraphIffPred16)
  obtain ⟨B, ⟨val_fld_4966⟩⟩ := arith power act A 𝔽 ω E (IsCombinatoricsGraphIffPred16 A 𝔽 ω E) (all A 𝔽 ω E) (matrix_linear_iff_lem_120 prime all A 𝔽 ω E frob) (rw A 𝔽 ω E)
    (matrixLinearDef_666 prime A 𝔽 ω E)
  exact ⟨B, degree A d 𝔽 ω B good val_fld_4966⟩

end Arithmetic2.AllDegreesForm
