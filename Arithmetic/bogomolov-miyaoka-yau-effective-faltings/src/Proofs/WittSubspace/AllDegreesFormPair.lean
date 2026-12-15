import Proofs.CoreArithmetic.PolynomialRingsNs34DiffDerivEq
import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part2
import Proofs.MatrixLinear.AllDegreesFormFieldSubmoduleExistsPred112

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville CoreArithmeticNs3666 NumberField Module WittSubspaceNs70

abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* WittSubspaceNs46 P

def Pair.tensor_liouville_le_lem_2 {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* PrimeZmodPrimeStruct π.1 := WittVector.constantCoeff.comp π.2

def ArtinGaloisNs1008 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* WittSubspaceNs46 P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* WittSubspaceNs46 P), finrank ℚ F ≤ s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* WittSubspaceNs46 P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)

def IsMatrixPrimeEqPred4 (A : MatrixLinearNs110) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (PrimeZmodPrimeStruct P)) (S : A.M.Sub ι),
    ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((A.red P S).map t)

def IsMatrixExistsPred256 : Prop := Nonempty MatrixLinearNs110 → ∃ A : MatrixLinearNs110, IsMatrixPrimeEqPred4 A

abbrev matrixLinearDef_18 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F := t.map (algebraMap (𝓞 F) F)

structure CoreArithmeticNs2482 (A : MatrixLinearNs110) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends ConvexMeasureNs210 𝔽 where
  pl : Nat.Primes → Place (M.Sub Unit)
  prop_fld_412 : ∀ ℓ, (pl ℓ).B = Set.univ
  coeffAbsSumDef : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    CoreArithmeticNs170.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.tensorPower (padicValInt ℓ q) S
  IsPolynomialRingsExistsPred102 : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toCoreArithmeticNs170.Sub ι
  prop_fld_2220 : ∀ ℓ S, IsPolynomialRingsExistsPred102 ℓ S = (pl ℓ).IsPolynomialRingsExistsPred102 S
  prop_fld_224 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 ℓ S) ∧ (pl ℓ).T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 ℓ S) = ConvexMeasureNs826.matrixLinearDef_900 S
  prop_fld_1888 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 ℓ (S.convex_measure_eq_lem_4092 S' : M.Sub (ι ⊕ κ)) = (IsPolynomialRingsExistsPred102 ℓ S).convex_measure_eq_lem_4092 (IsPolynomialRingsExistsPred102 ℓ S')
  core_arithmetic_eq_of_matrix_prime_lem_12 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 ℓ (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 t)) = IsPolynomialRingsExistsPred102 ℓ S ⊓ (IsPolynomialRingsExistsPred102 ℓ S').tensorLiouvilleDef_10 t
  polynomial_rings_eq_of_mvpoly_poly_lem_238 : ∀ ℓ, (pl ℓ).T.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16)
  prop_fld_916 : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).app g (IsPolynomialRingsExistsPred102 ℓ S) = IsPolynomialRingsExistsPred102 ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.toCoreArithmeticNs170.Sub ι → (pl ℓ).T.toCoreArithmeticNs170.Sub κ
  matrix_eq_fld_2 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (matrixMatrixDef_262 (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') = op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤ op ℓ t S ⊔ op ℓ t' S
  matrix_fld_12 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (IsPolynomialRingsExistsPred102 ℓ S) ≤ IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t))
  prime_ne_zero_fld : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (IsPolynomialRingsExistsPred102 ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * ConvexMeasureNs826.matrixLinearDef_900 S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  convex_measure_eq_lem_6836 : ∀ π {ι} [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res π.1).M) (red π S) = ConvexMeasureNs826.matrixLinearDef_900 S
  convex_measure_eq_zero_lem_36 : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (red π S)
  matrix_linear_eq_of_finrank_lem_2 : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.convex_measure_eq_lem_4092 S' : M.Sub (ι ⊕ κ)) = (red π S).convex_measure_eq_lem_4092 (red π S')
  matrix_fld_2 : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.tensor_liouville_le_lem_2) ≤ red π (S.map (matrixLinearDef_18 t))
  convex_measure_le_of_matrix_lem_34 : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittSubspaceNs46 P)) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (matrixMatrixDef_262 𝔽 t))) ((red ⟨P, τ⟩ S).map (matrixMatrixDef_262 _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (IsPolynomialRingsExistsPred102 P (S.map (matrixMatrixDef_262 𝔽 t))) ((IsPolynomialRingsExistsPred102 P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  prop_fld_578 : ∀ U, ConvexMeasureNs826.matrixLinearDef_900 (ext U) = ConvexMeasureNs826.matrixLinearDef_900 U
  ext_top : ext ⊤ = ⊤
  prop_fld_914 : ∀ U, A.ConvexMeasureNs104 U → toConvexMeasureNs210.ConvexMeasureNs104 (ext U)
  prop_fld_58 : ∀ π U, red π (ext U) = A.red π.1 U

namespace CoreArithmeticNs2482
variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] (B : CoreArithmeticNs2482 A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def matrixMatrixPrimeDef (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 F t))) ((B.IsPolynomialRingsExistsPred102 ℓ S).map t)
def logPrimeSumDef_10 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.matrixMatrixPrimeDef ℓ t S
def tau_2 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * (B.matrixMatrixPrimeDef ℓ t S).toReal
theorem witt_subspace_eq_of_prime_lem_12 (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (L := (A.res π.1).M.Sub Unit) (((B.convex_measure_eq_lem_6836 π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
def primeDef_126 (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  FilteredRingGrading.convex_measure_prop_lem_10 (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.convex_measure_eq_lem_6836 π) (B.witt_subspace_eq_of_prime_lem_12 π) y
def prodDef_38 (y : A.M.F) : B.M.F := FilteredRingGrading.convex_measure_prop_lem_10 (L' := B.M.Sub Unit) B.ext B.prop_fld_578 B.ext_top y
def ConvexMeasureReductionNs2 (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toConvexMeasureNs210.ConvexMeasureNs104 (y.step a)
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toConvexMeasureNs1682.X
instance (ℓ : Nat.Primes) : MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) (B.X ℓ) := (B.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convexMeasureDef_44
instance (ℓ : Nat.Primes) : IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) (B.X ℓ) := ⟨(B.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_5640⟩
abbrev convexMeasureDef_344 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (T : B.M.Sub Unit) : B.M.Sub Unit := (B.act.hom g).app Unit T
def matrixPrimeDef_8 (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ := ((B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ (S ⊔ S')) (B.IsPolynomialRingsExistsPred102 ℓ S ⊔ B.IsPolynomialRingsExistsPred102 ℓ S')).toReal
def logPrimeSumDef (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.matrixPrimeDef_8 ℓ S S'
def logPrimeDef_2 (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.logPrimeSumDef S S' - Real.log q * B.matrixPrimeDef_8 q S S'
def suppSumDef (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => B.IsPolynomialRingsExistsPred102 ℓ (y.step a ⊓ z.step (c - a)))).toReal
def primePrimeDef_26 (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.convexMeasureDef_562 (B.IsPolynomialRingsExistsPred102 ℓ S) n.pt.1
def IsCoreArithmeticNePred24 (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ U) (B.IsPolynomialRingsExistsPred102 ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o)).toReal
open Classical in
def logPrimeSumDef_12 (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.IsCoreArithmeticNePred24 ℓ a U U'
def primeDef_90 (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254
structure WittSubspaceNs624 (k : ℕ) extends ConvexMeasureNs2026.Data2 B.M k where
  submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = matrixMatrixDef_262 F (submoduleZmodDef_2 v)
  one : ∀ v, (submoduleZmodDef_2 v).det = 1
  fin : ∀ v, B.ConvexMeasureReductionNs2 (z v)
  H : ℕ
  bound : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ H
def WittSubspaceNs624.ArtinGaloisNs1788 {B : CoreArithmeticNs2482 A F} {k} (E : B.WittSubspaceNs624 k) (π : Pair F) (E' : ConvexMeasureNs2026.Data2 (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = matrixMatrixDef_262 _ (E.submoduleZmodDef_2 v)) ∧ (∀ v, E'.z v = B.primeDef_126 π (E.z v)) ∧ E'.R = E.R
end CoreArithmeticNs2482

def padicValFinrankLogDef {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  logNorm a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q

def finrankLogDef_16 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F

structure MatrixStruct10 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {F : Type} [Field F] [NumberField F] (B : CoreArithmeticNs2482 A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.ConvexMeasureNs104 S → B.logPrimeSumDef_10 t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.ConvexMeasureNs104 S → deg S ≤ 0
  convex_measure_eq_lem_4092 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.ConvexMeasureNs104 S → B.ConvexMeasureNs104 S' →
    deg (S.convex_measure_eq_lem_4092 S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.ConvexMeasureNs104 S →
    deg (S.map (matrixDef_274 F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.ConvexMeasureNs104 S → deg ((B.act.hom g).app ι S) = deg S
  IsAbsExistsPred156 : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.ConvexMeasureNs104 S → Function.Injective g.mulVec →
    deg S + B.tau_2 g S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (matrixMatrixDef_2 g) - matrixLogPrimeDef g ≤ deg (S.map (matrixMatrixDef_262 F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.ConvexMeasureNs104 S →
    deg S + B.tau_2 (matrixDef_212 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.tensorLiouvilleDef_10 (matrixMatrixDef_262 F (matrixDef_774 ι κ)) : B.M.Sub κ) + deg (S.map (matrixMatrixDef_262 F (matrixDef_212 ι κ)) : B.M.Sub ι)
  matrix_inj_fld : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.ConvexMeasureNs104 S → Function.Injective g.mulVec →
    (∀ k i, logHeightFinrankDef_2 (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + finrankLogDef_16 F + Real.log (1 + Fintype.card ι)) ≤ deg (S.map (matrixLinearDef_18 g) : B.M.Sub ι)
  prop_fld_1498 : ∀ U, A.ConvexMeasureNs104 U → deg (B.ext U) = d.deg U

def IsWittSubspaceExistsPred132 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (F : Type) [Field F] [NumberField F], IsMatrixPrimeEqPred4 A →
  ∃ B : CoreArithmeticNs2482 A F, Nonempty (MatrixStruct10 d B)

end Arithmetic2.AllDegreesForm
