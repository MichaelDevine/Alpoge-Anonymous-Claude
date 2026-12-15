module
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Proofs.WittSubspace.PlacedTensorLiouvillePrimeZmodPrimePart2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def matrixDef_8 {R : Type} [CommRing R] [Module R O] (b : Module.Basis D R O) {ι κ : Type} (t : Matrix κ ι O) :
    Matrix (κ × D) (ι × D) R :=
  fun p q => b.repr (t p.1 q.1 * b q.2) p.2

def row {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) : Matrix Unit D R :=
  fun _ c => f (b c)

def matrixDef_320 {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) (κ : Type) [DecidableEq κ] :
    Matrix κ (κ × D) R :=
  fun k p => if k = p.1 then f (b p.2) else 0

def matrixDef_662 {L : Type} [Field L] [Algebra ℚ L] (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) : Matrix D D ℚ :=
  fun a c => b.repr (σ (b c)) a

structure Pair (O : Type) [CommRing O] where
  P : Nat.Primes
  ι : O →+* PrimeZmodPrimeStruct P

def Pair.prime_eventually_lem (p : Pair O) : Ideal O := RingHom.ker p.ι

theorem prime_mem_lem_20 {P : Nat.Primes} (ι : O →+* PrimeZmodPrimeStruct P) : ((P : ℕ) : O) ∈ RingHom.ker ι := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

def CoreArithmeticNs3170 (L : Type) [Field L] [NumberField L] (P : Nat.Primes) : Prop :=
  ¬ ((P : ℕ) : ℤ) ∣ NumberField.discr L

def wt (L : Type) [Field L] [NumberField L] (𝔓 : Ideal (𝓞 L)) : ℝ :=
  Real.log (Ideal.absNorm 𝔓 : ℝ) / (Module.finrank ℚ L : ℝ)

def idealNormIdealIdealDef (L : Type) [Field L] [NumberField L] (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) : ℕ :=
  Nat.log P (Ideal.absNorm 𝔓)

abbrev convexMeasureDef_696 (D : Type) (q : ℕ) : Type := D → ZMod q

def core_arithmetic_iff_lem_206 (b : Module.Basis D ℤ O) {q : ℕ} (x : convexMeasureDef_696 D q) : O := ∑ c, ((x c).val : ℤ) • b c

def IsMatrixPrimeEqPred4 (A : MatrixLinearNs110) : Prop :=
  ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (PrimeZmodPrimeStruct P)) (S : A.M.Sub κ),
    ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((A.red P S).map t)

end AnalyticZeroFree.Field
