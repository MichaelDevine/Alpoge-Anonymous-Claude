import Proofs.PolynomialRings.ExplicitInequalitiesBounded2
import Proofs.SchemesCurves.ArtinGaloisNs780AbsSumNe

noncomputable section
namespace Arithmetic2.LevelSeven.ExplicitInequalities
open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

def IsCoreArithmeticLePred154 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, IsPolynomialRingsPropPred2 s → Finset.univ.gcd s = 1 →
  ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * tendsto_norm_exists_lem s ^ (2 * polynomialRingsDef_12 ((e 3 + 3) ^ 3))
def IsProdLePred (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i) → IsPolynomialRingsPropPred2 (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * polynomialRingsDef_12 ((e 3 + 3) ^ 3) + 1)

def CoreArithmeticStruct392 : Prop := ∀ (R : Type) [Field R] [CharZero R] (u : Fin 4 → ℚ), IsPolynomialRingsPropPred2 u →
  ¬ ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => (u i : R)
def CombinatoricsGraphNs30 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), MatrixLinearNs232 K F → IsDerivNormExistsPred D → (∀ i, u i ≠ 0) → u 0 = 1 →
  IsWittSubspaceExistsPred316 K u (fun _ e => 8 ∣ e) → Place K v → (∃ t, IsPolynomialRingsIffPred48 (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), MatrixLinearNs232 K L ∧ genus K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ points_2 K L, ∀ g, j g ∈ O ↔ v g ≤ 1
def IsPolyNatDegAbsEqZeroPred : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → SchemesCurvesNs12 Ψ a b d L x y → Squarefree p → p.natDegree = 3 → ConvexMeasureNs64 p t z →
  ¬ ConvexMeasureNs78 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def IsCoreArithmeticEqPred1914 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  CoreArithmeticNs150 n Ψ c f → SchemesCurvesNs12 Ψ a b d L x y → FewOptimal Ψ c f x y

def IsCoreArithmeticEqPred78 : Prop := IsPrimeNormExistsPred4 → ArtinGaloisNs80 → IsArtinGaloisNePred4 → IsNormExistsPred92 → IsNormExistsPred86 → IsCoreArithmeticEqPred1786 → IsPolyNatDegAbsEqZeroPred2 → IsSumExistsPred52 → CombinatoricsGraphNs30 →
  IsInjNatDegEqPred → ArtinGaloisNs780.IsSchemesCurvesEqPred318 → ArtinGaloisNs1284.MatrixLinearNs758 → ArtinGaloisNs1284.ArtinGaloisStruct166 → ArtinGaloisNs780.CoreArithmeticNs1526 → CoreArithmeticStruct392 → IsPolyNatDegAbsEqZeroPred
def IsCoreArithmeticEqPred136 : Prop := IsFinrankCoeffValExistsPred → IsInjNatDegEqPred → IsPolyNatDegAbsEqZeroPred → IsCoreArithmeticEqPred1914
def IsCoreArithmeticEqPred1522 : Prop := ∀ e K G ρ, WittSubspaceNs100 e K → IsCoprimeSeparableCoeffNeZeroPred10 ρ → CombinatoricsGraphNs908 G → CoreArithmeticNs502 → MatrixLinearNs118 → Smooth2 →
  IsCoreArithmeticEqPred1914 → CoreArithmeticNs3330 → IsWittSubspaceExistsPred2 → WittSubspaceNs960 → CoreArithmeticNs152 → IsCoreArithmeticLePred154 e K G ρ ∧ IsProdLePred e K G ρ

end Arithmetic2.LevelSeven.ExplicitInequalities
