import Proofs.PolynomialRings.ArtinGaloisNs298MvpolyPolyAbs
import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256
import Proofs.CoreArithmetic.OptimalSubvarietiesPolynomialRingsStruct232

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (ContainsSpecialLinear E PolynomialRingsNs2300 PolynomialRingsNs232)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def matrixLinearDef_486 : (j : ℕ) → (Fin j → ArtinGaloisNs1088 (g + r)) → ArtinGaloisNs1088 (g * j + r * j)
  | 0, _ => 0
  | j + 1, p => zmodDef_96 (matrixLinearDef_486 j (Fin.init p)) (p (Fin.last j))
def sd (T : ArtinGaloisNs1088 (g + r)) : ℕ := finrankDef_12 (submoduleDef_14 T) T
def TensorLiouvilleNs24 (M : ℕ) (S : Set (ArtinGaloisNs1088 (g + r))) : Prop := ∃ 𝔥 T, ConvexMeasureNs1540 𝔥 T ∧ subsetEqualIndicator g ⊥ ≤ 𝔥 ∧ S = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)
abbrev LinearRecurrenceNs128 (M : ℕ) (W : Set (ArtinGaloisNs1088 (g + r))) : Prop := F.Subvariety (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) W
abbrev matrixLinearDef_510 (M : ℕ) (W : Set (ArtinGaloisNs1088 (g + r))) : ℕ := F.dim (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) W
abbrev polynomial_rings_prop_lem_664 (M : ℕ) (W : Set (ArtinGaloisNs1088 (g + r))) : ℤ := F.defect (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) (TensorLiouvilleNs24 M) W
abbrev OptimalWithin (M : ℕ) (V W : Set (ArtinGaloisNs1088 (g + r))) : Prop := F.Optimal (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) (TensorLiouvilleNs24 M) V W
abbrev artin_galois_eq_lem_88 (M : ℕ) (K : Subfield ℂ) (p : ArtinGaloisNs1088 (g + r)) : Set (ArtinGaloisNs1088 (g + r)) := F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) K p
structure MatrixLinearNs2280 (g M : ℕ) : Prop where
  good : CoreArithmeticNs3170 g M (1 / N.zmodZmodDef g) (IsCoreArithmeticIffPred24 g M)
  polynomial_rings_eq_lem_4332 : ∀ r (𝔥 : Lie (g + r)) T, ConvexMeasureNs1540 𝔥 T → LinearRecurrenceNs128 M (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) ∧ matrixLinearDef_510 M (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) = finrankDef_12 𝔥 T ∧
    F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 (co M) F.AlgebraicNumbers) (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T))
  gen : ∀ r (K : Subfield ℂ), IsAlgClosed K → ∀ p ∈ absDef_574 g r, LinearRecurrenceNs128 M (artin_galois_eq_lem_88 M K p) ∧ matrixLinearDef_510 M (artin_galois_eq_lem_88 M K p) = artinGaloisDef_56 K (co M p) ∧
    ∀ W, p ∈ W → W ⊆ artin_galois_eq_lem_88 M K p → polynomial_rings_prop_lem_664 M W = sd p - matrixLinearDef_510 M W
def IsMatrixLinearExistsPred280 (g M : ℕ) : Prop := ∀ r (𝔨 : Lie (g + r)) T, ArtinGaloisNs1668 𝔨 T → F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔨 T))
def CombinatoricsGraphNs392 : Prop := IsWittSubspaceEqPred1046 → IsMvpolyPolyFinrankLePred10 6 → IsMvpolyPolyCoeffIffPred10 7 → ∀ g M, ConvexMeasureSitesNs 7 g M → MatrixLinearNs2280 g M ∧ IsMatrixLinearExistsPred280 g M
def MatrixLinearStruct158 : Prop := ∀ g r j M, (∃ π : Fin j → tensorLiouvilleDef_74 (g * j) (r * j) M → tensorLiouvilleDef_74 g r M, ∀ p : Fin j → ArtinGaloisNs1088 (g + r), (∀ i, p i ∈ absDef_574 g r) →
    matrixLinearDef_486 j p ∈ absDef_574 (g * j) (r * j) ∧ ∀ k, co M (matrixLinearDef_486 j p) k = ∏ i, co M (p i) (π i k)) ∧
  ∀ M', 0 < M' → M ∣ M' → ∃ ι : tensorLiouvilleDef_74 g r M → tensorLiouvilleDef_74 g r M', ∀ T k, co M T k = co M' T (ι k)
def IsMatrixLinearExistsPred388 : Prop := ∀ g₁ r₁ g r, ∀ s ∈ absDef_574 g₁ r₁, ∀ T ∈ absDef_574 g r, ∃ 𝔨, ArtinGaloisNs1668 𝔨 T ∧
  submoduleAbsDef 𝔨 T = {T' | ConvexMeasureNs1540 (submoduleDef_14 (zmodDef_96 s T)) (zmodDef_96 s T')} ∧ sd (zmodDef_96 s T) = sd s + finrankDef_12 𝔨 T
def TensorLiouvilleNs96 : Prop := ∀ g r j (𝔩 : Lie (g + r)) τ₀ (p : Fin j → ArtinGaloisNs1088 (g + r)), ArtinGaloisNs1668 𝔩 τ₀ → (∀ i, p i ∈ submoduleAbsDef 𝔩 τ₀) →
  sd (matrixLinearDef_486 j p) ≤ (g + r) ^ 2 + ∑ i, finrankDef_12 (𝔩 ⊓ submoduleDef_14 (p i)) (p i)
def IsPolynomialRingsLePred130 : Prop := (∀ g r M M', MatrixLinearNs2280 g M → MatrixLinearNs2280 g M' → M ∣ M' → ∀ T ∈ absDef_574 g r, IsComplexAnalyticEqPred292 F.AlgebraicNumbers (co M T) (co M' T)) ∧
  ∀ g₁ r₁ g r M (K : Subfield ℂ), MatrixLinearNs2280 g₁ M → MatrixLinearNs2280 g M → ∀ s ∈ absDef_574 g₁ r₁, ∀ T ∈ absDef_574 g r,
    artinGaloisDef_56 K (co M s) + artinGaloisDef_56 (polynomialRingsDef_528 K (co M s)) (co M T) ≤ artinGaloisDef_56 K (co M (zmodDef_96 s T))
def IsMatrixLinearLePred112 : Prop := ∀ g r j M M' (V : Set (ArtinGaloisNs1088 (g + r))) (K : Subfield ℂ) (c₀ : tensorLiouvilleDef_74 g r M) (I : Fin (matrixLinearDef_510 M V) → tensorLiouvilleDef_74 g r M) k
  (p : Fin j → ArtinGaloisNs1088 (g + r)), MatrixLinearNs2280 g M → IsMatrixLinearExistsPred280 g M → MatrixLinearNs2280 g M' → (∀ i ≤ j, MatrixLinearNs2280 (g * i) M') → M ∣ M' → LinearRecurrenceNs128 M V → Countable K →
  IsAlgClosed K → F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 (co M) K) V →
  (∀ 𝔩 τ, ArtinGaloisNs1668 𝔩 τ → V ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔩 τ) → k ≤ finrankDef_12 𝔩 τ) → (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) →
  AlgebraicIndependent K (fun x : Fin j × Fin (matrixLinearDef_510 M V) => F.linear_recurrence_le_lem (co M) c₀ (p x.1) (I x.2)) → j * k ≤ sd (matrixLinearDef_486 j p)

def MatrixLinearNs2108 {σ : Type} (Z : ℕ) (f : MvPolynomial σ ℤ) : Prop := f.totalDegree ≤ Z ∧ ∀ m, |f.coeff m| ≤ 2 ^ Z
def matrixDef_674 (g r M w Z : ℕ) : Set (ArtinGaloisNs1088 (g + r)) := {T ∈ absDef_574 g r | ∀ c : Fin (w + 2) → tensorLiouvilleDef_74 g r M,
  ∃ f : MvPolynomial (Fin (w + 2)) ℤ, f ≠ 0 ∧ MatrixLinearNs2108 Z f ∧ (∃ k, f.IsHomogeneous k) ∧ aeval (co M T ∘ c) f = 0}
def IsNcardAbsLePred30 (M ω : ℕ) (V : Set (ArtinGaloisNs1088 (g + r))) : Prop :=
  {W | OptimalWithin M V W}.Finite ∧ {W | OptimalWithin M V W}.ncard ≤ ω ∧ ∀ W, OptimalWithin M V W → ArtinGaloisNs3186 (co M) (matrixLinearDef_510 M W) ω W
def IsMvpolyPolyIdealEqZeroPred12 : Prop := IsWittSubspaceEqPred242 → ∀ g M, ConvexMeasureSitesNs 9 g M → MatrixLinearNs2280 g M → ∀ r w R, CombinatoricsGraphNs938 g r M R → w ≤ R →
  F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 (co M) F.AlgebraicNumbers) (matrixDef_674 g r M w R) ∧ IsNcardAbsLePred30 M (E (700 * ((g + r) ^ 2 + 3)) R) (matrixDef_674 g r M w R)
def MatrixLinearNs2038 (g r M R : ℕ) : Prop := ∀ c₀ : tensorLiouvilleDef_74 g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (tensorLiouvilleDef_74 g r M)) ℤ),
  (∀ f ∈ 𝓔, CurveReduction.MatrixLinearNs1270 f R (2 ^ R) ∧ ∀ T ∈ absDef_574 g r, co M T c₀ ≠ 0 →
    aeval (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) (F.linear_recurrence_le_lem (co M) c₀ T)) f = 0) ∧
  ∀ x : tensorLiouvilleDef_74 g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) x) f = 0) → MatrixLinearNs2764 (IsCoreArithmeticIffPred24 g M) x →
    ∃ T ∈ absDef_574 g r, co M T c₀ ≠ 0 ∧ F.linear_recurrence_le_lem (co M) c₀ T = x
def CoreArithmeticNs2354 (M D : ℕ) (V : Set (ArtinGaloisNs1088 (g + r))) : Prop := ∃ Θ : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ, PolynomialRingsNs232 Set.univ D Θ ∧
  (∃ T ∈ V, eval (co M T) Θ ≠ 0) ∧ ∀ W, LinearRecurrenceNs128 M W → W ⊆ V → polynomial_rings_prop_lem_664 M W < polynomial_rings_prop_lem_664 M V → ∀ T ∈ W, eval (co M T) Θ = 0
def core_arithmetic_le_lem_90 (n e : ℕ) : ℕ := n * (e + 1) ^ (n + 1)
def PolynomialRingsNs954 : Prop := ∀ g r j M M' e R ω (V : Set (ArtinGaloisNs1088 (g + r))), MatrixLinearNs2280 g M → IsMatrixLinearExistsPred280 g M → MatrixLinearNs2280 g M' → (∀ i ≤ j, MatrixLinearNs2280 (g * i) M') → M ∣ M' →
  ContainsSpecialLinear R → core_arithmetic_le_lem_90 (Fintype.card (tensorLiouvilleDef_74 g r M)) e + (g + r) ^ 2 < j → j ≤ R → e ≤ R → M' ≤ R → Fintype.card (tensorLiouvilleDef_74 g r M) ≤ R →
  Fintype.card (tensorLiouvilleDef_74 g r M') ≤ R → Fintype.card (tensorLiouvilleDef_74 (g * j) (r * j) M') ≤ R → MatrixLinearNs2038 g r M' R → R ≤ ω → LinearRecurrenceNs128 M V →
  ArtinGaloisNs3186 (co M) (matrixLinearDef_510 M V) e V → (∀ w ≤ E 1 R, F.Closed2 (absDef_574 (g * j) (r * j)) (F.IsMvpolyPolyCoeffExistsPred32 (co M') F.AlgebraicNumbers)
    (matrixDef_674 (g * j) (r * j) M' w (E 3 R)) ∧ IsNcardAbsLePred30 M' ω (matrixDef_674 (g * j) (r * j) M' w (E 3 R))) → CoreArithmeticNs2354 M (E 6 ω) V
def ArtinGaloisNs3128 : Prop := ∀ g r M b (f : ℕ → ℕ), MatrixLinearNs2280 g M → ContainsSpecialLinear b → Fintype.card (tensorLiouvilleDef_74 g r M) ≤ b →
  ArtinGaloisNs3186 (co M) (matrixLinearDef_510 M (absDef_574 g r)) b (absDef_574 g r) → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (ArtinGaloisNs1088 (g + r))), LinearRecurrenceNs128 M V → ArtinGaloisNs3186 (co M) (matrixLinearDef_510 M V) e V → CoreArithmeticNs2354 M (f e) V) →
  ∀ δ V, PolynomialRingsNs2300 (absDef_574 g r) (co M) Set.univ δ V → IsNcardAbsLePred30 M ((fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b)) V
def IsPolynomialRingsEqPred342 : Prop := ∀ g M, ConvexMeasureSitesNs 9 g M → ∀ r δ V, PolynomialRingsNs2300 (absDef_574 g r) (co M) Set.univ δ V →
  ∃ ω, ω * ω ≤ ack 8 (δ + M + r) ∧ IsNcardAbsLePred30 M ω V
def IsPolynomialRingsEqPred956 : Prop := (∀ g M, ConvexMeasureSitesNs 7 g M → MatrixLinearNs2280 g M ∧ IsMatrixLinearExistsPred280 g M) → IsMvpolyPolyExistsPred112 → IsNcardAbsLePred32 → IsWittSubspaceEqPred242 → IsMvpolyPolyIdealEqZeroPred12 → PolynomialRingsNs954 → ArtinGaloisNs3128 → IsPolynomialRingsEqPred342
def IsMonoExistsPred8 : Prop := IsDiffOnDiffMatrixLePred → IsWittSubspaceEqPred1046 → IsMvpolyPolyFinrankLePred10 6 → IsMatrixMemPred8 6 → IsPolynomialRingsEqPred342 → IsMvpolyPolyAbsExistsPred22 ∧ IsMvpolyPolyAbsIffPred2
end OptimalSubvarieties.MatrixLinearNs192
