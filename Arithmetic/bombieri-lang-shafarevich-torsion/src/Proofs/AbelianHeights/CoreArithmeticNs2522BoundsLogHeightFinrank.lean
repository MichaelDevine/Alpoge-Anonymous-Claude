import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinear1114
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1352
import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs422

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module CategoryTheory

def IsLogHeightFinrankMatrixEventuallyPred {g : ℕ} {ι : Type} (F : ι → V (Fin g) → ℂ) (a : V (Fin g)) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ι → L),
    PolynomialRingsRepresentsNs i y (F · (j • a)) → logHeight y ≤ finrank ℚ L * ((η + ε) * j ^ 2)

noncomputable def matrixDef_834 {g : ℕ} (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : MatrixLinearNs1568 (Fin g) N) (a : V (Fin g)) : ℂ :=
  core_arithmetic_nonempty_lem N Ω ((N : ℝ) • a) b

namespace PolynomialRingsNs1366

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : PolynomialRingsNs1366 g k Γ)

noncomputable def matrixMatrixDef_12 : AddSubgroup (V (Fin g)) := X.lattice.map matrixLinearDef_536.toAddMonoidHom

def IsArtinGaloisExistsPred326 (σ : Γ) (a a' : V (Fin g)) : Prop := ∀ r ≠ 0, Even r → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
  MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F → MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F' →
    CoreArithmeticNs1308 σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' a'

def ConvexMeasureFixedNs (a : V (Fin g)) : Prop := ∀ σ, X.IsArtinGaloisExistsPred326 σ a a

def WittSubspacePointsNs4 (σ : Γ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ l, CoreArithmeticNs1308 σ.1 (X.action σ) (F l) (d • F l)

structure MatrixLinearNs2140 (r : ℕ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop where
  ne_zero : r ≠ 0
  even : Even r
  form : ∀ l, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) (F l)
  polynomial_rings_prop_lem_2038 : ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ σ ∈ H, X.WittSubspacePointsNs4 σ F

def AbelianHeightsNs536 (a : V (Fin g)) (η : ℝ) : Prop := 0 ≤ η ∧ ∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ),
  X.MatrixLinearNs2140 r F → IsLogHeightFinrankMatrixEventuallyPred F a (r ^ 2 * η)

structure Hom (Y : PolynomialRingsNs1366 g' k' Γ) (X : PolynomialRingsNs1366 g k Γ) where
  nat_deg_ne_zero_of_coeff_lem : PolynomialRingsStruct384 (Fin g') →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)
  real : V (Fin g') →ₗ[ℝ] V (Fin g)
  prop_fld_2090 : ∀ a, real (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (nat_deg_ne_zero_of_coeff_lem a)
  linear : ∃ N : Matrix (Fin g) (Fin g') ℂ, ∀ a, convex_measure_exists_lem_240 X.Ω (real a) = N *ᵥ convex_measure_exists_lem_240 Y.Ω a
  lattice : ∀ a ∈ Y.lattice, nat_deg_ne_zero_of_coeff_lem a ∈ X.lattice
  action : ∀ σ (a a' : PolynomialRingsStruct384 (Fin g')), Y.action σ a = a' → X.action σ (nat_deg_ne_zero_of_coeff_lem a) = nat_deg_ne_zero_of_coeff_lem a'

variable {X} in
structure Hom.CoreArithmeticNs222 {Y : PolynomialRingsNs1366 g' k' Γ} (φ : Hom Y X) : Prop where
  isometry : ∀ a b, sym (φ.real a) (φ.real b) = sym a b
  reflects : ∀ a, φ.nat_deg_ne_zero_of_coeff_lem a ∈ X.lattice → a ∈ Y.lattice

def IsAbelianHeightsEqZeroPred4 (r : ℕ) (a : V (Fin g)) : Prop :=
  ∀ F, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F → (∀ j : ℕ, F (j • a) = 0) → F = 0

def IsAbelianHeightsEqZeroPred12 (σ : Γ) (p : ℕ) : Prop := ∀ (n : ℕ) y, ¬ p ∣ n → n • y = 0 → X.action σ y = y

def IsPrimeEqPred98 (S : Finset ℕ) : Prop := ∀ (e : AlgebraicNumbers →+* ℂ) (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (σ : Γ)
  (γ : RingAut AlgebraicNumbers), p ∉ S → (∀ z, σ.1 (e z) = e (γ z)) → IsNormAbsPrimeLePred ι 1 γ → X.IsAbelianHeightsEqZeroPred12 σ p

structure ArtinGaloisNs2078 (D : ℕ) (H : ℝ) : Prop where
  matrixMatrixDef_44 : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 8 X.Ω) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H
  IsDisjointAbsPrimeEventuallyPred : ∃ S, X.IsPrimeEqPred98 S ∧ 1 + ∑ p ∈ S, Real.log p ≤ H

def PolynomialRingsNs84 (a : V (Fin g)) (B : ℕ) (η : ℝ) : Prop := ∃ ν, 0 < ν ∧ ν ≤ B ∧ (ν • a ∈ X.matrixMatrixDef_12 ∨ ∃ g' ≤ g, ∃ k' ≤ B,
  ∃ (Y : PolynomialRingsNs1366 g' k' Γ) (φ : Hom Y X) (b : _), φ.CoreArithmeticNs222 ∧ ν • a - φ.real b ∈ X.matrixMatrixDef_12 ∧ Y.ArtinGaloisNs2078 B (B * η))

end PolynomialRingsNs1366

structure AbelianHeightsBoundsNs2 {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {m g : ℕ} (c : WittSubspaceNs1084 A.X (Fin m))
    (u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A σ) (k : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  cover : V (Fin g) →+ ArtinGaloisNs1088 A σ
  form : Fin m → V (Fin g) → ℂ
  absDef_314 : MatrixLinearNs1282 Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  schemes_curves_eq_lem_2768 : ∀ a, cover a = u (linear *ᵥ convex_measure_exists_lem_240 Ω a)
  kernel : ∀ a, cover a = 0 → ∃ l, a = polynomial_rings_ne_zero_of_matrix_abs_lem l
  exponent : ∀ l, cover (k • polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0
  mvpolyPolyDef_1202 : ∀ a, c.SchemesCurvesNs414 (cover a).artinGaloisDef_16 (form · a)
  coreArithmeticDef_1122 : ∀ i, ComplexAnalyticNs154 Ω 1 (form i)
  periodic : ∀ l, cover l = 0 → ∃ χ : ℂ, ∀ i, mvpoly_poly_eq_lem_4 1 l (form i) = χ • form i

namespace AbelianHeightsBoundsNs2

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : WittSubspaceNs1084 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))} (Z : AbelianHeightsBoundsNs2 c u k)

def artin_galois_prop_lem_18 (i : Fin 4 → Fin m) (a : V (Fin g)) : ℂ :=
  Z.form (i 0) a * Z.form (i 1) (-a) * (Z.form (i 2) a * Z.form (i 3) (-a))

def ConvexMeasureNs1152 (σ : RingAut ℂ) (a a' : V (Fin g)) : Prop := (Z.cover a').artinGaloisDef_16 = specMap (σ : ℂ →+* ℂ) ≫ (Z.cover a).artinGaloisDef_16

structure MatrixLinearNs1238 (X : PolynomialRingsNs1366 g k (ConvexMeasureConeNs2 (e '' K))) : Prop where
  period : X.Ω = Z.Ω
  periods : ∀ a, a ∈ X.matrixMatrixDef_12 ↔ Z.cover a = 0
  action : ∀ σ (a a' : PolynomialRingsStruct384 (Fin g)), X.action σ a = a' ↔ Z.ConvexMeasureNs1152 σ.1 (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem a')

def IsAbelianHeightsEqPred1194 (P : ArtinGaloisNs1088 A (RingHom.id K)) (a : V (Fin g)) : Prop :=
  (Z.cover a).artinGaloisDef_16 = specMap (e.comp (algebraMap K AlgebraicNumbers)) ≫ P.artinGaloisDef_16

end AbelianHeightsBoundsNs2

section Bounds

open Finset

def abelianHeightsDef_752 (g k d : ℕ) : ℕ := (d * coreArithmeticDef_2762 g k (2 * coreArithmeticDef_1530 g)).factorial

variable (e C : ℕ → ℕ → ℕ)

def abelianHeightsDef_560 (g N d : ℕ) : ℕ := ((List.range (d + 1)).map fun t => wittSubspaceDef_880 (e t) g N (coreArithmeticDef_2872 g N d)).sum +
  (1 + abelianHeightsDef_184 (3 ^ (1 + coreArithmeticDef_1068 e C g N d * 2 + 4 ^ g * d + d)))

def sumDef_592 (d t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  (abelianHeightsDef_560 e C g (2 * coreArithmeticDef_1530 g) (abelianHeightsDef_752 g k d) + 2) * (2 * coreArithmeticDef_1530 g) ^ 2).factorial

def sumDef_154 (d t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * coreArithmeticDef_1530 g
  let D := abelianHeightsDef_752 g k d
  (coreArithmeticDef_1352 D + 2 * 64 ^ g + 2) * (((16 * (N * k) ^ 2) ^ g) ^ 2 + (4 ^ g * D + 2) * coreArithmeticDef_522 e C g N D) *
    (D * N ^ 2) + D

def witt_subspace_prop_lem_522 (d G : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let δ := (coreArithmeticDef_1506 (G + x.1 + sumDef_592 e C d (G + x.1))).factorial
  (x.1 * x.1 * δ, x.2.1 * δ, x.2.2 + x.1 + x.2.1 + x.2.1 ^ 2 * sumDef_154 e C d (G + x.1))

def abelianHeightsDef_484 (G d : ℕ) : ℕ := ((witt_subspace_prop_lem_522 e C d G)^[G + 1] (1, 1, 1)).2.2

def abelianHeightsDef_26 (g d : ℕ) : ℕ := 128 * (d + 1) * abelianHeightsDef_484 e C (8 * g) d

end Bounds

end CoreArithmeticNs2522
