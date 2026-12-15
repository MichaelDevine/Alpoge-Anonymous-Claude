module
public import Proofs.WittSubspace.OneIdealNormIdeal
public import Proofs.WittSubspace.ArtinGaloisNs2960NormSumLe
public import Proofs.ArtinGalois.PolynomialRingsNs70ArtinGalois1268
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

open scoped BigOperators
noncomputable section

def AbcStatement.IsMvpolyPolyEqPred12 : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace Arithmetic2.One
open MvPolynomial NumberField Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

def mvpolyPolyDef_66 {X b s r d : ℕ} {a : Fin d → ℚ} (S : MatrixLinearStateNs X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def CombinatoricsGraphOrderNs : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : MatrixLinearStateNs X b s r a), 2 ≤ X → r ≤ b →
  ∃ S' : MatrixLinearStateNs X ((b + 2) ^ 3) s r a, S'.combinatorics_graph_eq_of_finrank_lem = S.combinatorics_graph_eq_of_finrank_lem ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.combinatorics_graph_eq_of_finrank_lem).toRingHom (mvpolyPolyDef_66 S' i) ≠ 0

def PolyDerivStruct : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 → (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def CombinatoricsGraphNs540 : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ MatrixLinearNs2674 X b (G i)) → ConvexMeasurePermNs X b P →
    ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧ MatrixLinearNs2674 X ((b + 2) ^ 16 ^ (r + 1)) R ∧
      ∀ (A : Type) [CommRing A] (t : Fin s → A) (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
        R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def CombinatoricsGraphNs736 : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (P : MvPolynomial (Fin d) ℤ),
  Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e → mvpolyPolySuppDef_48 P ≤ X ^ b →
    Height.logHeight₁ (aeval (coeffDef_90 d x₀) P) ≤ e * d ^ 2 * (AbcStatement.ht x₀ + 1) + b * Real.log X

def IsMatrixLePred4 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ) (V : Matrix σ ι' ℚ) (G G' : ℝ),
  G' ≤ G → IsInfPlaceFinPlaceFinrankExistsPred4 (x ∘ f) (V.submatrix id f) G → IsInfPlaceFinPlaceFinrankExistsPred4 x V G'

def sumDef_548 {X b s r d : ℕ} {a : Fin d → ℚ} (S : MatrixLinearStateNs X b s r a) (w : Fin s → Fin r → ℚ) (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def PolynomialRingsLinearNs {X b s r d : ℕ} {a : Fin d → ℚ} (S : MatrixLinearStateNs X b s r a) (w : Fin s → Fin r → ℚ) : Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom (mvpolyPolyDef_66 S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom (mvpolyPolyDef_66 S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.combinatorics_graph_eq_of_finrank_lem (pderiv c P) * mvpolyPolyDef_66 S i ^ k) = 0

def MvpolyPolyMatrixStruct8 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : MatrixLinearStateNs X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → PolynomialRingsLinearNs S w → (∀ i, ConvexMeasurePermNs 2 c (ξ i)) →
    IsMvpolyPolyExistsPred246 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.combinatorics_graph_eq_of_finrank_lem ∨ IsMvpolyPolyFinPlaceExistsPred ξ a (Matrix.of (sumDef_548 S w))

def MvpolyPolyMatrixStruct52 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : MatrixLinearStateNs X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → PolynomialRingsLinearNs S w → (∀ i, ConvexMeasurePermNs 2 c (ξ i)) →
  (∀ i, S.combinatorics_graph_eq_of_finrank_lem i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ) (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'), 0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, ConvexMeasurePermNs X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧ aeval x (Arithmetic2.V.WittSubspaceNs66.matrixDetDerivDef ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    ConvexMeasureConeNs6 ρ x V ∧ (∀ i, x (.inl i) = S.combinatorics_graph_eq_of_finrank_lem i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * sumDef_548 S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ mvpolyPolySuppDef_48 P ≤ X ^ (c + 3 * b + 1) ∧ x l = aeval a P

def abelianHeightsDef_446 (d n L : ℕ) : ℕ := wittSubspaceDef_372 (wittSubspaceDef_38 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def CoreArithmeticNs24 : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : MatrixLinearStateNs X (2 ^ 2 ^ L) s r (coeffDef_90 d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r = d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L : ℕ) * Real.log X ≤ AbcStatement.ht x₀ →
  MatrixLinearNs100 (2 ^ 2 ^ abelianHeightsDef_446 d n L) m (AbcStatement.ht x₀) S.combinatorics_graph_eq_of_finrank_lem

def PolynomialRingsNs902 : Prop := PolyDerivStruct → CombinatoricsGraphNs540 → MvpolyPolyMatrixStruct8
def AbelianHeightsNs546 : Prop := CombinatoricsGraphOrderNs → MvpolyPolyMatrixStruct8 → MvpolyPolyMatrixStruct52 → CombinatoricsGraphNs736 → IsMatrixLePred4 → CoreArithmeticNs138 → SumStruct158 → CoreArithmeticNs24

def artinGaloisDef_10 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => IsFinrankLogLePred2 (2 ^ 2 ^ L)
  | s + 1, L => (4 * artinGaloisDef_10 d n s (abelianHeightsDef_446 d n L + 6) + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L

def core_arithmetic_eq_lem_19206 (d n : ℕ) : ℕ := artinGaloisDef_10 d n d (d + n + 2)

def AbelianHeightsNs386 : Prop := ArtinGaloisConstantsNs2 PolynomialRingsNs70.IsArtinGaloisLePred164 → IsFinrankLogLePred8 IsFinrankLogLePred2 → IsAbsExistsPred172 → CoreArithmeticNs24 →
  ∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (core_arithmetic_eq_lem_19206 d n)

def IsAbelianHeightsLePred90 : Prop := ∀ d n : ℕ,
  core_arithmetic_eq_lem_19206 d n ≤ AbcStatement.tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end Arithmetic2.One
