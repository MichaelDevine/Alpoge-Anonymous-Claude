import Proofs.CoreArithmetic.LevelSevenArtinGaloisNs758

noncomputable section
namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv

def IsIrredNatDegSumExistsPred (k : Type) [Field k] : Prop := ∀ (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ), ∑ i, u i = 0 →
  (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) → 0 < d →
  (∃ i, (u i).natDegree = d) → (∀ i, (u i).natDegree = d ∨
    ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) → m ≠ 0 →
  (∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) → 14 ≤ m.natDegree + r
def IsFinrankCoeffValExistsPred : Prop := ∀ (k : Type) [Field k] [CharZero k], IsIrredNatDegSumExistsPred k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F)
variable (K) in
def IsWittSubspaceExistsPred316 (P : Fin 4 → ℤ → Prop) : Prop := ∀ v, Place K v → (∃ t, IsPolynomialRingsIffPred48 (v t) = 1) → ∀ i, P i (nat_deg_exists_lem v u i)
def IsAbsEqZeroPred28 (k : Fin 4 → ℕ) : Prop := (∀ i, Odd (k i)) ∧ ∑ i, (1 : ℚ) / k i < 2 ∧ ∀ σ : Perm (Fin 4),
  (1 : ℚ) / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) < 1 ∨
  (1 : ℚ) / k (σ 2) + 1 / k (σ 3) + 1 / Nat.lcm (k (σ 0)) (k (σ 1)) < 1
def IsPadicValExistsPred (v : Valuation F Γ) : Prop := Place K v ∧ (∃ t, IsPolynomialRingsIffPred48 (v t) ≠ 0) ∧ ∃ (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  (∃ i j, r i ≠ r j) ∧ (∀ i j, i ≠ j → n i + n j ≠ 0) ∧ ∀ i, n i ≠ 0 ∧ padicValRat 2 (n i) = 0 ∧
    v (u i - n i) < 1 ∧ v (artinGaloisDef_26 D (u i) - algebraMap K F (κ * r i)) < 1
variable {D} (S : CoreArithmeticNs212 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
def ConvexMeasureNs1152 : Prop := ∃ i j, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (u j / u i - algebraMap K F c) < 1
def MatrixLinearNs108 (d : S.Dir) : ℤ := IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u)
def Sub : Prop := ∃ f : S.Dir → ℤ, f.support.Finite ∧ (∀ d, MatrixLinearNs108 u S d ≤ f d) ∧ ∑ᶠ d, f d ≤ 0
def Flat : Prop := ∀ d, MatrixLinearNs108 u S d = 0
def Type' (I : Set (Fin 4)) : Prop := Flat u S ∧ ∀ k d, (k ∈ I → matrixDef_726 D (S.w d) (S.δ d) (q d) u k = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) ∧
  (k ∉ I → ∃ Y, IsPolynomialRingsIffPred48 Y = 0 ∧ matrixDef_726 D (S.w d) (S.δ d) (q d) u k ≤ Y ∧ Y < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u)
end

def ConvexMeasureNs1758 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F), CoreArithmeticOneNs D u → P D u
def IsWittSubspaceEqZeroPred18 : Prop := ConvexMeasureNs1758 fun {K _} _ _ _ D u => IsCoreArithmeticEqPred1530 D → IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ k, IsAbsEqZeroPred28 k → ¬ IsWittSubspaceExistsPred316 K u fun i e => (k i : ℤ) ∣ e
def IsWittSubspaceEqZeroPred2 : Prop := ConvexMeasureNs1758 fun {K _} _ _ _ D u => IsCoreArithmeticEqPred1530 D → IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ IsPadicValExistsPred D u v

def Val (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) →
    Valuation F Γ → (F → F) → (F → F) → Prop) : Prop :=
  ConvexMeasureNs1758 fun D u => ∀ w δ q, w 2 < 1 → ConvexMeasureNs14 2 w δ → CombinatoricsGraphStruct30 w δ q → P D u w δ q
def CoreArithmeticNs186 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    (S : CoreArithmeticNs212 2 K F D) → (F → F) → (S.Dir → F → F) → Prop) : Prop :=
  ConvexMeasureNs1758 fun {K F} _ _ _ D u => ∀ (S : CoreArithmeticNs212 2 K F D) q0 q, (∃ t, ArtinGaloisNs758 S t) → CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0 →
    (∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) → P u S q0 q
def IsWittSubspacePropPred38 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F},
    CombinatoricsGraphNs340 D B (fun δ q => combinatoricsGraphDef_446 D δ q u) → Prop) : Prop :=
  ConvexMeasureNs1758 fun {K _} _ _ _ D u => IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, ArtinGaloisStruct12 u ⊆ B →
    ∀ C : CombinatoricsGraphNs340 D B (fun δ q => combinatoricsGraphDef_446 D δ q u), P u C

def WittSubspaceStruct200 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (D : Derivation K (RatFunc K) (RatFunc K))
  (S : CoreArithmeticNs212 2 K (RatFunc K) D), D RatFunc.X = 1 → S.WittSubspaceNs60 → (∃ t, ArtinGaloisNs758 S t) ∧ ∀ d, ∃ t, IsCombinatoricsGraphExistsPred26 (S.w d) t
def IsWittSubspaceExistsPred182 : Prop := ConvexMeasureNs1758 fun {_ F} _ _ _ _ _ => ∀ (w : Valuation F Γ) δ t, w 2 < 1 → ConvexMeasureNs14 2 w δ → IsCombinatoricsGraphExistsPred26 w t →
  ∃ q, CombinatoricsGraphStruct30 w δ q
def CoreArithmeticNs134 : Prop := Val fun D _ w δ q => ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 →
  w (sum_eq_lem_32 D δ q (g * g') h - sum_eq_lem_32 D δ q g h - sum_eq_lem_32 D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 ∧
  w (sum_eq_lem_32 D δ q (-1) h - artinGaloisDef_26 D h ^ 2) ≤ w 2 * w (artinGaloisDef_26 D h) ^ 2 ∧
  w (sum_eq_lem_32 D δ q h h - artinGaloisDef_26 D h ^ 2) ≤ w 2 * w (artinGaloisDef_26 D h) ^ 2 ∧ (w h ≤ 1 → w (1 + h) = 1 →
    w ((1 + h) ^ 2 * sum_eq_lem_32 D δ q g (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q g h - h * artinGaloisDef_26 D g * (artinGaloisDef_26 D h - artinGaloisDef_26 D g)) ≤
      w 2 * max (w (combinatoricsGraphDef_306 D δ g (1 + h))) (w (artinGaloisDef_26 D g)) * w (artinGaloisDef_26 D g))
def SchemesCurvesNs38 : Prop := Val fun D u w δ q => w (u 3) = norm_le_lem w u →
  w (u 1 * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3) + u 0 * combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 3)) ≤ w (u 3 * artinGaloisDef_26 D (u 2 / u 3)) ∧
  w (u 1 ^ 2 * complexAnalyticDef_2 D δ q u + u 0 ^ 2 * complexAnalyticDef_2 D δ q (u ∘ swap 0 1) - u 0 * u 1 * artinGaloisDef_26 D (u 2 / u 3) * artinGaloisDef_1432 D u) ≤
    w 2 * max (max (w (u 1) * size D w δ (u 1 / u 3) (u 2 / u 3)) (w (u 0) * size D w δ (u 0 / u 3) (u 2 / u 3)))
      (w (u 3 * artinGaloisDef_26 D (u 2 / u 3))) ^ 2
def IsWittSubspaceNeZeroPred34 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} _ S q0 q => ∀ d g h, g ≠ 0 → h ≠ 0 →
  S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 D (S.δ d) (q d) g h - sum_eq_lem_32 D S.δ0 q0 g h) ≤ S.polynomial_rings_lt_lem_158 2 * size D S.polynomial_rings_lt_lem_158 S.δ0 g h ^ 2
def IsMatrixLinearEqPred : Prop := Val fun D u w δ _ => PolynomialRingsNs1248 D w δ u ≠ 0 ∧ (∀ σ : Perm (Fin 4), PolynomialRingsNs1248 D w δ (u ∘ σ) = PolynomialRingsNs1248 D w δ u) ∧
  (polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u → PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_342 D w δ u)
def IsWittSubspaceEqPred : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} u S _ _ => ∀ d, matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u)
def IsPrimeSpectrumIdealNormIdealExistsPred34 : Prop := Val fun D u w δ q => (∀ k, ∃ (σ : Perm (Fin 4)) (E : _), σ 0 = k ∧ IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E) ∧
  ∀ E, IsCombinatoricsGraphLtPred2 D w δ q u E → nu_2 w u E ≤ PolynomialRingsNs1248 D w δ u ∧ ∀ (σ : Perm (Fin 4)) E', σ 0 = 0 → IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E' →
    nu_2 w u (E - E') ≤ w 2 ^ 49 * PolynomialRingsNs1248 D w δ u
def WittSubspaceMainNs : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} u S q0 q => ∀ d (σ : Perm (Fin 4)) E E', σ 0 = 0 →
  IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u E → IsCombinatoricsGraphLtPred2 D (S.w d) (S.δ d) (q d) (u ∘ σ) E' →
  nu_2 S.polynomial_rings_lt_lem_158 u (E - E') ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u
def IsArtinGaloisIffPred38 : Prop := Val fun D u w δ q => AbelianHeightsNs112 D w δ q u → polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u →
  polynomial_rings_eq_lem_2 D w u < matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 2 * tensor_liouville_eq_lem D w u ∧ (¬ MatrixLinearExpansionNs D w u → matrix_linear_eq_of_mvpoly_poly_lem_4 w u < 1 ∧ PolynomialRingsNs1248 D w δ u = (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 14) ∧
  (MatrixLinearExpansionNs D w u → PolynomialRingsNs1248 D w δ u = (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8 ∧ prodDef_92 D w δ u < matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u ∧
    (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 < PolynomialRingsNs1248 D w δ u ∧
    ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 < PolynomialRingsNs1248 D w δ u)
def IsWittSubspaceEqPred602 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} u S q0 _ => ¬ AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u → Sub u S
def IsWittSubspaceNePred4 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} u S q0 _ => AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u → ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u → ¬ IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u →
  Sub u S ∧ (Flat u S → (∀ d, ¬ IsCombinatoricsGraphExistsPred20 D (S.w d) u) ∧ (ConvexMeasureNs1152 u S → ∀ d i j k l, i ≠ j → k ≠ l →
    S.w d (u i + u j) = S.w d (u k + u l)))
def IsWittSubspaceEqPred696 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} u S q0 _ => AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u → ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u → IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u →
  Sub u S ∧ (Flat u S → ∀ d, ¬ IsCombinatoricsGraphExistsPred20 D (S.w d) u)
def IsWittSubspaceEqZeroPred14 : Prop := CoreArithmeticNs186 fun {K F} _ _ _ {D} u S q0 _ => AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u → polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u →
  Sub u S ∧ (Flat u S → S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) → S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u →
    (∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (u 0 / u 1 - algebraMap K F c) < 1) →
    ∀ d, IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_26 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2)) = 0)
def IsWittSubspaceLePred176 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} u S _ q => ∀ d B, ArtinGaloisStruct12 u ⊆ B → (S.WittSubspaceNs64 B d → 0 ≤ MatrixLinearNs108 u S d) ∧
  (IsCoreArithmeticExistsPred272 S (q d) B d → ∀ k, 0 ≤ IsPolynomialRingsIffPred48 (matrixDef_726 D (S.w d) (S.δ d) (q d) u k))
def IsWittSubspaceNeZeroPred48 : Prop := ConvexMeasureNs1758 fun {K _} _ _ _ D u => ∀ w δ v (n e a : ℤ), Place K v → 0 ≤ e → 0 ≤ a →
  (∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → n ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ n - e ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g)) → (∀ g, v (δ g) ≤ v g) →
  (∀ i, nat_deg_exists_lem v u i = 0 ∨ a ≤ nat_deg_exists_lem v u i) → (∀ g ∈ sum_eq_lem_2612 D δ u, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) →
  98 * n - 14 * max (7 * e - a) 0 ≤ IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D w δ u)
def IsWittSubspaceNeZeroPred52 : Prop := CoreArithmeticNs186 fun {K _} _ _ _ {D} u S _ q => IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d k,
  IsCoreArithmeticExistsPred486 S (q d) (combinatoricsGraphDef_446 D (S.δ d) (q d) u) d → matrixDef_726 D (S.w d) (S.δ d) (q d) u k ≠ 0 →
  0 ≤ IsPolynomialRingsIffPred48 (matrixDef_726 D (S.w d) (S.δ d) (q d) u k) ∧
  (IsPolynomialRingsIffPred48 (matrixDef_726 D (S.w d) (S.δ d) (q d) u k) = 0 → ∀ i, 7 ∣ nat_deg_exists_lem (S.w d) u i)
def IsWittSubspaceIffPred4 : Prop := ConvexMeasureNs1758 fun D u => ∀ w w' δ q, ((∀ g ∈ sum_eq_lem_2612 D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) →
    ∃ g ∈ sum_eq_lem_2612 D δ u, PolynomialRingsNs1248 D w δ u = w g ∧ PolynomialRingsNs1248 D w' δ u = w' g) ∧ sum_eq_lem_2612 D δ u ⊆ combinatoricsGraphDef_446 D δ q u ∧
  ((∀ g ∈ combinatoricsGraphDef_446 D δ q u, (w g ≤ 1 ↔ w' g ≤ 1)) → ∀ k,
    (matrixDef_726 D w δ q u k = 0 ∧ matrixDef_726 D w' δ q u k = 0) ∨ ∃ g ∈ combinatoricsGraphDef_446 D δ q u, matrixDef_726 D w δ q u k = w g ∧ matrixDef_726 D w' δ q u k = w' g)
def IsInfPlaceFinPlaceAbsExistsPred : Prop := CoreArithmeticNs186 fun u S _ _ => Sub u S
def IsWittSubspaceNePred6 : Prop := ConvexMeasureNs1758 fun {K F} _ _ _ D _ => ∀ (S : CoreArithmeticNs212 2 K F D) X (g : F) (r : ℕ) (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ),
  IsCoreArithmeticExistsPred284 S X → S.polynomial_rings_lt_lem_158 g = 1 → (∀ a : K, ¬ S.polynomial_rings_lt_lem_158 (g - algebraMap K F a) < 1) → (∀ i, Odd (k i)) → Odd l →
  (∀ i, S.polynomial_rings_lt_lem_158 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.polynomial_rings_lt_lem_158 (algebraMap K F (c i - c j)) = 1) → 0 < r →
  (∀ d, d ∉ X → (IsPolynomialRingsIffPred48 (S.w d g) < 0 → (l : ℤ) ∣ IsPolynomialRingsIffPred48 (S.w d g)) ∧ ∀ i, 0 < IsPolynomialRingsIffPred48 (S.w d (g - algebraMap K F (c i))) →
    (k i : ℤ) ∣ IsPolynomialRingsIffPred48 (S.w d (g - algebraMap K F (c i)))) → (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l
def IsWittSubspaceExistsPred300 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → Type' u S q I → ConvexMeasureNs1152 u S →
  (∀ d, tensor_liouville_eq_lem D (S.w d) u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) → ∃ σ : Perm (Fin 4), polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ∧
    (I = Set.univ ∨ I = {σ 0, σ 1})
def CoreArithmeticNs62 : Prop := Val fun {K _} _ _ _ D u w δ q => ∀ v, IsPadicValExistsPred D u v → CoreArithmeticNs2162 2 K (combinatoricsGraphDef_446 D δ q u) w δ v →
  ∃ k, w 2 ^ 49 * PolynomialRingsNs1248 D w δ u < matrixDef_726 D w δ q u k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F}
  (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u)
def ArtinGaloisNs28 (k : Fin 4 → ℕ) : Prop := ∀ x d, IsCoreArithmeticExistsPred486 (C.S x) (C.q x d) (combinatoricsGraphDef_446 D ((C.S x).δ d) (C.q x d) u) d →
  ∀ i, (k i : ℤ) ∣ nat_deg_exists_lem ((C.S x).w d) u i
def MatrixLinearGradingNs2 (I : Set (Fin 4)) : Prop := (∃ X, ∀ x, PolynomialRingsNs1248 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u = X) ∧ ∀ x, Type' u (C.S x) (C.q x) I
end

def CoreArithmeticNs3244 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C => (∃ I, MatrixLinearGradingNs2 u C I) ∧ (ArtinGaloisNs28 u C (fun _ => 7) ∨ ∀ x d k,
  matrixDef_726 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) u)
def IsMvpolyPolyLogHeightNeZeroPred2 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C => ∀ I, I.Nonempty → MatrixLinearGradingNs2 u C I → ∃ (σ : Perm (Fin 4)) (x : _),
  ConvexMeasureNs1152 u (C.S x) ∧ polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u ∧ (I = Set.univ ∨ I = {σ 0, σ 1})
def IsWittSubspaceLtPred34 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C => MatrixLinearGradingNs2 u C Set.univ → ∀ (σ : Perm (Fin 4)) x,
  ConvexMeasureNs1152 u (C.S x) → ¬ polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u
def IsWittSubspaceLtPred28 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C => ∀ (σ : Perm (Fin 4)) x, MatrixLinearGradingNs2 u C {σ 0, σ 1} →
  ConvexMeasureNs1152 u (C.S x) → ¬ polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 (u ∘ σ) < tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u
def IsWittSubspaceExistsPred82 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C => MatrixLinearGradingNs2 u C ∅ → (∃ x, ¬ IsCombinatoricsGraphExistsPred20 D (C.S x).polynomial_rings_lt_lem_158 u) →
  ∀ k, IsAbsEqZeroPred28 k → ¬ ArtinGaloisNs28 u C k
def IsWittSubspaceEqPred518 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C => MatrixLinearGradingNs2 u C ∅ → (∀ x, IsCombinatoricsGraphExistsPred20 D (C.S x).polynomial_rings_lt_lem_158 u) →
  ∀ k, IsAbsEqZeroPred28 k → ¬ ArtinGaloisNs28 u C k

def WittSubspaceNs1056 : Prop := IsWittSubspaceExistsPred182 ∧ CoreArithmeticNs134 ∧ SchemesCurvesNs38 ∧ IsWittSubspaceNeZeroPred34
def Loc : Prop := WittSubspaceNs1056 ∧ IsMatrixLinearEqPred ∧ IsWittSubspaceEqPred ∧ IsPrimeSpectrumIdealNormIdealExistsPred34 ∧ WittSubspaceMainNs ∧ IsArtinGaloisIffPred38
def CoreArithmeticNs912 : Prop := Loc ∧ IsWittSubspaceEqPred602 ∧ IsWittSubspaceNePred4 ∧ IsWittSubspaceEqPred696 ∧ IsWittSubspaceEqZeroPred14 ∧ IsInfPlaceFinPlaceAbsExistsPred ∧ IsWittSubspaceLePred176 ∧ IsWittSubspaceNeZeroPred48 ∧ IsWittSubspaceNeZeroPred52 ∧ IsWittSubspaceIffPred4
def IsMatrixLinearEqPred122 : Prop := CoreArithmeticNs134 → SchemesCurvesNs38
def IsMatrixLinearEqPred930 : Prop := WittSubspaceNs1056 → IsMatrixLinearEqPred
def IsWittSubspaceEqPred772 : Prop := WittSubspaceNs1056 → IsMatrixLinearEqPred → IsWittSubspaceEqPred
def IsWittSubspaceEqPred728 : Prop := WittSubspaceNs1056 → IsMatrixLinearEqPred → IsPrimeSpectrumIdealNormIdealExistsPred34
def IsWittSubspaceEqPred1026 : Prop := WittSubspaceNs1056 → IsMatrixLinearEqPred → IsPrimeSpectrumIdealNormIdealExistsPred34 → WittSubspaceMainNs
def IsMatrixLinearEqPred1424 : Prop := WittSubspaceNs1056 → IsMatrixLinearEqPred → IsArtinGaloisIffPred38
def IsWittSubspaceEqPred872 : Prop := IsMatrixLinearEqPred → IsWittSubspaceEqPred602 → IsWittSubspaceNePred4 → IsWittSubspaceEqPred696 → IsWittSubspaceEqZeroPred14 → IsInfPlaceFinPlaceAbsExistsPred
def IsCoreArithmeticEqPred126 : Prop := CoreArithmeticNs12 → WittSubspaceStruct200 → CoreArithmeticNs912 → IsIrredNatDegSumExistsPred (PadicAlgCl 2)
def IsArtinGaloisEqPred240 : Prop := IsIrredNatDegSumExistsPred (PadicAlgCl 2) → IsFinrankCoeffValExistsPred
def IsPolynomialRingsLePred92 : Prop := CoreArithmeticNs3244 → IsMvpolyPolyLogHeightNeZeroPred2 → IsWittSubspaceLtPred34 → IsWittSubspaceLtPred28 → IsWittSubspaceExistsPred82 → IsWittSubspaceEqPred518 → IsWittSubspaceIffPred4 → CoreArithmeticNs62 → IsWittSubspaceEqZeroPred18 ∧ IsWittSubspaceEqZeroPred2
def IsWittSubspaceEqPred1180 : Prop := Loc → IsWittSubspaceEqPred602
def IsWittSubspaceEqPred128 : Prop := Loc → IsWittSubspaceNePred4
def IsWittSubspaceEqPred370 : Prop := Loc → IsWittSubspaceEqPred696
def IsWittSubspaceEqPred1316 : Prop := Loc → IsWittSubspaceEqZeroPred14
def IsWittSubspaceEqPred1498 : Prop := Loc → IsWittSubspaceExistsPred300
def IsWittSubspaceEqPred50 : Prop := Loc → CoreArithmeticNs62
def IsWittSubspaceEqPred1130 : Prop := CoreArithmeticNs912 → CoreArithmeticNs3244
def IsAbelianHeightsEqPred342 : Prop := CoreArithmeticNs912 → IsWittSubspaceExistsPred300 → IsMvpolyPolyLogHeightNeZeroPred2
def IsWittSubspaceEqPred636 : Prop := CoreArithmeticNs912 → IsWittSubspaceLtPred34
def IsWittSubspaceEqPred342 : Prop := CoreArithmeticNs912 → IsWittSubspaceLtPred28
def IsWittSubspaceEqPred1524 : Prop := CoreArithmeticNs912 → IsWittSubspaceNePred6 → IsWittSubspaceExistsPred82
def IsWittSubspaceEqPred1138 : Prop := CoreArithmeticNs912 → IsWittSubspaceNePred6 → IsWittSubspaceEqPred518

theorem matrix_linear_prop_lem_2180 (l : CoreArithmeticNs12) (a1 : WittSubspaceStruct200) (a2 : IsWittSubspaceExistsPred182) (a3 : CoreArithmeticNs134) (polynomial_rings_le_lem_1128 : IsMatrixLinearEqPred122) (polynomial_rings_le_lem_1056 : IsWittSubspaceNeZeroPred34) (mvpoly_poly_eq_lem_1986 : IsMatrixLinearEqPred930)
    (polynomial_rings_eq_lem_4406 : IsWittSubspaceEqPred772) (polynomial_rings_eq_lem_3516 : IsWittSubspaceEqPred728) (polynomial_rings_exists_lem_690 : IsWittSubspaceEqPred1026) (core_arithmetic_le_lem_4402 : IsMatrixLinearEqPred1424) (c1 : IsWittSubspaceEqPred1180) (c2 : IsWittSubspaceEqPred128)
    (matrix_linear_eq_lem_12938 : IsWittSubspaceEqPred370) (combinatoricsGraphDef_634 : IsWittSubspaceEqPred1316) (combinatoricsGraphDef_290 : IsWittSubspaceEqPred872) (d1 : IsWittSubspaceLePred176) (d2 : IsWittSubspaceNeZeroPred48) (d3 : IsWittSubspaceNeZeroPred52)
    (core_arithmetic_le_lem_3474 : IsWittSubspaceIffPred4) (e1 : IsCoreArithmeticEqPred126) (e2 : IsArtinGaloisEqPred240) (f1 : IsWittSubspaceNePred6) (f2 : IsWittSubspaceEqPred1498) (linear_recurrence_eq_lem_228 : IsWittSubspaceEqPred50)
    (g1 : IsWittSubspaceEqPred1130) (g2 : IsAbelianHeightsEqPred342) (coreArithmeticDef_2204 : IsWittSubspaceEqPred636) (artin_galois_eq_lem_10278 : IsWittSubspaceEqPred342)
    (artin_galois_eq_lem_1364 : IsWittSubspaceEqPred1524) (artin_galois_eq_lem_4184 : IsWittSubspaceEqPred1138) (matrix_linear_eq_lem_266 : IsPolynomialRingsLePred92) : IsFinrankCoeffValExistsPred ∧ IsWittSubspaceEqZeroPred18 ∧ IsWittSubspaceEqZeroPred2 :=
  have A : WittSubspaceNs1056 := ⟨a2, a3, polynomial_rings_le_lem_1128 a3, polynomial_rings_le_lem_1056⟩
  have L : Loc := ⟨A, mvpoly_poly_eq_lem_1986 A, polynomial_rings_eq_lem_4406 A (mvpoly_poly_eq_lem_1986 A), polynomial_rings_eq_lem_3516 A (mvpoly_poly_eq_lem_1986 A), polynomial_rings_exists_lem_690 A (mvpoly_poly_eq_lem_1986 A) (polynomial_rings_eq_lem_3516 A (mvpoly_poly_eq_lem_1986 A)), core_arithmetic_le_lem_4402 A (mvpoly_poly_eq_lem_1986 A)⟩
  have G : CoreArithmeticNs912 := ⟨L, c1 L, c2 L, matrix_linear_eq_lem_12938 L, combinatoricsGraphDef_634 L, combinatoricsGraphDef_290 (mvpoly_poly_eq_lem_1986 A) (c1 L) (c2 L) (matrix_linear_eq_lem_12938 L) (combinatoricsGraphDef_634 L), d1, d2, d3, core_arithmetic_le_lem_3474⟩
  ⟨e2 (e1 l a1 G), matrix_linear_eq_lem_266 (g1 G) (g2 G (f2 L)) (coreArithmeticDef_2204 G) (artin_galois_eq_lem_10278 G) (artin_galois_eq_lem_1364 G f1) (artin_galois_eq_lem_4184 G f1) core_arithmetic_le_lem_3474 (linear_recurrence_eq_lem_228 L)⟩

end Arithmetic2.LevelSeven
