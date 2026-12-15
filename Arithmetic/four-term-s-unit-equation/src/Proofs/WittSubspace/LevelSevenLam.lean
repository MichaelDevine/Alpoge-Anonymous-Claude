import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section
namespace Arithmetic2.LevelSeven
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Equiv

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
def lam : F := artinGaloisDef_26 D (u 1 / u 3)
def artinGaloisDef_970 : F := artinGaloisDef_26 D (u 0 / u 1) / lam D u
def mvpolyPolyDef_1070 : F := combinatoricsGraphDef_306 D δ (u 0 / u 1) (u 1 / u 3) / lam D u
def IsAbsPropPred2 (c : F) : F := artinGaloisDef_970 D u + D (artinGaloisDef_970 D u) / lam D u + c * artinGaloisDef_970 D u ^ 2
def absDef_186 (c : F) : F := δ (artinGaloisDef_970 D u) - δ (u 1 / u 3) / (u 1 / u 3) * D (artinGaloisDef_970 D u) / lam D u + c * artinGaloisDef_970 D u * 2 * mvpolyPolyDef_1070 D δ u
def deriv_dvd_lem : F := mvpolyPolyMvpolyDef D u (fun i => D (D (u i))) 0
def core_arithmetic_eq_lem_22340 : Fin 4 → F := u ∘ (if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) ∘
  (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))
def polynomialRingsDef_754 : Γ := w (u 0 * u 1 * u 3 * IsAbsPropPred2 D u (if w (u 0) < w (u 1) then 1 / 7 else 1) ^ 4 / u 2 ^ 3)
def IsWittSubspaceLtPred50 : Γ := w (u 0 * u 1 * absDef_186 D δ u (if w (u 0) < w (u 1) then 1 / 7 else 0) ^ 4) / norm_le_lem w u ^ 2
def submoduleDef_176 : Γ := if w (u 2) = w (u 3) then polynomialRingsDef_754 D w (core_arithmetic_eq_lem_22340 w u) else polynomialRingsDef_754 D w (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u))
def wittSubspaceDef_750 : Γ := IsWittSubspaceLtPred50 D w δ (core_arithmetic_eq_lem_22340 w u)
def polynomialRingsDef_766 : Γ := max (wittSubspaceDef_750 D w δ u) (wittSubspaceDef_750 D w δ (core_arithmetic_prop_lem_170 u))
def MatrixLinearNs2836 (Θ : Γ) : Prop := w (u 3) = norm_le_lem w u → Θ ≤ w (u 1 / u 3) ∧
  w ((u 0 + u 1) / u 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
  w (u 0 / u 1 * artinGaloisDef_970 D u ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (u 1 / u 3) ^ 3) (Θ ^ 7) ∧
  w ((u 0 / u 1) ^ 2 * mvpolyPolyDef_1070 D δ u ^ 14) ≤ max (w 2 ^ 7) (w (u 0 / u 1) ^ 2) ∧
  if w (u 0 + u 1) < w (u 1) then w (u 1 * combinatoricsGraphDef_558 D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3) else w (u 1 / u 3) = Θ
def One (L Θ : Γ) : Prop := w (lam D (core_arithmetic_eq_lem_22340 w u)) = L ∧ w (u 0 + u 1) < norm_le_lem w u ∧
  MatrixLinearNs2836 D w δ (core_arithmetic_eq_lem_22340 w u) Θ ∧ MatrixLinearNs2836 D w δ (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)) Θ
def IsAbsProdExistsPred2 : Set F := ArtinGaloisStruct12 u ∪ {g | (∃ i j, g = artinGaloisDef_26 D (u i / u j)) ∨ g = deriv_dvd_lem D u ^ 4 ∨ g = (∏ i, u i) ^ 3}
def wittSubspaceDef_4 : Set F := IsPolynomialRingsLePred30 100 (complex_analytic_eq_lem_98 D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
  mvpolyPolyDef_1070 D δ (u ∘ σ) :: combinatoricsGraphDef_558 D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c => [IsAbsPropPred2 D (u ∘ σ) c, absDef_186 D δ (u ∘ σ) c])
variable (K) in
def IsPadicValExistsPred2 (r : ℤ) (v : Valuation F Γ) : Prop := Place K v ∧ (∃ t, IsPolynomialRingsIffPred48 (v t) ≠ 0) ∧
  ∃ (n : Fin 4 → ℚ) (σ : Perm (Fin 4)), (∀ i, n i ≠ 0 ∧ v (u i - n i) < 1) ∧
    r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 0)) ∧ r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 1))
variable {D} (S : CoreArithmeticNs212 2 K F D)
def IsCoreArithmeticNeZeroPred28 (L Θ : Γ) : Prop := L ≠ 0 ∧ IsPolynomialRingsIffPred48 L = 0 ∧ Θ ≠ 0 ∧ IsPolynomialRingsIffPred48 Θ = 0 ∧ Θ ≤ S.polynomial_rings_lt_lem_158 2 ∧ One D S.polynomial_rings_lt_lem_158 S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def IsCoreArithmeticLePred266 (Θ : Γ) : Prop := submoduleDef_176 D S.polynomial_rings_lt_lem_158 u ≤ S.polynomial_rings_lt_lem_158 8 ^ 4 * Θ ^ 2 ∧ ∀ d, submoduleDef_176 D (S.w d) u ≤ S.polynomial_rings_lt_lem_158 8 ^ 4 * Θ ^ 2
def IsWittSubspaceLePred160 (Θ : Γ) : Prop := S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u ∧ ∀ d, polynomialRingsDef_766 D (S.w d) (S.δ d) u ≤ polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u
end

def CombinatoricsGraphNs340.mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T T' : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) (h : ∀ δ q, T' δ q ⊆ T δ q) : CombinatoricsGraphNs340 D B T' :=
  { C with
    kinds := fun x d => (C.kinds x d).imp_right (Or.imp_right fun ⟨v, a, b, c, e, f⟩ =>
      ⟨v, a, b, c, e, fun g hg => f g (h _ _ hg)⟩)
    edge := fun e e' he => have ⟨a, b, l, c, f⟩ := C.edge e e' he
      ⟨a, b, l, c, fun g hg => f g (h _ _ hg)⟩
    marks := fun v core_arithmetic_eq_lem_15176 hb => have ⟨x, d, a, b⟩ := C.marks v core_arithmetic_eq_lem_15176 hb
      ⟨x, d, fun g hg => a g (h _ _ hg), b⟩ }

def IsSumExistsPred52 : Prop := ConvexMeasureNs1758 fun {K _} _ _ _ D u => IsDerivNormExistsPred D → IsCoreArithmeticEqPred1530 D → IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, IsPadicValExistsPred2 K u 1 v → ∀ v', Place K v' → (∃ t, IsPolynomialRingsIffPred48 (v' t) = 1) → ∑ i, nat_deg_exists_lem v' u i ∣ 8 ∨ ∀ i, nat_deg_exists_lem v' u i = 0
def IsWittSubspaceEqZeroPred12 : Prop := ConvexMeasureNs1758 fun {K _} _ _ _ D u => IsCoreArithmeticEqPred1530 D → IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ IsPadicValExistsPred2 K u 7 v

def IsMatrixLinearPropPred20 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    CoreArithmeticNs212 2 K F D → Γ → Prop) : Prop :=
  ConvexMeasureNs1758 fun {K F} _ _ _ D u => ∀ (S : CoreArithmeticNs212 2 K F D) L Θ, IsCoreArithmeticNeZeroPred28 u S L Θ → P u S Θ
def IsWittSubspacePropPred20 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type}, (Fin 4 → F) →
    (V → CoreArithmeticNs212 2 K F D) → Γ → Prop) : Prop :=
  ConvexMeasureNs1758 fun {K _} _ _ _ D u => IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, IsAbsProdExistsPred2 D u ⊆ B →
    ∀ (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) L Θ, (∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ) → P u C.S Θ

def IsMatrixLinearLePred32 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C => MatrixLinearGradingNs2 u C ∅ ∧ ∀ x d k,
  matrixDef_726 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) u
def IsNormIntegralExistsPred : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {_} u {_} C => ∀ x d, matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) u ≤ (C.S x).w d 2 →
  ∃ L Θ, ∀ y, IsCoreArithmeticNeZeroPred28 u (C.S y) L Θ
def IsWittSubspaceLePred150 : Prop := IsMatrixLinearPropPred20 fun {_ _} _ _ _ {D} u S Θ =>
  (∀ d, matrixLinearDef_900 (max (submoduleDef_176 D (S.w d) u) (S.polynomial_rings_lt_lem_158 8 ^ 4 * Θ ^ 2)) = matrixLinearDef_900 (max (submoduleDef_176 D S.polynomial_rings_lt_lem_158 u) (S.polynomial_rings_lt_lem_158 8 ^ 4 * Θ ^ 2))) ∧
  (S.polynomial_rings_lt_lem_158 8 ^ 4 * Θ ^ 2 < submoduleDef_176 D S.polynomial_rings_lt_lem_158 u → (∀ d, submoduleDef_176 D (S.w d) u ≤ submoduleDef_176 D S.polynomial_rings_lt_lem_158 u) → ∀ d, submoduleDef_176 D (S.w d) u = submoduleDef_176 D S.polynomial_rings_lt_lem_158 u)
def IsCoreArithmeticExistsPred402 : Prop := IsMatrixLinearPropPred20 fun {_ _} _ _ _ {D} u S Θ => IsCoreArithmeticLePred266 u S Θ → (ConvexMeasureNs1152 u S → S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ IsPolynomialRingsIffPred48 Y = 0 ∧ Y < max (polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, core_arithmetic_prop_lem_170 u],
    matrixLinearDef_900 (max (wittSubspaceDef_750 D (S.w d) (S.δ d) b) Y) = matrixLinearDef_900 (max (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b) Y)
def IsCoreArithmeticMemPred58 : Prop := IsMatrixLinearPropPred20 fun {_ _} _ _ _ {D} u S Θ => IsCoreArithmeticLePred266 u S Θ → IsWittSubspaceLePred160 u S Θ → ¬ ConvexMeasureNs1152 u S → ∀ b ∈ [u, core_arithmetic_prop_lem_170 u],
  wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u → ∀ d, wittSubspaceDef_750 D (S.w d) (S.δ d) b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u
def IsCoreArithmeticExistsPred312 : Prop := IsMatrixLinearPropPred20 fun {_ _} _ _ _ {D} u S Θ => IsCoreArithmeticLePred266 u S Θ → IsWittSubspaceLePred160 u S Θ → ConvexMeasureNs1152 u S →
  ∃ b ∈ [u, core_arithmetic_prop_lem_170 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ wittSubspaceDef_750 D (S.w d) (S.δ d) b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u
def IsWittSubspaceNeZeroPred28 : Prop := IsMatrixLinearPropPred20 fun {K _} _ _ _ {D} u S _ => IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  IsCoreArithmeticExistsPred486 S q (wittSubspaceDef_4 D (S.δ d) u) d → 0 ≤ IsPolynomialRingsIffPred48 (submoduleDef_176 D (S.w d) u) ∧ ∀ b ∈ [core_arithmetic_eq_lem_22340 (S.w d) u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)],
    IsPolynomialRingsIffPred48 (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D (S.w d) (S.δ d) b) ∧
    (8 ∣ IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1)) → 0 ≤ IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1 * artinGaloisDef_970 D b ^ 8)) ∧
      0 ≤ IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1 * mvpolyPolyDef_1070 D (S.δ d) b ^ 8))) ∧ (IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1)) ≠ 0 →
    (IsWittSubspaceLtPred50 D (S.w d) (S.δ d) b ≠ 0 → IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D (S.w d) (S.δ d) b) = 0 → IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1)) = 8 ∧
      IsWittSubspaceLtPred50 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (artinGaloisDef_970 D b * mvpolyPolyDef_1070 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2) ∧
      submoduleDef_176 D (S.w d) u = S.w d (b 0 * b 1 * (artinGaloisDef_970 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
    (submoduleDef_176 D (S.w d) u ≠ 0 → IsPolynomialRingsIffPred48 (submoduleDef_176 D (S.w d) u) = 0 → IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1)) = 8 ∧
      submoduleDef_176 D (S.w d) u = S.w d (b 0 * b 1 * (artinGaloisDef_970 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)))
def IsProdNeZeroPred : Prop := IsWittSubspacePropPred20 fun {_ _} _ _ _ {D _} u S Θ => (∀ x, IsCoreArithmeticLePred266 u (S x) Θ) ∨
  (deriv_dvd_lem D u ≠ 0 ∧ D (deriv_dvd_lem D u ^ 4 / (∏ i, u i) ^ 3) = 0 ∧ ∀ x, (S x).polynomial_rings_lt_lem_158 2 ^ 7 < Θ)
def IsCoreArithmeticExistsPred202 : Prop := IsWittSubspacePropPred20 fun u S Θ => ¬ ∀ x, IsCoreArithmeticLePred266 u (S x) Θ
def Count2 : Prop := ConvexMeasureNs1758 fun {K _} _ _ _ D u => IsDerivNormExistsPred D → IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) → deriv_dvd_lem D u ≠ 0 →
  D (deriv_dvd_lem D u ^ 4 / (∏ i, u i) ^ 3) = 0 → ∀ v, Place K v → (∃ t, IsPolynomialRingsIffPred48 (v t) = 1) →
    ∑ i, nat_deg_exists_lem v u i ∣ 8 ∨ ∀ i, nat_deg_exists_lem v u i = 0

def IsWittSubspaceEqPred364 : Prop := CoreArithmeticNs3244 → IsMvpolyPolyLogHeightNeZeroPred2 → IsWittSubspaceLtPred34 → IsWittSubspaceLtPred28 → IsWittSubspaceExistsPred82 → IsWittSubspaceEqPred518 → IsMatrixLinearLePred32
def IsWittSubspaceEqPred340 : Prop := CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsNormIntegralExistsPred
def IsWittSubspaceEqPred1068 : Prop := IsWittSubspaceLePred150 → IsWittSubspaceNeZeroPred28 → IsProdNeZeroPred
def IsCoreArithmeticEqPred2766 : Prop := IsCoreArithmeticExistsPred402 → IsCoreArithmeticMemPred58 → IsCoreArithmeticExistsPred312 → IsWittSubspaceNeZeroPred28 → IsCoreArithmeticExistsPred202
def IsMatrixLinearEqPred1814 : Prop := IsNormIntegralExistsPred → IsProdNeZeroPred → IsCoreArithmeticExistsPred202 → Count2 → IsSumExistsPred52 ∧ IsWittSubspaceEqZeroPred12

end Arithmetic2.LevelSeven
