import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearNs2202
import Proofs.ArtinGalois.CoreArithmeticNs3662ContCompactNorm
import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinearNs2546

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open Module IntermediateField
open scoped NNReal Classical

def IsMatrixLinearPropPred70 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (t : Ω),
    AbelianHeightsStateNs L F t → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (t : Ω),
    CoreArithmeticValuesNs L t → 2 ≤ genus Ω F → ∀ C : AbelianHeightsStateNs L F t, p L Ω F t C

def IsMatrixLinearPropPred62 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : MatrixLinearNs2202 L), ComplexAnalyticNs64 Ω F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (t : Ω),
    CoreArithmeticValuesNs L t → 2 ≤ genus Ω F → ∀ (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S),
      IsModel X b.1 M → p L Ω F X b.1 S M

def IsMatrixLinearExistsPred186 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C =>
  (∀ b, ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M ∧ C.WittSubspacePointsNs4 b M) ∧ WittSubspaceNs266 C.CoreArithmeticNs3170 ∧
  WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M ∧ ∀ i, ArtinGaloisNs1820 b.1 (M.v i) C.X.x

def IsMvpolyPolyAbsNeZeroPred : Prop := IsMatrixLinearPropPred62 fun _ _ _ _ _ _ _ _ _ _ _ S _ => S.ComplexAnalyticNs122

def SubmoduleStruct74 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (t : Ω),
  CoreArithmeticValuesNs L t → ∀ (b : ArtinGaloisDefsNs6 L t) (w : Valuation F ℝ≥0) (z : F), ArtinGaloisNs1820 b.1 w z → (∀ f, ∃ c, w f = b.1 c) ∧
    (∀ a : Derivation ℤ F F, (∀ c, w (a (algebraMap Ω F c)) ≤ b.1 c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f) ∧
    (∀ W : Submodule Ω F, Module.Finite Ω W → AbelianHeightsNs22 b.1 w W) ∧
    ∃ (S : MatrixLinearNs2202 L) (V : CoreArithmeticNs3360 F S), CoreArithmeticNs1792 b.1 V ∧ ∀ i, V.v i = w ∧ V.z i = z

def IsMatrixLinearExistsPred14 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ _ C =>
  ∀ b, ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M ∧ S.IsMatrixLinearIffPred42 ∧ C.WittSubspacePointsNs4 b M

def IsMatrixLinearExistsPred354 : Prop := IsMatrixLinearPropPred62 fun _ _ _ _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ β ∈ S.coreArithmeticDef_324, ∀ η > 0,
  ∃ m x y c A, MatrixLinearStruct352 X b M β η m x y c A

def WittSubspaceWeightsNs4 : Prop := IsMatrixLinearPropPred62 fun L Ω _ _ _ _ _ _ _ X b S M =>
  (∀ i f, M.v i f ≤ 1 → M.norm_le_lem_972 X 1 (X.D f) i = (S.X i).D (M.red i f)) ∧
  (∀ β x, M.Over x β → x.nat_deg_exists_lem (M.gen X β) = X.K x) ∧
  (∀ β, M.val_le_lem_110 X (-1) β.1 (M.gen X β) = 1 ∧ M.val_le_lem_110 X (-1) (S.matrix_linear_eq_lem_3368 β).1 (M.gen X β) = 1 ∧
    β.2.nat_deg_exists_lem (M.norm_le_lem_972 X (-1) (M.gen X β) β.1 / S.gen β) = 0) ∧
  (∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, IsAbsExistsPred188 X n b q = Finset.univ.sup fun i => M.val_le_lem_110 X n i q) ∧
  (∀ (n : ℤ) (E : SchemesCurvesNs8 Ω _), (∀ x, E x ≠ 0 → M.sp x ∉ S.convexMeasureDef_14) →
    (∀ q ∈ X.R n E, (∀ i, M.val_le_lem_110 X n i q ≤ 1) → M.norm_le_lem_972 X n q ∈ S.CoreArithmeticStepNs2 n (M.push E)) ∧
    (finrank L (S.CoreArithmeticStepNs2 n (M.push E)) ≤ finrank Ω (X.R n E) →
      ∀ y ∈ S.CoreArithmeticStepNs2 n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.val_le_lem_110 X n i q ≤ 1) ∧ M.norm_le_lem_972 X n q = y))

def FinrankSumStruct12 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (n : ℤ) (E : ∀ i, SchemesCurvesNs8 L (S.K i)) (T : Set S.ι),
  (∀ β ∈ S.convexMeasureDef_14, E β.1 β.2 = 0) → (∀ i ∈ T, S.d i = 0 ∧ genus L (S.K i) = 0 ∧ 0 ≤ (E i).deg_ne_lem) →
  (∀ β ∈ S.convexMeasureDef_14, β.1 ∈ T → (S.matrix_linear_eq_lem_3368 β).1 ∉ T) → (∀ i ∉ T, 0 < (n - 1) * S.d i + (E i).deg_ne_lem) →
    Module.Finite L (S.CoreArithmeticStepNs2 n E) ∧ 2 * (finrank L (S.CoreArithmeticStepNs2 n E) : ℤ) = ∑ i, ((2 * n - 1) * S.d i + 2 * (E i).deg_ne_lem)

def IsLinIndepSubmoduleExistsPred6 : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (2 : ℤ),
  MatrixLinearLocalNs (C.ν n) (C.X.R n 0) ∧ MatrixLinearLocalNs (C.hat n) (C.X.R n 0) ∧
  (∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ LinearIndependent Ω e ∧
    (∀ γ i, C.ρ γ (e i) = e i) ∧ WittSubspaceNs60 C.N (C.ν n) e ∧ WittSubspaceNs60 C.N (C.hat n) e) ∧
  (∀ b, ∀ q ∈ C.X.R n 0, C.ν n b q ≤ C.hat n b q ∧
    ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c)) ∧
  ∀ n' ≥ (2 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0,
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q' ∧ C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def MatrixLinearStruct8 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (X : Frame Ω F),
  (∀ (d : Derivation ℤ Ω Ω) (f : F), ∃! a : Derivation ℤ F F, ConvexMeasureNs256 d a ∧ a X.x = f) ∧
  ∃ θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω, (∀ d a, ConvexMeasureNs256 d a → ∀ q : X.R 2 0, sumDef_80 X a q = θ d q) ∧
    (∀ d, θ d = 0 ↔ ∃ a, ConvexMeasureNs256 d a ∧ ∀ P : Place Ω F, P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)) ∧
    (IsMatrixLinearEqZeroPred32 X → ∀ y : Place Ω F, ∃ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), ConvexMeasureNs256 d a ∧ y.nat_deg_exists_lem (a y.polynomial_rings_exists_lem_18) = -1 ∧
      ∀ P : Place Ω F, P ≠ y → P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)) ∧
    ∀ (j : F ≃+* F) (σ : Ω ≃+* Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ d d' : Derivation ℤ Ω Ω,
      (∀ c, d' (σ c) = σ (d c)) → ∀ q q' : X.R 2 0, q'.1 = j q.1 * X.D (j X.x) ^ 2 → θ d' q' = σ (θ d q)

def IsMatrixLinearEqZeroPred38 : Prop := IsMatrixLinearPropPred70 fun L Ω _ _ _ _ _ _ _ _ C => ∀ b (d : Derivation ℤ Ω Ω) a, ConvexMeasureNs256 d a →
  ((∀ c, b.1 (d c) ≤ b.1 c) ∨
    (C.CoreArithmeticNs3170 b ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (d c) ≤ 1)) →
    ∀ q ∈ C.X.R 2 0, b.1 (sumDef_80 C.X a q) ≤ C.ν 2 b q

def CoreArithmeticNs3874 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (b : ArtinGaloisDefsNs6 L t) (d : Derivation ℤ Ω Ω) (u : Ω), (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
    u ≠ 0 → b.1 u < 1 → b.1 (d u) ≤ b.1 u → (∀ c, b.1 (d c) ≤ b.1 c) ∧
      ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → ∀ c, c ≠ 0 →
        ∃ ρ : ℚ, matrixLinearDef_900 (b.1 c) = ρ * matrixLinearDef_900 (b.1 u) ∧ b.1 (d c / c - ρ) < 1)

def IsMatrixLinearEqPred1982 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C =>
  ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => delta L C.X b.1) ∧
  (∀ (b : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M → S.IsMatrixLinearIffPred42 → delta L C.X b.1 = M.matrix_linear_eq_lem_60) ∧
  ∀ n ≥ (2 : ℤ), submoduleDef_78 (C.ν n) (C.X.R n 0) = C.la + n * (n - 1) / 2 * C.matrixLinearDef_800

def Positivity : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => 0 ≤ C.matrixLinearDef_800 ∧ 0 ≤ C.deriv_eq_zero_lem ∧
  (∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), IsFinrankSubmoduleLePred8 (C.ν n) (C.X.R n 0) (ε * n + c)) ∧
  ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, q ≠ 0 → (2 * genus Ω F - 2) * submoduleDef_186 (C.ν n) q ≤ n * C.matrixLinearDef_800

def IsMatrixLinearPropPred54 (L : Type) {Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F)
    (b : Valuation Ω ℝ≥0) (p : ℝ) : Prop := ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel X b M ∧ S.IsMatrixLinearIffPred42 ∧
  ((∃ τ : S.CoreArithmeticNs3758 → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.coreArithmeticDef_324 with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.coreArithmeticDef_324, (2 * τ β - τ β ^ 2) * M.log_card_sum_le_lem β / 2) ∨
  ∃ β ∈ S.coreArithmeticDef_324, genus L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * M.log_card_sum_le_lem β)

def WittSubspaceWeightsNs : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => 10 ^ 12 ≤ genus Ω F → IsMatrixLinearEqZeroPred32 C.X →
  ∀ p : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 p → (∀ b, IsMatrixLinearPropPred54 L C.X b.1 (p b)) → integrable_integral_eq_of_tendsto_lem p ≤ (1 + 1 / 1000) * C.matrixLinearDef_800 + C.deriv_eq_zero_lem / 1000

structure MatrixLinearStruct108 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} (C : AbelianHeightsStateNs L F t)
    {r : ℕ} (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω) (a₀ : Derivation ℤ F F)
    (a : Fin r → Derivation ℤ F F) : Prop where
  card : r + 4 = 3 * genus Ω F
  mvpolyPolyDerivDef_50 : d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0
  core_arithmetic_prop_lem_170 : ∀ i, d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c'
  lift : ConvexMeasureNs256 d₀ a₀ ∧ ∀ i, ConvexMeasureNs256 (d i) (a i)
  inj : ∀ q ∈ C.X.R 2 0, sumDef_80 C.X a₀ q = 0 → (∀ i, sumDef_80 C.X (a i) q = 0) → q = 0

def CoreArithmeticNs172.matrix_linear_eq_of_ideal_lem {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : CoreArithmeticNs172 L t) : ℝ :=
  integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => 1 - b.tensor_liouville_prop_lem_2 N) - 2

def Count2 : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ genus Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, MatrixLinearStruct108 C d₀ d a₀ a → 0 ≤ C.N.matrix_linear_eq_of_ideal_lem ∧ C.matrixLinearDef_800 ≤ 20 * C.N.matrix_linear_eq_of_ideal_lem ∧
    -(10 ^ 18 * C.N.matrix_linear_eq_of_ideal_lem) ≤ submoduleDef_78 (C.hat 2) (.span Ω {q | q ∈ C.X.R 2 0 ∧ sumDef_80 C.X a₀ q = 0}) ∧
    ∀ b i, ∀ q ∈ C.X.R 2 0, sumDef_80 C.X a₀ q = 0 → b.1 (sumDef_80 C.X (a i) q) ≤ C.ν 2 b q

def Core : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => 10 ^ 20 ≤ genus Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, MatrixLinearStruct108 C d₀ d a₀ a →
  (∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ c ∈ C.N.1, σ c = c) →
    genus Ω F ≤ 10 ^ 30 * finrank L⟮t⟯ C.N.1

def ConvexMeasureNs48 : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], ArtinGaloisNs1996 Ω F g →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    CoreArithmeticValuesNs L t → ∀ (N : CoreArithmeticNs172 L t) (φ : absDef_170 Ω F →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

end Arithmetic2.CoreArithmeticNs3662
