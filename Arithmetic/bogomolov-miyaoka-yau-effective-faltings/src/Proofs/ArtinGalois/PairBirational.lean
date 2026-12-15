import Proofs.MatrixLinear.PairWittSubspaceNs64

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def Birational : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (E : SchemesCurvesNs8 k F)
  (U : Submodule k F), U ≤ matrixDef_200 k E → E.deg_ne_lem + 2 < 2 * finrank k U → 2 ≤ finrank k U →
    adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} = ⊤

def IsSchemesCurvesEqPred78 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [MatrixLinearNs232 k F]
  [MatrixLinearNs232 k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), ConvexMeasureIndexNs2 X X' g U →
  2 * g + 1 < finrank k U → ∃ n : ℕ, ∃ p ∈ U ^ n, p.1 ≠ 0 ∧ p.2 = 0

def CoreArithmeticNs24 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [MatrixLinearNs232 k F]
  [MatrixLinearNs232 k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), ConvexMeasureIndexNs2 X X' g U →
  2 * g + 1 < finrank k U → ∀ E E', U.map (.fst k F F') ≤ matrixDef_200 k E → WittSubspaceNs64 (U.map (.snd k F F')) E' →
    ∃ U₁ ≤ U, ∃ E₁ : SchemesCurvesNs8 k F, finrank k U₁ + 1 = finrank k U ∧ E₁.deg_ne_lem + 1 = E.deg_ne_lem ∧
      U₁.map (.fst k F F') ≤ matrixDef_200 k E₁ ∧ WittSubspaceNs64 (U₁.map (.snd k F F')) E'

def FinrankSubmoduleStruct14 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ), U ≤ X.R 2 0 → 3 * genus k F ≤ finrank k U + c + 3 → c + 4 ≤ genus k F →
    ∃ E, WittSubspaceNs64 U E ∧ 4 * (genus k F : ℤ) - 4 - c ≤ E.deg_ne_lem ∧ E.deg_ne_lem ≤ 4 * (genus k F : ℤ) - 4

def CoreArithmeticNs1128 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (U : Submodule k F)
  (E E₀ : SchemesCurvesNs8 k F), WittSubspaceNs64 U E → 2 ≤ finrank k U → ∃ s ∈ U, ∃ s' ∈ U, ∃ Γ : Finset (Place k F), s ≠ 0 ∧ s' ≠ 0 ∧
    (Γ.card : ℤ) = E.deg_ne_lem ∧ ∀ P ∈ Γ, E₀ P = 0 ∧ P.nat_deg_exists_lem s = 1 ∧ P.nat_deg_exists_lem s' = 0

def ArtinGaloisNs790 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ) (Γ : Finset (Place k F)), U ≤ X.R 2 0 → 3 * genus k F ≤ finrank k U + c + 3 →
  100 ≤ genus k F → Γ.card ≤ 4 * genus k F → (∀ P ∈ Γ, X.K P = 0) →
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W, (∀ P ∈ Γ, P.suppSumProdDef 0 w) ∧
      ((∀ P ∈ Γ, P.suppSumProdDef 1 w) → w = 0)

def TowerConstants : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (s s' : F)
  (Γ : Finset (Place k F)) (W : Submodule k F) (n : ℕ), s ≠ 0 → s' ≠ 0 → (∀ P ∈ Γ, P.nat_deg_exists_lem s = 1 ∧ P.nat_deg_exists_lem s' = 0) →
  Module.Finite k W → (∀ w ∈ W, (∀ P ∈ Γ, P.suppSumProdDef 0 w) ∧ ((∀ P ∈ Γ, P.suppSumProdDef 1 w) → w = 0)) →
    (n + 1) * finrank k W ≤ finrank k (Submodule.span k {s, s'} ^ n * W : Submodule k F)

def FinrankSubmoduleStruct8 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F)
  (U U₁ : Submodule k F) (c : ℕ) (E : SchemesCurvesNs8 k F), U ≤ X.R 2 0 → U₁ ≤ U → 3 * genus k F ≤ finrank k U + c + 3 →
  100 ≤ genus k F → WittSubspaceNs64 U₁ E → 2 ≤ finrank k U₁ → 4 * (genus k F : ℤ) - 4 - c ≤ E.deg_ne_lem →
  E.deg_ne_lem ≤ 4 * (genus k F : ℤ) - 4 →
    96 * (4 * (genus k F : ℤ) - 4 - 26 * c) ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F)

def FinrankSubmoduleStruct18 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [MatrixLinearNs232 k F]
  [MatrixLinearNs232 k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), ConvexMeasureIndexNs2 X X' g U →
  ∀ c, 3 * g ≤ finrank k U + c + 3 → 100 * c ≤ g → 1000 ≤ g → 400 * g ≤ finrank k (U ^ 100 : Submodule k _)

def ConvexMeasureNs : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F) (σ : k ≃+* k),
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : MatrixLinearNs232 k F') (X' : Frame k F') (j : F ≃+* F'),
    (∀ c, j (algebraMap k F c) = algebraMap k F' (σ c)) ∧ genus k F' = genus k F ∧
      ∀ n q, q ∈ X.R n 0 ↔ j q ∈ X'.R n 0

def IsSubadditiveTensorNorm : Prop := ∀ (Ω V V' V'' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  [AddCommGroup V''] [Module Ω V''] (b : Valuation Ω ℝ≥0) (A : Set V),
  (∀ (ν : V' → ℝ≥0) (W' : Submodule Ω V') (f : V →ₗ[Ω] V') (s : ℝ≥0), AbelianHeightsNs22 b ν W' → (∀ v ∈ A, f v ∈ W' ∧ ν (f v) ≤ s) →
    ∀ v ∈ Submodule.span Ω A, ν (f v) ≤ s * expDef_2 b A v) ∧
  (∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ v ∈ A, ∃ c : Fin r → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • e i) → MatrixLinearNs1310 b (expDef_2 b A) e) ∧
  (∀ A₁ : Set V, A ⊆ A₁ → ∀ v ∈ Submodule.span Ω A, expDef_2 b A₁ v ≤ expDef_2 b A v) ∧
  ∀ (A' : Set V') (A'' : Set V'') (f : V →ₗ[Ω] V' →ₗ[Ω] V''), (∀ v ∈ A, ∀ v' ∈ A', f v v' ∈ A'') →
    ∀ v ∈ Submodule.span Ω A, ∀ v' ∈ Submodule.span Ω A', expDef_2 b A'' (f v v') ≤ expDef_2 b A v * expDef_2 b A' v'

def FinrankStruct2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ N : CoreArithmeticNs172 L t,
  (∀ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) → ConvexMeasureNs18 (IsMatrixLinearMemPred78 N σ)) ∧ (finrank L⟮t⟯ N.1 = 1 → N.matrix_linear_eq_of_ideal_lem = -2) ∧
  (finrank L⟮t⟯ N.1 ≠ 1 →
    ∃ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) ∧ N.matrix_linear_eq_of_ideal_lem + 2 ≤ finrank L⟮t⟯ N.1 * integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N σ))

def CutOutInWeight : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ (V : Type) [AddCommGroup V]
  [Module Ω V] (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V), MatrixLinearLocalNs ν W →
  (∀ a ε : ℝ, 0 < ε → 0 ≤ a → (∀ W' ≤ W, submoduleDef_78 ν W' ≤ 0) →
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - submoduleDef_78 ν W ∧ IsFinrankSubmoduleLePred8 ν U (a + ε)) ∧
  (∀ ν' a, MatrixLinearLocalNs ν' W → (∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) → IsFinrankSubmoduleLePred8 ν W a → IsFinrankSubmoduleLePred8 ν' W a) ∧
  (∀ a : ℝ, (∀ v ∈ W, v ≠ 0 → submoduleDef_186 ν v ≤ a) → submoduleDef_78 ν W ≤ finrank Ω W * a) ∧ submoduleDef_78 ν (⊥ : Submodule Ω V) = 0

def ArtinGaloisNs4 : Prop := IsMatrixLinearPropPred82 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  LinearIndependent Ω (j ∘ e) ∧ MatrixLinearLocalNs ν' (.span Ω (Set.range (j ∘ e))) ∧
  submoduleDef_78 ν' (.span Ω (Set.range (j ∘ e))) = submoduleDef_78 ν (.span Ω (Set.range e)) ∧
  (∀ v, v ∈ Submodule.span Ω (Set.range e) ↔ j v ∈ Submodule.span Ω (Set.range (j ∘ e))) ∧
  (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → submoduleDef_186 ν' (j v) = submoduleDef_186 ν v) ∧
  ∀ N' : CoreArithmeticNs172 L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 → WittSubspaceNs60 N' ν e ∧ WittSubspaceNs60 N' ν' (j ∘ e)

def IsSubmoduleExpLePred2 : Prop := IsMatrixLinearPropPred82 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e => ∀ b,
  Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) = both Ω j e ∧ AbelianHeightsNs22 b.1 (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e) ∧
  drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e) = r * IsMatrixLinearMemPred78 N σ b ∧
  ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ matrixLinearDef_206 N σ j ν ν' e b p ∧
    Real.exp (-IsMatrixLinearMemPred78 N σ b) * matrixLinearDef_206 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0)

def IsFinrankSubmoduleNeZeroPred : Prop := IsMatrixLinearPropPred82 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  MatrixLinearLocalNs (matrixLinearDef_206 N σ j ν ν' e) (both Ω j e) ∧
  submoduleDef_78 (matrixLinearDef_206 N σ j ν ν' e) (both Ω j e) = 2 * submoduleDef_78 ν (.span Ω (Set.range e)) - r * integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N σ) ∧
  ∀ J ≤ both Ω j e, ∀ a : ℝ, (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → submoduleDef_186 ν v ≤ a) →
    submoduleDef_78 (matrixLinearDef_206 N σ j ν ν' e) J + (finrank Ω J - r : ℝ) * integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N σ) ≤ finrank Ω J * a

def PlaquetteModels : Prop := IsMatrixLinearPropPred82 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  (∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) →
  2 * submoduleDef_78 ν (.span Ω (Set.range e)) ≤ submoduleDef_78 (matrixLinearDef_206 N σ j ν ν' e) (.span Ω (Set.range fun i => (e i, j (e i)))) ∧
  ∀ W' ≤ Submodule.span Ω (Set.range fun i => (e i, j (e i))), submoduleDef_78 (matrixLinearDef_206 N σ j ν ν' e) W' ≤ 0

def Dual : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, MatrixLinearStruct108 C d₀ d a₀ a →
  ∃ e : Fin r → F, LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = .span Ω {q | q ∈ C.X.R 2 0 ∧ sumDef_80 C.X a₀ q = 0} ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ c : Fin r → Ω, ∑ l, c l • e l ∈ C.X.R 2 0 ∧ sumDef_80 C.X a₀ (∑ l, c l • e l) = 0 ∧
      ∀ i, sumDef_80 C.X (a i) (∑ l, c l • e l) = c i

def IsLinIndepSubmoduleIffPred : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (F' : Type) [Field F'] [Algebra Ω F']
  (j : F ≃+* F'), (∃ c ∈ C.N.1, σ c ≠ c) → (∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) →
  ∃ ν' : ℤ → ArtinGaloisDefsNs6 L t → F' → ℝ≥0,
  (∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → PolynomialRingsNs2126 C.N σ j.toAddEquiv (C.hat n) (ν' n) e ∧
      ∀ q, q ∈ linear_recurrence_le_lem C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q) ∧
  ∀ (r : ℕ) (e : Fin r → F) (U : Submodule Ω (F × F')) (a : ℝ), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R 2 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → U ≤ both Ω j.toAddEquiv e → IsFinrankSubmoduleLePred8 (matrixLinearDef_206 C.N σ j.toAddEquiv (C.hat 2) (ν' 2) e) U a →
    ∀ n : ℕ, ∃ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f ∧
      Submodule.span Ω (Set.range f) = C.X.R (2 * (n + 1)) 0 ∧ (∀ γ i, C.ρ γ (f i) = f i) ∧
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
      IsFinrankSubmoduleLePred8 (matrixLinearDef_206 C.N σ j.toAddEquiv (C.hat (2 * (n + 1))) (ν' (2 * (n + 1))) f) (U ^ (n + 1)) ((n + 1) * a)

def IsArtinGaloisEqPred490 : Prop := LinearRecurrenceNs64 → Birational
def PolynomialRingsBoundsNs4 : Prop := LinearRecurrenceNs64 → Birational → IsSchemesCurvesEqPred78
def AbelianHeightsNs546 : Prop := LinearRecurrenceNs64 → IsSchemesCurvesEqPred78 → CoreArithmeticNs24
def IsArtinGaloisEqPred1244 : Prop := LinearRecurrenceNs64 → FinrankSubmoduleStruct14
def IsArtinGaloisEqPred710 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs1128
def IsArtinGaloisEqPred564 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs790
def IsArtinGaloisEqPred550 : Prop := LinearRecurrenceNs64 → TowerConstants
def ArtinGaloisNs2582 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs1128 → ArtinGaloisNs790 → TowerConstants → FinrankSubmoduleStruct8
def IsArtinGaloisEqPred1692 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs24 → FinrankSubmoduleStruct14 → FinrankSubmoduleStruct8 → FinrankSubmoduleStruct18
def IsArtinGaloisEqPred478 : Prop := LinearRecurrenceNs64 → ConvexMeasureNs
def IsArtinGaloisEqPred652 : Prop := IsSubadditiveTensorNorm
def IsArtinGaloisEqPred1858 : Prop := LinearRecurrenceNs64 → DegStruct10 → FinrankStruct2
def IsArtinGaloisEqPred1278 : Prop := DegStruct10 → CutOutInWeight
def IsArtinGaloisEqPred1234 : Prop := DegStruct10 → ArtinGaloisNs4
def IsArtinGaloisEqPred992 : Prop := DegStruct10 → IsSubadditiveTensorNorm → ArtinGaloisNs4 → IsSubmoduleExpLePred2
def IsArtinGaloisEqPred602 : Prop := DegStruct10 → FinrankStruct2 → CutOutInWeight → ArtinGaloisNs4 → IsSubmoduleExpLePred2 → IsFinrankSubmoduleNeZeroPred
def IsArtinGaloisEqPred418 : Prop := DegStruct10 → IsSubadditiveTensorNorm → FinrankStruct2 → CutOutInWeight → ArtinGaloisNs4 → IsSubmoduleExpLePred2 → IsFinrankSubmoduleNeZeroPred → PlaquetteModels
def IsArtinGaloisEqPred162 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → Dual
def IsArtinGaloisEqPred72 : Prop := LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → IsSubadditiveTensorNorm → CutOutInWeight → ArtinGaloisNs4 → IsSubmoduleExpLePred2 → IsFinrankSubmoduleNeZeroPred → IsLinIndepSubmoduleIffPred
def IsArtinGaloisEqPred580 : Prop := LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → Positivity → Count2 → FinrankSubmoduleStruct18 → ConvexMeasureNs → FinrankStruct2 → CutOutInWeight →
  ArtinGaloisNs4 → IsFinrankSubmoduleNeZeroPred → PlaquetteModels → Dual → IsLinIndepSubmoduleIffPred → Core

end Arithmetic2.CoreArithmeticNs3662.Pair
