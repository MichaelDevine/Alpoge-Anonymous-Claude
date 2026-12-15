import Proofs.ArtinGalois.CoreArithmeticNs3662ContCompactNorm
import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGalois748

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField Module
open scoped NNReal

def SubmoduleStruct8 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W W' : Submodule Ω V), AbelianHeightsNs22 b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      MatrixLinearNs1310 b ν (Fin.append e e')

def MatrixDetSumStruct4 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), MatrixLinearNs1310 b ν e →
    convex_measure_eq_lem_7024 Ω ν (fun i => ∑ j, g i j • e j) = b g.det

def SubmoduleSumStruct8 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ MatrixLinearNs1310 b ν e ∧ MatrixLinearNs1310 b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, matrixLinearDef_900 (b (c i))

def SubmoduleStruct62 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b ν' W → AbelianHeightsNs22 b (ν ⊔ ν') W

def SubmoduleStruct18 : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
  [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V),
    AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b (coreArithmeticDef_68 ν f W) (W.map f) ∧ ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = coreArithmeticDef_68 ν f W y

def FinrankSubmoduleStruct16 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W W' : Submodule Ω V) (c : ℝ≥0), AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * matrixLinearDef_900 c ≤ drop ν ν' W'

def SubmoduleMatrixDetStruct : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V) (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, matrixLinearDef_900 (c j) - matrixLinearDef_900 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

def ArtinGaloisStruct592 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N : CoreArithmeticNs172 L t) (P : Place L N.1), ∃ b : ArtinGaloisDefsNs6 L t, ∀ a : N.1, b.1 a ≤ 1 ↔ a ∈ P.R

def IsArtinGaloisPropPred56 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : CoreArithmeticNs172 L t)
    (π : ArtinGaloisDefsNs6 L t → Place L N.1) : Prop :=
  Function.Surjective π ∧ (∀ b b', π b = π b' ↔ ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') ∧
    ∀ b (a : N.1), matrixLinearDef_900 (b.1 a) = (π b).nat_deg_exists_lem a * b.tensor_liouville_prop_lem_2 N

def ArtinGaloisStruct626 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ N : CoreArithmeticNs172 L t, MatrixLinearNs232 L N.1 ∧ ∃ π : ArtinGaloisDefsNs6 L t → Place L N.1, IsArtinGaloisPropPred56 N π

def FinrankStruct122 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N : CoreArithmeticNs172 L t) (π : ArtinGaloisDefsNs6 L t → Place L N.1), IsArtinGaloisPropPred56 N π → ∀ ψ : Place L N.1 →₀ ℝ,
    ConvexMeasureNs18 (fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N) ∧
      integrable_integral_eq_of_tendsto_lem (fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1

def ArtinGaloisStruct622 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N : CoreArithmeticNs172 L t) (π : ArtinGaloisDefsNs6 L t → Place L N.1), IsArtinGaloisPropPred56 N π → ∀ X : Frame L N.1, (X.x : Ω) = t →
    ∀ b, X.K (π b) * b.tensor_liouville_prop_lem_2 N = 1 - b.tensor_liouville_prop_lem_2 N + 2 * min 0 (matrixLinearDef_900 (b.1 t))

def ArtinGaloisStruct618 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  MatrixLinearLocalNs12 (integrable_integral_eq_of_tendsto_lem (L := L) (t := t))

def ArtinGaloisStruct434 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (f : ℝ → ℝ → ℝ) (φ ψ : ArtinGaloisDefsNs6 L t → ℝ), f 0 0 = 0 → ConvexMeasureNs18 φ → ConvexMeasureNs18 ψ → ConvexMeasureNs18 fun b => f (φ b) (ψ b)

def ArtinGaloisStruct52 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b

def ArtinGaloisStruct54 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), WittSubspaceNs266 fun b' => ¬ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b'

def ArtinGaloisStruct660 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N : CoreArithmeticNs172 L t) (p : ArtinGaloisDefsNs6 L t → Prop), WittSubspaceNs266 p →
    ∃ s : Finset (ArtinGaloisDefsNs6 L t), ∀ b, p b ∨ ∃ b' ∈ s, ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b'

def ArtinGaloisStruct544 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ a : Ω, a ≠ 0 → ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 a)) ∧ integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 a)) = 0

def ArtinGaloisStruct482 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ArtinGaloisDefsNs6 L t), ∃ b', b.ConvexMeasureNs1152 γ b'

def ArtinGaloisStruct672 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N : CoreArithmeticNs172 L t) (b b' : ArtinGaloisDefsNs6 L t), ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.ConvexMeasureNs1152 γ b'

def ArtinGaloisStruct114 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : ArtinGaloisDefsNs6 L t → ℝ), ConvexMeasureNs18 φ → (∀ b b', b.ConvexMeasureNs1152 γ b' → ψ b = φ b') →
    ConvexMeasureNs18 ψ ∧ integrable_integral_eq_of_tendsto_lem ψ = integrable_integral_eq_of_tendsto_lem φ

def ArtinGaloisStruct586 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (b : ArtinGaloisDefsNs6 L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1

def ArtinGaloisStruct644 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), 0 < b.tensor_liouville_prop_lem_2 N ∧ (∃ w ∈ N.1, matrixLinearDef_900 (b.1 w) = b.tensor_liouville_prop_lem_2 N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, matrixLinearDef_900 (b.1 a) = n * b.tensor_liouville_prop_lem_2 N

def GaloisStruct28 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N : CoreArithmeticNs172 L t) (s : Finset Ω), ∃ N' : CoreArithmeticNs172 L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧
    IsGalois L⟮t⟯ N'.1

def ArtinGaloisStruct310 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N N' : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) (w : Ω), w ∈ N.1 → matrixLinearDef_900 (b.1 w) = b.tensor_liouville_prop_lem_2 N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.ConvexMeasureNs1152 γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧
      (∀ a ∈ N'.1, ∃ n : ℤ, matrixLinearDef_900 (b.1 a) = n * matrixLinearDef_900 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.ConvexMeasureNs1152 γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

def SubmoduleStruct86 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W W' : Submodule Ω V), MatrixLinearLocalNs ν W → W' ≤ W → MatrixLinearLocalNs ν W'

def LinIndepStruct2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), MatrixLinearLocalNs ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → ConvexMeasureNs18 (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e)) ∧
      submoduleDef_78 ν (.span Ω (Set.range e)) = integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e)) ∧ (∃ N, WittSubspaceNs60 N ν e) ∧
        WittSubspaceNs266 fun b => MatrixLinearNs1310 b.1 (ν b) e

def SubmoduleStruct34 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) (v : V), MatrixLinearLocalNs ν W → v ∈ W → v ≠ 0 →
    ConvexMeasureNs18 (fun b => matrixLinearDef_900 (ν b v)) ∧ submoduleDef_78 ν (Ω ∙ v) = submoduleDef_186 ν v

def SubmoduleStruct48 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν ν' : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V), MatrixLinearLocalNs ν W → MatrixLinearLocalNs ν' W →
    ConvexMeasureNs18 (fun b => drop (ν b) (ν' b) W) ∧ submoduleDef_78 ν W - submoduleDef_78 ν' W = integrable_integral_eq_of_tendsto_lem fun b => drop (ν b) (ν' b) W

def SubmoduleStruct38 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V), MatrixLinearLocalNs ν W →
    MatrixLinearLocalNs (fun b => coreArithmeticDef_68 (ν b) f W) (W.map f) ∧
      submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) f W) (W.map f) = submoduleDef_78 ν W - submoduleDef_78 ν (W ⊓ LinearMap.ker f)

def SubmoduleStruct78 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V)
    (φ : ArtinGaloisDefsNs6 L t → ℝ≥0), MatrixLinearLocalNs ν W → MatrixLinearLocalNs ν' (W.map f) → (∀ b, 0 < φ b) → ConvexMeasureNs18 (fun b => matrixLinearDef_900 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      submoduleDef_78 ν W - submoduleDef_78 ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (φ b)) ≤
        submoduleDef_78 ν' (W.map f)

def SubmoduleStruct42 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (A B : Submodule Ω V), MatrixLinearLocalNs ν (A ⊔ B) →
    submoduleDef_78 ν A + submoduleDef_78 ν B ≤ submoduleDef_78 ν (A ⊔ B) + submoduleDef_78 ν (A ⊓ B)

def SubmoduleStruct30 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    MatrixLinearLocalNs ν W → MatrixLinearLocalNs ν' W' →
    MatrixLinearLocalNs (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      submoduleDef_78 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = submoduleDef_78 ν W + submoduleDef_78 ν' W'

def FinrankSubmoduleStruct10 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), MatrixLinearLocalNs ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ submoduleDef_78 ν W / finrank Ω W - ε ≤ submoduleDef_186 ν v

def SubmoduleStruct24 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V), MatrixLinearLocalNs ν W → ∃ a, IsFinrankSubmoduleLePred8 ν W a

def SubmoduleStruct6 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (h_step_hyp_53394 : ArtinGaloisDefsNs6 L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') (W : Submodule Ω V) (W' : Submodule Ω V') (a a' : ℝ), MatrixLinearLocalNs ν W → MatrixLinearLocalNs ν' W' →
    MatrixLinearLocalNs h_step_hyp_53394 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', h_step_hyp_53394 b (f v v') ≤ ν b v * ν' b v') → IsFinrankSubmoduleLePred8 ν W a → IsFinrankSubmoduleLePred8 ν' W' a' →
      IsFinrankSubmoduleLePred8 h_step_hyp_53394 (Submodule.map₂ f W W') (a + a')

def LinIndepMatrixStruct : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : CoreArithmeticNs172 L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : ArtinGaloisDefsNs6 L t),
    LinearIndependent Ω e → WittSubspaceNs60 N ν e → AbelianHeightsNs22 b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        MatrixLinearNs1310 b.1 (ν b) fun i => c i • ∑ j, g i j • e j

def LinIndepSumStruct8 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : CoreArithmeticNs172 L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → WittSubspaceNs60 N ν e → MatrixLinearLocalNs ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * submoduleDef_78 ν (.span Ω (Set.range e))

def IsArtinGaloisPropPred110 {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}
    (N : CoreArithmeticNs172 L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  WittSubspaceNs60 N ν e ∧ ∀ b : ArtinGaloisDefsNs6 L t, ∃ g : Matrix (Fin r) (Fin r) Ω, (∀ i j, g i j ∈ N.1) ∧
    MatrixLinearNs1310 b.1 (ν b) fun i => ∑ j, g i j • e j

def LinIndepStruct6 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : CoreArithmeticNs172 L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), LinearIndependent Ω e →
    WittSubspaceNs60 N ν e → MatrixLinearLocalNs ν (.span Ω (Set.range e)) → ∃ N' : CoreArithmeticNs172 L t, N.1 ≤ N'.1 ∧ IsArtinGaloisPropPred110 N' ν e

def LinIndepSubmoduleStruct6 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ N : CoreArithmeticNs172 L t, ∃ h : ℝ, ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (r : ℕ)
    (e : Fin r → V), 0 < r → LinearIndependent Ω e → IsArtinGaloisPropPred110 N ν e → MatrixLinearLocalNs ν (.span Ω (Set.range e)) →
      ∃ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 ∧ submoduleDef_78 ν (.span Ω (Set.range e)) / r - h ≤ submoduleDef_186 ν v

def FinrankSubmoduleStruct20 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), MatrixLinearLocalNs ν W → finrank Ω W = 2 → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ submoduleDef_78 ν W / 2 - ε ≤ submoduleDef_186 ν v


def ArtinGaloisStruct36 : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  (b : Valuation Ω ℝ≥0), IsContCompactNormExistsPred Ω V V' b

def ArtinGaloisStruct258 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ArtinGaloisStruct332 L t

def CoreArithmeticNs3982 : Prop := SubmoduleStruct8

def IsArtinGaloisEqPred2086 : Prop := MatrixDetSumStruct4

def IsMatrixLinearEqPred1764 : Prop := SubmoduleStruct8 → MatrixDetSumStruct4 → SubmoduleSumStruct8

def IsArtinGaloisEqPred156 : Prop := SubmoduleSumStruct8 → SubmoduleStruct62

def IsArtinGaloisEqPred1922 : Prop := SubmoduleStruct8 → SubmoduleStruct18

def IsArtinGaloisEqPred110 : Prop := SubmoduleStruct8 → MatrixDetSumStruct4 → SubmoduleSumStruct8 → SubmoduleStruct18 → FinrankSubmoduleStruct16

def IsArtinGaloisEqPred770 : Prop := MatrixDetSumStruct4 → SubmoduleSumStruct8 → SubmoduleMatrixDetStruct

def IsCoreArithmeticEqPred1928 : Prop := GaloisStruct28

def IsArtinGaloisEqPred144 : Prop := ArtinGaloisStruct482

def IsArtinGaloisEqPred1388 : Prop := LinearRecurrenceNs64 → GaloisStruct28 → ArtinGaloisStruct592

def IsArtinGaloisEqPred350 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct592 → ArtinGaloisStruct626

def IsArtinGaloisEqPred1208 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct626 → ArtinGaloisStruct644

def IsMatrixLinearEqPred518 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct626 → ArtinGaloisStruct586

def IsArtinGaloisEqPred1234 : Prop := LinearRecurrenceNs64 → GaloisStruct28 → ArtinGaloisStruct626 → ArtinGaloisStruct672

def IsArtinGaloisEqPred1492 : Prop := LinearRecurrenceNs64 → GaloisStruct28 → ArtinGaloisStruct626 → ArtinGaloisStruct644 → ArtinGaloisStruct52

def IsArtinGaloisEqPred2248 : Prop := GaloisStruct28 → ArtinGaloisStruct52 → ArtinGaloisStruct434

def IsArtinGaloisEqPred2124 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct626 → ArtinGaloisStruct644 → ArtinGaloisStruct54

def IsArtinGaloisEqPred1874 : Prop := LinearRecurrenceNs64 → GaloisStruct28 → ArtinGaloisStruct626 → ArtinGaloisStruct660

def IsArtinGaloisEqPred234 : Prop := LinearRecurrenceNs64 → GaloisStruct28 → ArtinGaloisStruct626 → ArtinGaloisStruct644 → ArtinGaloisStruct660 → ArtinGaloisStruct54 → ArtinGaloisStruct618

def CoreArithmeticNs2392 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct626 → ArtinGaloisStruct644 → ArtinGaloisStruct54 → ArtinGaloisStruct618 → FinrankStruct122

def ArtinGaloisGaussNs : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct626 → ArtinGaloisStruct644 → ArtinGaloisStruct622

def IsArtinGaloisEqPred1996 : Prop := LinearRecurrenceNs64 → GaloisStruct28 → ArtinGaloisStruct626 → ArtinGaloisStruct644 → ArtinGaloisStruct618 → FinrankStruct122 → ArtinGaloisStruct544

def IsArtinGaloisEqPred498 : Prop := LinearRecurrenceNs64 → GaloisStruct28 → ArtinGaloisStruct626 → ArtinGaloisStruct644 → ArtinGaloisStruct482 → ArtinGaloisStruct672 → ArtinGaloisStruct660 → ArtinGaloisStruct618 → FinrankStruct122 → ArtinGaloisStruct114

def IsMvpolyPolyFinrankExistsPred : Prop := LinearRecurrenceNs64 → GaloisStruct28 → ArtinGaloisStruct626 → ArtinGaloisStruct644 → ArtinGaloisStruct672 → ArtinGaloisStruct310

def IsArtinGaloisEqPred400 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86

def IsArtinGaloisEqPred994 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86 → LinIndepStruct2

def IsArtinGaloisEqPred1732 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86 → LinIndepStruct2 → SubmoduleStruct34

def IsArtinGaloisEqPred672 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → LinIndepStruct2 → SubmoduleStruct48

def IsArtinGaloisEqPred612 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → LinIndepStruct2 → SubmoduleStruct30

def IsArtinGaloisEqPred1804 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86 → LinIndepStruct2 → SubmoduleStruct48 → SubmoduleStruct38

def IsArtinGaloisEqPred46 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86 → LinIndepStruct2 → SubmoduleStruct38 → SubmoduleStruct78

def IsArtinGaloisEqPred288 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86 → LinIndepStruct2 → SubmoduleStruct30 → SubmoduleStruct38 → SubmoduleStruct78 → SubmoduleStruct42

def IsArtinGaloisEqPred2074 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86 → LinIndepStruct2 → SubmoduleStruct34 → SubmoduleStruct24

def IsArtinGaloisEqPred1412 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → LinIndepMatrixStruct

def IsArtinGaloisEqPred1408 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → LinearRecurrenceNs64 → SubmoduleStruct86 → LinIndepStruct2 → LinIndepMatrixStruct → LinIndepSumStruct8

def IsArtinGaloisEqPred1726 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86 → LinIndepStruct2 → LinIndepMatrixStruct → LinIndepStruct6

def IsArtinGaloisEqPred82 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → LinearRecurrenceNs64 → SubmoduleStruct86 → LinIndepStruct2 → SubmoduleStruct34 → LinIndepSubmoduleStruct6

def IsArtinGaloisEqPred1108 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → LinearRecurrenceNs64 → SubmoduleStruct86 → LinIndepStruct2 → SubmoduleStruct34 → LinIndepStruct6 → LinIndepSubmoduleStruct6 → FinrankSubmoduleStruct20

def IsArtinGaloisEqPred2106 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86 → LinIndepStruct2 → SubmoduleStruct34 → SubmoduleStruct38 → SubmoduleStruct24 → SubmoduleStruct42 → FinrankSubmoduleStruct20 → FinrankSubmoduleStruct10

def IsArtinGaloisEqPred582 : Prop := ArtinGaloisStruct36 → ArtinGaloisStruct258 → SubmoduleStruct86 → LinIndepStruct2 → SubmoduleStruct34 → SubmoduleStruct38 → SubmoduleStruct78 → SubmoduleStruct24 → FinrankSubmoduleStruct10 → SubmoduleStruct6

structure ArtinGaloisStruct528 : Prop where
  sub : CoreArithmeticNs3982
  val_fld_3128 : IsArtinGaloisEqPred2086
  common : IsMatrixLinearEqPred1764
  inter : IsArtinGaloisEqPred156
  val_fld_3910 : IsArtinGaloisEqPred1922
  val_fld_1236 : IsArtinGaloisEqPred110
  val_fld_2496 : IsArtinGaloisEqPred770
  level : IsCoreArithmeticEqPred1928
  move : IsArtinGaloisEqPred144
  extend : IsArtinGaloisEqPred1388
  restr : IsArtinGaloisEqPred350
  deriv_norm_eventually_lem : IsArtinGaloisEqPred1208
  residue : IsMatrixLinearEqPred518
  conj : IsArtinGaloisEqPred1234
  both : IsArtinGaloisEqPred1492
  map₂ : IsArtinGaloisEqPred2248
  off : IsArtinGaloisEqPred2124
  finite : IsArtinGaloisEqPred1874
  val_fld_2324 : IsArtinGaloisEqPred234
  sum : CoreArithmeticNs2392
  frame : ArtinGaloisGaussNs
  product : IsArtinGaloisEqPred1996
  inv : IsArtinGaloisEqPred498
  core_arithmetic_prop_of_prime_lem_8 : IsMvpolyPolyFinrankExistsPred
  val_fld_218 : IsArtinGaloisEqPred400
  val_fld_3458 : IsArtinGaloisEqPred994
  val_fld_594 : IsArtinGaloisEqPred1732
  val_fld_3544 : IsArtinGaloisEqPred672
  dProd : IsArtinGaloisEqPred612
  val_fld_1928 : IsArtinGaloisEqPred1804
  val_fld_6746 : IsArtinGaloisEqPred46
  val_fld_1062 : IsArtinGaloisEqPred288
  val_fld_4516 : IsArtinGaloisEqPred2074
  val_fld_5960 : IsArtinGaloisEqPred1412
  val_fld_1678 : IsArtinGaloisEqPred1408
  val_fld_130 : IsArtinGaloisEqPred1726
  val_fld_3140 : IsArtinGaloisEqPred82
  val_fld_5948 : IsArtinGaloisEqPred1108
  val_fld_2670 : IsArtinGaloisEqPred2106
  matrixLinearDef_1080 : IsArtinGaloisEqPred582

end Arithmetic2.CoreArithmeticNs3662
