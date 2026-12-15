import Proofs.ArtinGalois.CoreArithmeticNs3662LocalMatrixLinear900
import Proofs.ArtinGalois.CoreArithmeticNs3662ExtMatrixLinearNs232

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField Module
open scoped NNReal

structure IsContCompactNormExistsPred (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0) : Prop where
  sub : ∀ (ν : V → ℝ≥0) W W', AbelianHeightsNs22 b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      MatrixLinearNs1310 b ν (Fin.append e e')
  matrix_prod_eq_lem_10 : ∀ (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), MatrixLinearNs1310 b ν e →
    convex_measure_eq_lem_7024 Ω ν (fun i => ∑ j, g i j • e j) = b g.det
  common : ∀ (ν ν' : V → ℝ≥0) W, AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ MatrixLinearNs1310 b ν e ∧ MatrixLinearNs1310 b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, matrixLinearDef_900 (b (c i))
  inter : ∀ (ν ν' : V → ℝ≥0) W, AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b ν' W → AbelianHeightsNs22 b (ν ⊔ ν') W
  prop_fld_1910 : ∀ (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') W, AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b (coreArithmeticDef_68 ν f W) (W.map f) ∧
    ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = coreArithmeticDef_68 ν f W y
  prop_fld_60 : ∀ (ν ν' : V → ℝ≥0) W W' (c : ℝ≥0), AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * matrixLinearDef_900 c ≤ drop ν ν' W'
  h_step_hyp_39256 : ∀ (ν ν' : V → ℝ≥0) W (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, matrixLinearDef_900 (c j) - matrixLinearDef_900 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure ArtinGaloisStruct332 : Prop where
  val_fld_2324 : MatrixLinearLocalNs12 (integrable_integral_eq_of_tendsto_lem (L := L) (t := t))
  map₂ : ∀ (f : ℝ → ℝ → ℝ) (φ ψ : ArtinGaloisDefsNs6 L t → ℝ), f 0 0 = 0 → ConvexMeasureNs18 φ → ConvexMeasureNs18 ψ → ConvexMeasureNs18 fun b => f (φ b) (ψ b)
  both : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b
  off : ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), WittSubspaceNs266 fun b' => ¬ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b'
  finite : ∀ (N : CoreArithmeticNs172 L t) (p : ArtinGaloisDefsNs6 L t → Prop), WittSubspaceNs266 p →
    ∃ s : Finset (ArtinGaloisDefsNs6 L t), ∀ b, p b ∨ ∃ b' ∈ s, ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b'
  product : ∀ a : Ω, a ≠ 0 → ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 a)) ∧ integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 a)) = 0
  move : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ArtinGaloisDefsNs6 L t), ∃ b', b.ConvexMeasureNs1152 γ b'
  conj : ∀ (N : CoreArithmeticNs172 L t) (b b' : ArtinGaloisDefsNs6 L t), ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.ConvexMeasureNs1152 γ b'
  inv : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : ArtinGaloisDefsNs6 L t → ℝ), ConvexMeasureNs18 φ → (∀ b b', b.ConvexMeasureNs1152 γ b' → ψ b = φ b') →
    ConvexMeasureNs18 ψ ∧ integrable_integral_eq_of_tendsto_lem ψ = integrable_integral_eq_of_tendsto_lem φ
  residue : ∀ (b : ArtinGaloisDefsNs6 L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1
  deriv_norm_eventually_lem : ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), 0 < b.tensor_liouville_prop_lem_2 N ∧ (∃ w ∈ N.1, matrixLinearDef_900 (b.1 w) = b.tensor_liouville_prop_lem_2 N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, matrixLinearDef_900 (b.1 a) = n * b.tensor_liouville_prop_lem_2 N
  level : ∀ (N : CoreArithmeticNs172 L t) (s : Finset Ω), ∃ N' : CoreArithmeticNs172 L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧ IsGalois L⟮t⟯ N'.1
  card_le_lem_860 : ∀ N : CoreArithmeticNs172 L t, MatrixLinearNs232 L N.1 ∧ ∃ π : ArtinGaloisDefsNs6 L t → Place L N.1, Function.Surjective π ∧
    (∀ b b', π b = π b' ↔ ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') ∧ (∀ b (a : N.1), matrixLinearDef_900 (b.1 a) = (π b).nat_deg_exists_lem a * b.tensor_liouville_prop_lem_2 N) ∧
    (∀ ψ : Place L N.1 →₀ ℝ, ConvexMeasureNs18 (fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N) ∧
      integrable_integral_eq_of_tendsto_lem (fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1) ∧
    ∀ X : Frame L N.1, (X.x : Ω) = t → ∀ b, X.K (π b) * b.tensor_liouville_prop_lem_2 N = 1 - b.tensor_liouville_prop_lem_2 N + 2 * min 0 (matrixLinearDef_900 (b.1 t))
  core_arithmetic_prop_of_prime_lem_8 : ∀ (N N' : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) (w : Ω), w ∈ N.1 → matrixLinearDef_900 (b.1 w) = b.tensor_liouville_prop_lem_2 N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.ConvexMeasureNs1152 γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧ (∀ a ∈ N'.1, ∃ n : ℤ, matrixLinearDef_900 (b.1 a) = n * matrixLinearDef_900 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.ConvexMeasureNs1152 γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

structure LogNormStruct2 (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    [AddCommGroup V''] [Module Ω V''] : Prop where
  sub : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) W W', MatrixLinearLocalNs ν W → W' ≤ W → MatrixLinearLocalNs ν W'
  basis : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), MatrixLinearLocalNs ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → ConvexMeasureNs18 (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e)) ∧
      submoduleDef_78 ν (.span Ω (Set.range e)) = integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e)) ∧ (∃ N, WittSubspaceNs60 N ν e) ∧
        WittSubspaceNs266 fun b => MatrixLinearNs1310 b.1 (ν b) e
  line : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) W v, MatrixLinearLocalNs ν W → v ∈ W → v ≠ 0 →
    ConvexMeasureNs18 (fun b => matrixLinearDef_900 (ν b v)) ∧ submoduleDef_78 ν (Ω ∙ v) = submoduleDef_186 ν v
  drop_eq : ∀ (ν ν' : ArtinGaloisDefsNs6 L t → V → ℝ≥0) W, MatrixLinearLocalNs ν W → MatrixLinearLocalNs ν' W →
    ConvexMeasureNs18 (fun b => drop (ν b) (ν' b) W) ∧ submoduleDef_78 ν W - submoduleDef_78 ν' W = integrable_integral_eq_of_tendsto_lem fun b => drop (ν b) (ν' b) W
  schemes_curves_prop_lem_1224 : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (f : V →ₗ[Ω] V') W, MatrixLinearLocalNs ν W →
    MatrixLinearLocalNs (fun b => coreArithmeticDef_68 (ν b) f W) (W.map f) ∧
      submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) f W) (W.map f) = submoduleDef_78 ν W - submoduleDef_78 ν (W ⊓ LinearMap.ker f)
  map_le : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') W (φ : ArtinGaloisDefsNs6 L t → ℝ≥0),
    MatrixLinearLocalNs ν W → MatrixLinearLocalNs ν' (W.map f) → (∀ b, 0 < φ b) → ConvexMeasureNs18 (fun b => matrixLinearDef_900 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      submoduleDef_78 ν W - submoduleDef_78 ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (φ b)) ≤ submoduleDef_78 ν' (W.map f)
  core_arithmetic_le_of_matrix_lem_32 : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) A B, MatrixLinearLocalNs ν (A ⊔ B) → submoduleDef_78 ν A + submoduleDef_78 ν B ≤ submoduleDef_78 ν (A ⊔ B) + submoduleDef_78 ν (A ⊓ B)
  prod : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) W W', MatrixLinearLocalNs ν W → MatrixLinearLocalNs ν' W' →
    MatrixLinearLocalNs (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      submoduleDef_78 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = submoduleDef_78 ν W + submoduleDef_78 ν' W'
  small : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) W (ε : ℝ), MatrixLinearLocalNs ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ submoduleDef_78 ν W / finrank Ω W - ε ≤ submoduleDef_186 ν v
  bounded : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) W, MatrixLinearLocalNs ν W → ∃ a, IsFinrankSubmoduleLePred8 ν W a
  tensor : ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (h_step_hyp_53394 : ArtinGaloisDefsNs6 L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') W W' a a', MatrixLinearLocalNs ν W → MatrixLinearLocalNs ν' W' → MatrixLinearLocalNs h_step_hyp_53394 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', h_step_hyp_53394 b (f v v') ≤ ν b v * ν' b v') → IsFinrankSubmoduleLePred8 ν W a → IsFinrankSubmoduleLePred8 ν' W' a' →
      IsFinrankSubmoduleLePred8 h_step_hyp_53394 (Submodule.map₂ f W W') (a + a')
  core_arithmetic_eq_lem_18102 : ∀ (N : CoreArithmeticNs172 L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : ArtinGaloisDefsNs6 L t),
    LinearIndependent Ω e → WittSubspaceNs60 N ν e → AbelianHeightsNs22 b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        MatrixLinearNs1310 b.1 (ν b) fun i => c i • ∑ j, g i j • e j
  sections : ∀ (N : CoreArithmeticNs172 L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → WittSubspaceNs60 N ν e → MatrixLinearLocalNs ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * submoduleDef_78 ν (.span Ω (Set.range e))

structure DegStruct10 : Prop where
  norm : ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0), IsContCompactNormExistsPred Ω V V' b
  mean : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ArtinGaloisStruct332 L t
  degree : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ (V V' V'' : Type)
    [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V''] [Module Ω V''],
      LogNormStruct2 L t V V' V''

end Arithmetic2.CoreArithmeticNs3662
