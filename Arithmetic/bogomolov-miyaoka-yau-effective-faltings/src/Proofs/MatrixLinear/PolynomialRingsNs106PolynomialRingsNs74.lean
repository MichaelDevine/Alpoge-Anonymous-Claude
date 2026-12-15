import Proofs.MatrixLinear.PolynomialRingsNs106LinearBox

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

def PolynomialRingsNs74 : Prop := IsMatrixLinearPropPred60 fun k V V' _ _ _ _ _ => ∀ (U : Submodule k V) (U' : Submodule k V'), ∀ s ∈ box U U',
  ∃ (r : ℕ) (u : Fin r → V) (q : Fin r → V'), LinearIndependent k u ∧ LinearIndependent k q ∧ (∀ l, u l ∈ U) ∧
    (∀ l, q l ∈ U') ∧ s = ∑ l, u l ⊗ₜ[k] q l

def Inter : Prop := IsMatrixLinearPropPred60 fun k V V' _ _ _ _ _ => ∀ U' : Submodule k V',
  (∀ (I : Type) (U : I → Submodule k V), ∀ s ∈ box ⊤ U', (∀ p, s ∈ box (U p) U') → s ∈ box (⨅ p, U p) U') ∧
  ∀ U : Submodule k V, finrank k (box U U') = finrank k U * finrank k U' ∧
    (Module.Finite k U → Module.Finite k U' → Module.Finite k (box U U'))

def SubmoduleInjStruct : Prop := ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Finite I] (r : ℕ) (v : Fin r → V)
  (J : I → V →ₗ[k] k), (∀ t : I → k, ∃ y ∈ Submodule.span k (Set.range v), ∀ p, J p y = t p) →
    ∃ φ : I → Fin r, Function.Injective φ ∧ ∀ p, J p (v (φ p)) ≠ 0

def IsSubmoduleEqPred24 : Prop := IsMatrixLinearPropPred60 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (r r' : ℕ) (e : Fin r → V) (e' : Fin r' → V'), MatrixLinearNs1310 b ν e → MatrixLinearNs1310 b ν' e' →
    MatrixLinearNs1310 b (submoduleDef_66 b ν ν' (.span k (Set.range e)) (.span k (Set.range e')))
      (fun p : Fin (r * r') => e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) ∧
    Submodule.span k (Set.range fun p : Fin (r * r') =>
      e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) =
        box (.span k (Set.range e)) (.span k (Set.range e'))

def IsSubmoduleLePred4 : Prop := IsMatrixLinearPropPred60 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b ν' W' → AbelianHeightsNs22 b (submoduleDef_66 b ν ν' W W') (box W W') ∧
    (∀ s ∈ box W W', submoduleDef_66 b ν ν' W W' s ≤ 1 → s ∈ sums k (core_arithmetic_mem_lem_4 ν W) (core_arithmetic_mem_lem_4 ν' W')) ∧
    ∀ v ∈ W, ∀ v' ∈ W', submoduleDef_66 b ν ν' W W' (v ⊗ₜ[k] v') ≤ ν v * ν' v'

def IsSubmoduleEqPred20 : Prop := IsMatrixLinearPropPred60 fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  CoreArithmeticValuesNs L t → ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    MatrixLinearLocalNs ν W → MatrixLinearLocalNs ν' W' → MatrixLinearLocalNs (fun b => submoduleDef_66 b.1 (ν b) (ν' b) W W') (box W W')

def MatrixLinearNs824 : Prop := IsMatrixLinearPropPred60 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν μ : V → ℝ≥0) (ν' μ' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), AbelianHeightsNs22 b ν W → AbelianHeightsNs22 b μ W → AbelianHeightsNs22 b ν' W' → AbelianHeightsNs22 b μ' W' →
  (∀ v ∈ W, μ v ≤ ν v) → (∀ v ∈ W', μ' v ≤ ν' v) → ∀ s ∈ sums k (core_arithmetic_mem_lem_4 ν W) (core_arithmetic_mem_lem_4 ν' W'), s ≠ 0 →
    ∃ (r r' : ℕ) (f : Fin r → V) (f' : Fin r' → V') (γ : Fin r → Fin r' → k) (c : k), (∀ l, f l ∈ W) ∧
      (∀ l, f' l ∈ W') ∧ MatrixLinearNs1310 b μ f ∧ MatrixLinearNs1310 b μ' f' ∧ c ≠ 0 ∧ s = c • ∑ l, ∑ l', (γ l l' • f l) ⊗ₜ[k] f' l' ∧
      (∀ l l', b (γ l l') ≤ 1) ∧ (∃ l l', b (γ l l') = 1) ∧
      ∀ l l', b (γ l l') = 1 → b c * ν (f l) ≤ 1 ∧ b c * ν' (f' l') ≤ 1

def MatrixLinearStruct2 : Prop := IsMatrixLinearPropPred60 fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  CoreArithmeticValuesNs L t → ∀ (τ : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ν : ℕ → ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (S : ℕ → Submodule Ω V)
  (f : ℕ → V →ₗ[Ω] V') (p : ArtinGaloisDefsNs6 L t → ℝ) (w : ℕ → ℝ) (α : ℝ) (n : ℕ), MatrixLinearLocalNs τ (S 0) →
  (∀ i, S (i + 1) = S i ⊓ LinearMap.ker (f i)) → IsFinrankSubmoduleLePred8 τ (S 0) α → ConvexMeasureNs18 p →
  (∀ i < n, MatrixLinearLocalNs (ν i) ((S i).map (f i)) ∧
    ∀ b, p b * w i ≤ drop (ν i b) (coreArithmeticDef_68 (τ b) (f i) (S i)) ((S i).map (f i))) →
    integrable_integral_eq_of_tendsto_lem p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, submoduleDef_78 (ν i) ((S i).map (f i)) + |α| * finrank Ω (S 0)

def WittSubspaceNs58 : Prop := ∀ (P matrixLinearDef_800 la G : ℝ) (j c : ℕ), 0 ≤ matrixLinearDef_800 → 10 ^ 6 ≤ j →
  (∀ ε > (0 : ℝ), ∃ c' : ℝ, ∀ n : ℕ,
    P * ∑ i ∈ Finset.range (n * j), ((i * (i - (12 * n + c)) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range (n * j), (la + (24 * n + c + 24 + i : ℝ) * (24 * n + c + 24 + i - 1) / 2 * matrixLinearDef_800) +
        (ε * (24 * n + c + 24) + c') * (G * (12 * n + c) * (12 * n + 24))) → P ≤ (1 + 1 / 1000) * matrixLinearDef_800

def CombinatoricsGraphNs888 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (w u u' : F) (i : ℕ),
  ∀ s ∈ matrix_det_eq_lem_252 D i, u ⊗ₜ[k] u' * s ∈ matrix_det_eq_lem_252 (w • D) i ∧ artinGaloisDef_1108 (w • D) i (u ⊗ₜ[k] u' * s) = u * u' * w ^ i * artinGaloisDef_1108 D i s

def ArtinGaloisNs2974 : Prop := ∀ (k : Type) [Field k] (b : Valuation k ℝ≥0) (ρ : ℝ≥0) (N : ℤ) (i : ℕ) (T : Finset ℤ) (γ : ℤ → k),
  ρ ≤ 1 → (∀ l, b (γ l) ≤ ρ ^ ((N - l).natAbs + l.natAbs)) → (∀ j < i, b (∑ l ∈ T, (l : k) ^ j * γ l) ≤ ρ ^ i) →
    b (∑ l ∈ T, (l : k) ^ i * γ l) ≤ ρ ^ i

def MatrixLinearStruct18 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (c : k) (A : Set F), (∀ e, m (algebraMap k F e) = b e) → m ξ = 1 → b c ≤ 1 → (∀ a ∈ A, m a ≤ 1) →
  (∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap k F e + c • ξ * a' + c • ξ⁻¹ * a'') →
    ∀ n, A ⊆ MatrixLinearExpansionNs b m ξ (b c) n

def SumStruct130 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (ρ : ℝ≥0) (δ : Derivation k F F) (i : ℕ), ρ ≤ 1 → δ ξ = ξ → (∀ f, m (δ f) ≤ m f) →
  (∀ (T : Finset ℤ) (c : ℤ → k), m (∑ l ∈ T, c l • ξ ^ l) = T.sup fun l => b (c l)) →
    ∀ s ∈ sums k (MatrixLinearExpansionNs b m ξ ρ i) (MatrixLinearExpansionNs b m ξ ρ i), s ∈ matrix_det_eq_lem_252 δ i → m (artinGaloisDef_1108 δ i s) ≤ ρ ^ i

def ArtinGaloisNs206 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ _ =>
  (∀ (P : Place k F) n f, f ∈ core_arithmetic_eq_lem_236 P n ↔ P.suppSumProdDef n f) ∧ ∀ E : SchemesCurvesNs8 k F,
  matrixDef_200 k E = (⨅ P, core_arithmetic_eq_lem_236 P (-E P)) ∧ (∀ E', ∀ f ∈ matrixDef_200 k E, ∀ f' ∈ matrixDef_200 k E', f * f' ∈ matrixDef_200 k (E + E')) ∧
  (∀ f : F, {P : Place k F | ¬P.suppSumProdDef (-E P) f}.Finite) ∧ ((genus k F : ℤ) ≤ E.deg_ne_lem → ∃ f ∈ matrixDef_200 k E, f ≠ 0) ∧
  (2 * (genus k F : ℤ) ≤ E.deg_ne_lem → ∀ P : Place k F, ∃ f ∈ matrixDef_200 k E, f ≠ 0 ∧ P.nat_deg_exists_lem f + E P = 0) ∧
  (∀ f ∈ matrixDef_200 k E, f ≠ 0 → ∀ T : Finset (Place k F), ∑ P ∈ T, (P.nat_deg_exists_lem f + E P) ≤ E.deg_ne_lem) ∧
  (2 * (genus k F : ℤ) - 2 < E.deg_ne_lem → ∀ (P : Place k F) (h : F),
    ∃ f, P.suppSumProdDef (-E P) (f - h) ∧ ∀ P' ≠ P, P'.suppSumProdDef (-E P') f)

def CoreArithmeticNs1114 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (P : Place k F) (z : F), P.nat_deg_exists_lem z = 1 →
  (∀ (d : Derivation ℤ k k) a, ConvexMeasureNs256 d a → (∀ e ≤ (1 : ℤ), P.suppSumProdDef e (a z) → ∀ n f, P.suppSumProdDef n f → P.suppSumProdDef (n + e - 1) (a f)) ∧
    (P.suppSumProdDef 0 (a z) → ∀ f, P.suppSumProdDef 0 f → P.suppSumProdDef 0 (a f)) ∧
    (a z ≠ 0 → P.nat_deg_exists_lem (a z) = 0 → ∀ f, P.nat_deg_exists_lem f ≠ 0 → a f ≠ 0 ∧ P.nat_deg_exists_lem (a f) = P.nat_deg_exists_lem f - 1)) ∧
  ∀ f, P.suppSumProdDef 0 f → (∀ j : ℕ, P.suppSumProdDef 0 (((X.D z)⁻¹ • X.D)^[j] f)) ∧
    ∀ n : ℕ, P.suppSumProdDef n f ↔ ∀ j < n, P.val (((X.D z)⁻¹ • X.D)^[j] f) = 0

def IsMatrixLinearExistsPred466 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (i : ℕ), ∀ s ∈ matrix_det_eq_lem_252 X.D i,
  (∀ (P : Place k F) e e', s ∈ box (core_arithmetic_eq_lem_236 P e) (core_arithmetic_eq_lem_236 P e') → P.suppSumProdDef (e + e' - i * X.K P) (artinGaloisDef_1108 X.D i s)) ∧
  ∀ E E' : SchemesCurvesNs8 k F, s ∈ box (matrixDef_200 k E) (matrixDef_200 k E') → artinGaloisDef_1108 X.D i s ∈ matrixDef_200 k (E + E' + (i : ℤ) • X.K)

def IsMatrixLinearExistsPred472 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (j : ℕ) (E : SchemesCurvesNs8 k F), j ^ 2 + 6 * j + 9 < 9 * genus k F →
  E.deg_ne_lem = 4 * genus k F - 4 → ∃ s ∈ box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D j, s ≠ 0

def IsSubmoduleExistsPred34 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ _ => ∀ (A B : SchemesCurvesNs8 k F) (M : Submodule k F), M ≤ matrixDef_200 k A →
  (∀ P : Place k F, ∃ s ∈ M, s ≠ 0 ∧ P.nat_deg_exists_lem s + A P = 0) → 2 * (genus k F : ℤ) - 2 < (B - A).deg_ne_lem →
    matrixDef_200 k (A + B) ≤ M * matrixDef_200 k B

def IsMatrixLinearExistsPred144 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (E : SchemesCurvesNs8 k F) (i : ℕ) (P : Place k F),
  (i : ℤ) + 2 * genus k F ≤ E.deg_ne_lem → ∃ s ∈ box (core_arithmetic_eq_lem_236 P (E P + i * X.K P)) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D i, artinGaloisDef_1108 X.D i s = 1

def IsMatrixLinearLePred36 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (a b : ℤ) (i : ℕ), 2 ≤ genus k F →
  (i : ℤ) + 2 * genus k F ≤ b * (2 * genus k F - 2) → AbelianHeightsNs130 X a b (i + 1) → Full X (a + 2) b i

def IsMatrixLinearExistsPred490 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (b : ℤ) (i : ℕ), 2 ≤ genus k F →
  ∃ c : ℤ, ∀ a ≥ c, AbelianHeightsNs130 X a b i

def IsMatrixLinearExistsPred422 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] [MatrixLinearNs232 k E]
  (i θ : F →ₐ[k] E), i ≠ θ → ∃ y : Place k F, ∀ d a (a' : Derivation ℤ E E), IsMatrixLinearNePred6 y d a →
    (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def CoreArithmeticNs1634 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] (i θ : F →ₐ[k] E),
  (∀ c : E, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0) → i ≠ θ →
    ∃ y : Place k F, ∀ d a (a' : Derivation ℤ E E), IsMatrixLinearNePred6 y d a →
      (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def IsCardExistsPred142 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ _ => genus k F = 1 → ∀ P Q : Place k F, P ≠ Q →
  ∃ σ : F ≃ₐ[k] F, (∀ f, P.nat_deg_exists_lem (σ f) = Q.nat_deg_exists_lem f) ∧
    ∃ T : Finset (Place k F), 4 ≤ T.card ∧ ∀ R ∈ T, ∀ f, R.nat_deg_exists_lem (σ f) = R.nat_deg_exists_lem f

def ComplexAnalyticNs4 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (σ : F →ₐ[k] F) (R : Place k F) (e e' : ℤ) (i : ℕ),
  (∀ f, R.nat_deg_exists_lem (σ f) = R.nat_deg_exists_lem f) → ∀ s ∈ box (core_arithmetic_eq_lem_236 R e) (core_arithmetic_eq_lem_236 R e') ⊓ matrix_det_eq_lem_252 X.D i,
    R.suppSumProdDef (e + e' + i) (Algebra.TensorProduct.productMap (AlgHom.id k F) σ s)

def IsMatrixLinearNeZeroPred : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => genus k F = 1 → ∀ (E E' : SchemesCurvesNs8 k F) (i : ℕ),
  ∀ s ∈ box (matrixDef_200 k E) (matrixDef_200 k E') ⊓ matrix_det_eq_lem_252 X.D i, s ≠ 0 → 4 * (i : ℤ) ≤ E.deg_ne_lem + E'.deg_ne_lem

def ConvexMeasureNs280 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ _ => ∀ (E : SchemesCurvesNs8 k F) (T : Finset (Place k F)) (M : Place k F → ℕ)
  (u : Place k F → F) (t : Place k F → ℕ → k), (∀ P ∈ T, u P ≠ 0 ∧ P.nat_deg_exists_lem (u P) = E P + 1) →
  2 * (genus k F : ℤ) - 2 < E.deg_ne_lem - ∑ P ∈ T, M P →
    ∃ f ∈ matrixDef_200 k E, ∀ P ∈ T, ∀ N ∈ Finset.Icc 1 (M P), P.mvpoly_poly_tot_deg_exists_lem P.polynomial_rings_exists_lem_18 N (f * u P) = t P N

def IsMatrixLinearEqPred1252 : Prop := CoreArithmeticNs3454 fun _ _ _ _ _ _ X => Nonempty (MatrixLinearLinearNs X)

def IsMatrixLinearExistsPred132 : Prop := IsMatrixLinearPropPred80 fun k F _ _ _ _ X Q =>
  (∀ P' P, Q.WittSubspaceWeightNs2 P' P → Q.Y.K P' = X.K P ∧ ¬Q.PolynomialRingsNs910 P' ∧
    ∀ f, P.suppSumProdDef 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f)) ∧
  ∀ P', Q.PolynomialRingsNs910 P' → Q.Y.K P' = 0 ∧ P'.nat_deg_exists_lem (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) = 1 ∧
    (∀ f, P'.nat_deg_exists_lem (Q.j f) = 0) ∧ ∃ θ : F →ₐ[k] Q.Φ, ∀ f, θ f = P'.val (Q.j f)

def IsInjMemPred6 : Prop := IsMatrixLinearPropPred80 fun _ _ _ _ _ _ X Q => Function.Injective Q.ι ∧
  (∀ n : ℤ, ∀ s ∈ box ⊤ (X.R n 0), Q.ι s ∈ Q.Y.R n 0) ∧
  ∀ n ≥ (2 : ℤ), Q.Y.R n 0 = .span Q.Φ (Q.j '' X.R n 0)

def WittSubspaceSetupNs : Prop := IsMatrixLinearPropPred80 fun _ _ _ _ _ _ _ Q => ∃! Δ, Q.CoreArithmeticNs238 Δ

def IsSumIffPred2 : Prop := IsMatrixLinearPropPred80 fun _ F _ _ _ _ X Q => ∀ Δ, Q.CoreArithmeticNs238 Δ → ∀ n : ℕ,
  (∀ s, s ∈ matrix_det_eq_lem_252 X.D n ↔ Δ.suppSumProdDef n (Q.ι s)) ∧ ∀ (r : ℕ) (c : Fin r → Q.Φ) (q : Fin r → F),
    Δ.suppSumProdDef n (∑ l, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l, c l * Q.i (X.D^[m] (q l)) = 0

def IsMatrixLinearLePred56 : Prop := IsMatrixLinearPropPred80 fun _ _ _ _ _ _ X Q => ∀ Δ, Q.CoreArithmeticNs238 Δ → ∀ (a b : ℤ) (i : ℕ), 2 ≤ b →
  AbelianHeightsNs130 X a b i → Q.Y.R b (-Finsupp.single Δ (i : ℤ)) ≤ .span Q.Φ (Q.ι '' CoreArithmeticNs3092 X a b i)

def MatrixLinearNs2346 : Prop := IsMatrixLinearPropPred80 fun k F _ _ _ _ _ Q => ∀ (A : Set (F ⊗[k] F)) (e : F ⊗[k] F),
  Q.ι e ∈ Submodule.span Q.Φ (Q.ι '' A) → e ∈ Submodule.span F A

def IsMatrixLinearLePred50 : Prop := IsMatrixLinearPropPred80 fun k F _ _ _ _ X Q => ∀ Δ, Q.CoreArithmeticNs238 Δ → ∀ (a b a' b' : ℤ) (i i' : ℕ), 2 ≤ b →
  2 * (genus k F : ℤ) - 2 < (b - b') * (2 * genus k F - 2) - i + i' → Q.WittSubspaceNs64 Δ a' b' i' → AbelianHeightsNs130 X a b i →
    AbelianHeightsNs130 X (a + a') (b + b') (i + i')

def IsMatrixLinearExistsPred98 : Prop := IsMatrixLinearPropPred80 fun k F _ _ _ _ X Q => ∀ (E : SchemesCurvesNs8 k F) (i : ℕ), E.deg_ne_lem ≤ 4 * genus k F - 4 →
  ∀ s ∈ box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D i, s ≠ 0 → ∀ P' P, Q.WittSubspaceWeightNs2 P' P →
    ∃ s' ∈ CoreArithmeticNs3092 X 12 12 i, s' ≠ 0 ∧ P'.nat_deg_exists_lem (Q.ι s') + 12 * X.K P = 0

def IsMatrixLinearExistsPred374 : Prop := IsMatrixLinearPropPred80 fun k F _ _ _ _ _ Q => ∀ (o y : Place k F) d a a' A, IsMatrixLinearNePred6 y d a → Q.CoreArithmeticNs2660 a a' A →
  ∀ (m m' : ℤ), ∀ s ∈ box (matrixDef_200 k (.single o m + .single y m')) (matrixDef_200 k (.single o m + .single y m')),
    ∃ s' ∈ box (matrixDef_200 k (.single o (m + 1) + .single y (m' + 2))) (matrixDef_200 k (.single o (m + 1) + .single y (m' + 2))),
      Q.ι s' = A (Q.ι s)

def ArtinGaloisNs72 : Prop := IsMatrixLinearPropPred80 fun k F _ _ _ _ _ Q => ∀ Δ, Q.CoreArithmeticNs238 Δ →
  (∀ a a' A, Q.CoreArithmeticNs2660 a a' A → ∀ n f, Δ.suppSumProdDef n f → Δ.suppSumProdDef n (A f)) ∧
  ∀ P', Q.PolynomialRingsNs910 P' → P' ≠ Δ → ∃ y : Place k F, ∀ d a a' A, IsMatrixLinearNePred6 y d a → Q.CoreArithmeticNs2660 a a' A →
    ∀ f, P'.nat_deg_exists_lem f ≠ 0 → A f ≠ 0 ∧ P'.nat_deg_exists_lem (A f) = P'.nat_deg_exists_lem f - 1

def IsMatrixLinearExistsPred344 : Prop := IsMatrixLinearPropPred80 fun k F _ _ _ _ X Q => (∀ y : Place k F, ∃ d a, IsMatrixLinearNePred6 y d a) →
  ∀ Δ, Q.CoreArithmeticNs238 Δ → ∀ (o : Place k F) (m : ℤ) (i : ℕ), m ≤ 4 * genus k F - 4 →
  ∀ s ∈ box (matrixDef_200 k (.single o m)) (matrixDef_200 k (.single o m)) ⊓ matrix_det_eq_lem_252 X.D i, s ≠ 0 → ∀ P', Q.PolynomialRingsNs910 P' →
    (0 ≤ P'.nat_deg_exists_lem (Q.ι s) ∧ P'.nat_deg_exists_lem (Q.ι s) ≤ 6 * genus k F - 6) ∧
    (∃ s' ∈ CoreArithmeticNs3092 X 12 12 i, s' ≠ 0 ∧ P'.nat_deg_exists_lem (Q.ι s') = P'.nat_deg_exists_lem (Q.ι s)) ∧
    (P' ≠ Δ → ∃ s' ∈ CoreArithmeticNs3092 X 12 12 i, s' ≠ 0 ∧ P'.nat_deg_exists_lem (Q.ι s') = 0)

def IsMatrixLinearExistsPred86 : Prop := IsMatrixLinearPropPred80 fun k F _ _ _ _ _ Q => (∀ y : Place k F, ∃ d a, IsMatrixLinearNePred6 y d a) →
  ∀ Δ, Q.CoreArithmeticNs238 Δ → Q.WittSubspaceNs64 Δ 12 12 0 ∧ ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * genus k F →
    ∃ j₀ ≥ j, j₀ + 6 ≤ 6 * genus k F ∧ Q.WittSubspaceNs64 Δ 12 12 j₀

def IsMatrixLinearExistsPred554 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => (∀ y : Place k F, ∃ d a, IsMatrixLinearNePred6 y d a) →
  ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * genus k F → ∃ j₀ ≥ j, ∃ c ≥ 24, ∀ n i : ℕ, i < n * j₀ →
    Full X (12 * n + c : ℕ) (12 * n + 24 : ℕ) i

def IsAbsSumLePred18 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X _ S M => ∀ (a a' : ℤ) (i : ℕ) v,
  (∀ s ∈ sums Ω {q | M.val_le_lem_110 X a v q ≤ 1} {q | M.val_le_lem_110 X a' v q ≤ 1}, s ∈ matrix_det_eq_lem_252 X.D i →
    M.val_le_lem_110 X (a + a' + i) v (artinGaloisDef_1108 X.D i s) ≤ 1) ∧
  ∀ (I : Type) [Fintype I] (q q' : I → F), (∀ l, M.val_le_lem_110 X a v (q l) ≤ 1) → (∀ l, M.val_le_lem_110 X a' v (q' l) ≤ 1) →
    ∑ l, q l ⊗ₜ[Ω] q' l ∈ matrix_det_eq_lem_252 X.D i → ∑ l, M.norm_le_lem_972 X a (q l) v ⊗ₜ[L] M.norm_le_lem_972 X a' (q' l) v ∈ matrix_det_eq_lem_252 (S.X v).D i

def ArtinGaloisNs86 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b _ M => (∀ c, b c ≤ 1 → ∃ c', b (c - algebraMap L Ω c') < 1) ∧
  ∀ (n : ℤ) v, AbelianHeightsNs22 b (M.val_le_lem_110 X n v) (X.R n 0) ∧ (∀ (c : Ω) q, M.val_le_lem_110 X n v (c • q) = b c * M.val_le_lem_110 X n v q) ∧
  (∀ q, M.val_le_lem_110 X n v q ≤ 1 → (M.norm_le_lem_972 X n q v ≠ 0 ↔ M.val_le_lem_110 X n v q = 1)) ∧
  (1 ≤ n → AbelianHeightsNs22 b (IsAbsExistsPred188 X n b) (X.R n 0) ∧ ∀ q ∈ X.R n 0, M.val_le_lem_110 X n v q ≤ IsAbsExistsPred188 X n b q) ∧
  ∀ (r : ℕ) (e : Fin r → F), (MatrixLinearNs1310 b (M.val_le_lem_110 X n v) e → LinearIndependent L fun l => M.norm_le_lem_972 X n (e l) v) ∧
    ∀ (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.val_le_lem_110 X n v (e l) ≤ 1) → (∀ l, b (c l - algebraMap L Ω (c' l)) < 1) →
      M.norm_le_lem_972 X n (∑ l, c l • e l) v = ∑ l, c' l • M.norm_le_lem_972 X n (e l) v

def IsMatrixLinearNeZeroPred6 : Prop := IsMatrixLinearPropPred62 fun _ Ω _ _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ β ∈ S.coreArithmeticDef_324, ∀ (a a' : ℤ) (i N : ℕ),
  2 ≤ a → 2 ≤ a' → ∀ s ∈ absDef_86 X b a a' i, ∀ (c : Ω), ∀ y ∈ core_arithmetic_mem_lem_4 (IsAbsExistsPred188 X (a + a' + i) b) (X.R (a + a' + i) 0),
  c ≠ 0 → artinGaloisDef_1108 X.D i s = c • y → M.norm_le_lem_972 X (a + a' + i) y β.1 ≠ 0 →
  β.2.nat_deg_exists_lem (M.norm_le_lem_972 X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) ≤ N → (i - N : ℝ) * M.log_card_sum_le_lem β / 2 ≤ matrixLinearDef_900 (b c)

def IsMatrixLinearExistsPred458 : Prop := IsMatrixLinearPropPred62 fun L _ _ _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ β ∈ S.coreArithmeticDef_324, genus L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (n : ℤ) (μ : ℝ≥0), 1 ≤ n → μ ≠ 0 → ∃ E : SchemesCurvesNs8 L (S.K β.1),
    (E.deg_ne_lem - n : ℝ) * M.log_card_sum_le_lem β ≤ matrixLinearDef_900 μ ∧
      ∀ q ∈ X.R n 0, M.val_le_lem_110 X n β.1 q = 1 → μ * IsAbsExistsPred188 X n b q ≤ 1 → M.norm_le_lem_972 X n q β.1 ∈ matrixDef_200 L E

def IsMatrixLinearNeZeroPred20 : Prop := IsMatrixLinearPropPred62 fun L Ω _ _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ β ∈ S.coreArithmeticDef_324, genus L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → ∀ s ∈ absDef_86 X b a a' i, ∀ (c : Ω) y, c ≠ 0 →
  artinGaloisDef_1108 X.D i s = c • y → M.val_le_lem_110 X (a + a' + i) β.1 y = 1 → (4 * i - a - a' : ℝ) * M.log_card_sum_le_lem β / 2 ≤ matrixLinearDef_900 (b c)

def SumStruct86 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (n : ℤ) (m : S.CoreArithmeticNs3758 → ℕ) (t : S.CoreArithmeticNs3758 → ℕ → L),
  (∀ v, 0 < S.d v → ∑ β ∈ S.coreArithmeticDef_324 with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ y ∈ S.CoreArithmeticStepNs2 n 0, ∀ β ∈ S.coreArithmeticDef_324, ∀ N ∈ Finset.Icc 1 (m β), β.2.mvpoly_poly_tot_deg_exists_lem β.2.polynomial_rings_exists_lem_18 N (y β.1 * S.gen β ^ n) = t β N

def WittSubspaceNs224 : Prop := IsMatrixLinearPropPred62 fun _ Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ (n : ℤ) (m : S.CoreArithmeticNs3758 → ℕ) (r : ℕ) (e : Fin r → F),
  2 ≤ n → Submodule.span Ω (Set.range e) = X.R n 0 → MatrixLinearNs1310 b (IsAbsExistsPred188 X n b) e →
  (∀ v, 0 < S.d v → ∑ β ∈ S.coreArithmeticDef_324 with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ φ : {p : S.CoreArithmeticNs3758 × ℕ // p.1 ∈ S.coreArithmeticDef_324 ∧ p.2 ∈ Finset.Icc 1 (m p.1)} → Fin r, Function.Injective φ ∧
      ∀ p, M.norm_le_lem_972 X n (e (φ p)) p.1.1.1 ≠ 0 ∧ p.1.1.2.nat_deg_exists_lem (M.norm_le_lem_972 X n (e (φ p)) p.1.1.1 * S.gen p.1.1 ^ n) ≤ p.1.2

def IsPrimePrimeEqPred : Prop := IsMatrixLinearPropPred62 fun _ Ω F _ _ _ _ _ _ X b _ _ => ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → Full X a a' i →
  ∃ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω), IsSubmoduleSubmoduleExistsPred X b a a' i e c ∧ IsLogPrimeEqPred X b a a' i = ∑ l, matrixLinearDef_900 (b (c l))

def MatrixLinearNs516 : Prop := IsMatrixLinearPropPred62 fun _ Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F)
  (c : Fin r → Ω) (τ : S.CoreArithmeticNs3758 → ℝ), 3 ≤ a → 3 ≤ a' → IsSubmoduleSubmoduleExistsPred X b a a' i e c → (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) →
  (∀ v, ∑ β ∈ S.coreArithmeticDef_324 with β.1 = v, τ β ≤ S.d v) →
    (∑ β ∈ S.coreArithmeticDef_324, (2 * τ β - τ β ^ 2) * M.log_card_sum_le_lem β / 2) * (i * (i - 1) / 2) ≤ ∑ l, matrixLinearDef_900 (b (c l))

def IsSumLePred4 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ β ∈ S.coreArithmeticDef_324, genus L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F) (c : Fin r → Ω), 2 ≤ a → 2 ≤ a' → IsSubmoduleSubmoduleExistsPred X b a a' i e c →
    i * ((4 * i - a - a') * M.log_card_sum_le_lem β / 2) ≤ ∑ l, matrixLinearDef_900 (b (c l))

def IsMatrixLinearLePred126 : Prop := IsCoreArithmeticPropPred44 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genus Ω F → ∀ p, IsMatrixLinearPropPred54 L X b p →
  ∀ a a' i : ℕ, 3 ≤ a' → a' ≤ a → Full X a a' i → p * (((i * (i - a) : ℕ) : ℝ) / 2) ≤ IsLogPrimeEqPred X b a a' i

def IsPrimeSpectrumIdealNormIdealExistsPred50 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ p : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 p →
  (∀ b, IsMatrixLinearPropPred54 L C.X b.1 (p b)) → ∀ (a a' n : ℕ) (α α' : ℝ), 3 ≤ a' → a' ≤ a → (∀ i < n, Full C.X a a' i) →
  IsFinrankSubmoduleLePred8 (C.ν a) (C.X.R a 0) α → IsFinrankSubmoduleLePred8 (C.ν a') (C.X.R a' 0) α' →
    integrable_integral_eq_of_tendsto_lem p * ∑ i ∈ Finset.range n, ((i * (i - a) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range n, submoduleDef_78 (C.ν (a + a' + i)) (C.X.R (a + a' + i) 0) +
        |α + α'| * (4 * genus Ω F ^ 2 * a * a')

def ConvexMeasureNs1516 : Prop := PolynomialRingsNs74
def IsArtinGaloisEqPred156 : Prop := Inter
def IsMatrixLinearEqPred464 : Prop := SubmoduleInjStruct
def IsMatrixLinearEqPred632 : Prop := IsSubmoduleEqPred24
def IsMatrixLinearEqPred1936 : Prop := IsSubmoduleEqPred24 → IsSubmoduleLePred4
def IsMatrixLinearEqPred1176 : Prop := DegStruct10 → IsSubmoduleEqPred24 → IsSubmoduleLePred4 → IsSubmoduleEqPred20
def IsMatrixLinearEqPred288 : Prop := DegStruct10 → MatrixLinearNs824
def IsMatrixLinearEqPred1272 : Prop := DegStruct10 → MatrixLinearStruct2
def IsCoreArithmeticEqPred1986 : Prop := WittSubspaceNs58
def IsMatrixLinearEqPred766 : Prop := CombinatoricsGraphNs888
def MatrixLinearNs2436 : Prop := ArtinGaloisNs2974
def IsMatrixLinearEqPred1000 : Prop := MatrixLinearStruct18
def IsMatrixLinearEqPred2016 : Prop := ArtinGaloisNs2974 → SumStruct130
def IsMatrixLinearEqPred18 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206
def IsMatrixLinearEqPred568 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs1114
def IsMatrixLinearEqPred1226 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → CoreArithmeticNs1114 → CombinatoricsGraphNs888 → IsMatrixLinearExistsPred466
def IsMatrixLinearEqPred1262 : Prop := LinearRecurrenceNs64 → Inter → IsMatrixLinearExistsPred466 → IsMatrixLinearExistsPred472
def IsMatrixLinearEqPred744 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → IsSubmoduleExistsPred34
def IsMatrixLinearEqPred1218 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → CoreArithmeticNs1114 → CombinatoricsGraphNs888 → IsMatrixLinearExistsPred144
def IsMatrixLinearEqPred946 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → PolynomialRingsNs74 → Inter → IsMatrixLinearExistsPred466 → IsMatrixLinearExistsPred144 → IsMatrixLinearLePred36
def IsMatrixLinearEqPred490 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → PolynomialRingsNs74 → IsMatrixLinearExistsPred490
def IsMatrixLinearEqPred128 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs1114 → IsMatrixLinearExistsPred422
def IsMatrixLinearEqPred360 : Prop := LinearRecurrenceNs64 → IsMatrixLinearExistsPred422 → CoreArithmeticNs1634
def IsMatrixLinearEqPred64 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → CoreArithmeticNs1114 → IsCardExistsPred142
def IsMatrixLinearEqPred116 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → CoreArithmeticNs1114 → CombinatoricsGraphNs888 → ComplexAnalyticNs4
def IsMatrixLinearEqPred1084 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → PolynomialRingsNs74 → IsCardExistsPred142 → ComplexAnalyticNs4 → IsMatrixLinearNeZeroPred
def IsMatrixLinearEqPred1144 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → ConvexMeasureNs280
def IsMatrixLinearEqPred558 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEqPred1252
def IsMatrixLinearEqPred960 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs1114 → IsMatrixLinearExistsPred132
def IsMatrixLinearEqPred844 : Prop := LinearRecurrenceNs64 → IsMatrixLinearExistsPred132 → IsInjMemPred6
def IsMatrixLinearEqPred1650 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → IsMatrixLinearExistsPred132 → IsInjMemPred6 → WittSubspaceSetupNs
def IsMatrixLinearEqPred1558 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs1114 → IsMatrixLinearExistsPred132 → IsSumIffPred2
def IsMatrixLinearEqPred84 : Prop := LinearRecurrenceNs64 → IsMatrixLinearExistsPred132 → IsInjMemPred6 → IsSumIffPred2 → IsMatrixLinearLePred56
def IsMatrixLinearEqPred870 : Prop := MatrixLinearNs2346
def IsMatrixLinearEqPred336 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → IsSubmoduleExistsPred34 → IsMatrixLinearExistsPred132 → IsInjMemPred6 → IsSumIffPred2 → IsMatrixLinearLePred56 → MatrixLinearNs2346 → IsMatrixLinearLePred50
def IsMatrixLinearEqPred178 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → PolynomialRingsNs74 → CombinatoricsGraphNs888 → IsMatrixLinearExistsPred132 → IsInjMemPred6 → IsMatrixLinearExistsPred98
def IsMatrixLinearEqPred330 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs1114 → IsMatrixLinearExistsPred374
def IsMatrixLinearEqPred1832 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs1114 → CoreArithmeticNs1634 → IsMatrixLinearExistsPred132 → WittSubspaceSetupNs → ArtinGaloisNs72
def IsMatrixLinearEqPred1134 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs206 → IsMatrixLinearExistsPred132 → IsInjMemPred6 → IsSumIffPred2 → IsMatrixLinearExistsPred374 → ArtinGaloisNs72 → IsMatrixLinearExistsPred344
def IsMatrixLinearEqPred1426 : Prop := LinearRecurrenceNs64 → IsMatrixLinearExistsPred472 → IsMatrixLinearExistsPred132 → IsInjMemPred6 → IsSumIffPred2 → IsMatrixLinearExistsPred98 → IsMatrixLinearExistsPred344 → IsMatrixLinearExistsPred86
def IsMatrixLinearEqPred1584 : Prop := IsMatrixLinearEqPred1252 → WittSubspaceSetupNs → IsMatrixLinearExistsPred86 → IsMatrixLinearExistsPred490 → IsMatrixLinearLePred50 → IsMatrixLinearLePred36 → IsMatrixLinearExistsPred554
def IsMatrixLinearEqPred656 : Prop := CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → CombinatoricsGraphNs888 → IsAbsSumLePred18
def IsMatrixLinearEqPred446 : Prop := LinearRecurrenceNs64 → DegStruct10 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → ArtinGaloisNs86
def IsMatrixLinearEqPred918 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → IsMatrixLinearExistsPred354 → CombinatoricsGraphNs888 → MatrixLinearStruct18 → SumStruct130 → IsMatrixLinearNeZeroPred6
def IsMatrixLinearEqPred8 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → ArtinGaloisNs86 → IsMatrixLinearExistsPred458
def IsMatrixLinearEqPred578 : Prop := CoreArithmeticNs3288 → MatrixLinearNs824 → IsMatrixLinearNeZeroPred → IsAbsSumLePred18 → ArtinGaloisNs86 → IsMatrixLinearExistsPred458 → IsMatrixLinearNeZeroPred20
def IsMatrixLinearEqPred52 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → ConvexMeasureNs280 → SumStruct86
def IsArtinGaloisEqPred716 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → SubmoduleInjStruct → ArtinGaloisNs86 → SumStruct86 → WittSubspaceNs224
def IsMatrixLinearEqPred914 : Prop := DegStruct10 → WittSubspaceWeightsNs4 → IsSubmoduleLePred4 → IsAbsSumLePred18 → ArtinGaloisNs86 → IsPrimePrimeEqPred
def IsMatrixLinearEqPred896 : Prop := CoreArithmeticNs3288 → IsMatrixLinearNeZeroPred6 → WittSubspaceNs224 → MatrixLinearNs516
def IsMatrixLinearEqPred202 : Prop := ArtinGaloisNs86 → IsMatrixLinearNeZeroPred20 → WittSubspaceNs224 → IsSumLePred4
def IsMatrixLinearEqPred42 : Prop := CoreArithmeticNs3288 → IsPrimePrimeEqPred → MatrixLinearNs516 → IsSumLePred4 → IsMatrixLinearLePred126
def IsMatrixLinearEqPred478 : Prop :=
  LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → Inter → IsSubmoduleLePred4 → IsSubmoduleEqPred20 → MatrixLinearStruct2 → IsMatrixLinearLePred126 → IsPrimeSpectrumIdealNormIdealExistsPred50
def PolynomialRingsNs1688 : Prop := MatrixLinearStruct8 → IsMatrixLinearEqPred1982 → Positivity → IsMatrixLinearExistsPred554 → IsPrimeSpectrumIdealNormIdealExistsPred50 → WittSubspaceNs58 → WittSubspaceWeightsNs

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
