import Proofs.ArtinGalois.ParshinMvpolyPolyEq
import Proofs.SchemesCurves.ParshinSchemePred10
import Proofs.ArtinGalois.DynamicalSettingDynClosed2

noncomputable section

namespace Arithmetic2.Parshin

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting MvPolynomial
open scoped Classical

def ht {ι : Type} [Finite ι] (a : ι → ArtinGaloisStruct462) : ℝ := height_2 fun o : Option ι => o.elim 1 a

abbrev up {E : Type} [Field E] [Algebra E ArtinGaloisStruct462] (a : E) : ArtinGaloisStruct462 := algebraMap E ArtinGaloisStruct462 a

def ArtinGaloisNs846 (E : Type) [Field E] [Algebra E ArtinGaloisStruct462] (a : ArtinGaloisStruct462) : Prop := ∃ c : E, up c = a

structure Ext (E : Type) [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] where
  inf : InfinitePlace E → AbsoluteValue ArtinGaloisStruct462 ℝ
  fin : FinitePlace E → AbsoluteValue ArtinGaloisStruct462 ℝ
  inf_eq : ∀ v (a : E), inf v (up a) = v a
  mvpoly_poly_exists_lem_152 : ∀ v (a : E), fin v (up a) = v a

def Ext.matrix_linear_eq_lem_60 {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] (T : Ext E) (φ : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ) : ℝ :=
  ∑ v, v.mult * φ (T.inf v) + ∑ᶠ v, φ (T.fin v)

structure Plane (F K : Type) [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] (n : ℕ) where
  ρ : (ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) →* (K ≃+* K)
  z : Fin 2 → K
  G : MvPolynomial (Fin 2) ArtinGaloisStruct462
  mvpoly_poly_eq_lem_416 : ∀ γ c, ρ γ (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K (γ c)
  fix : ∀ γ i, ρ γ (z i) = z i
  CombinatoricsGraphNs350 : SmoothCurve.MatrixLinearNs1476 n z G
  rat : ∀ m, ArtinGaloisNs846 F (G.coeff m)

variable {F K : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ} (C : Plane F K n)

def Plane.H : ℝ := ht fun m : C.G.support => C.G.coeff m

def Plane.WittSubspaceNs42 (E : Type) [Field E] [Algebra E ArtinGaloisStruct462] (φ : K) : Prop := ∀ γ, (∀ a : E, γ (up a) = up a) → C.ρ γ φ = φ

def convex_measure_le_of_zmod_lem (n₀ n₁ : ℕ) : Finset ℕ := {2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1}

def CoreArithmeticNs2844 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462) : Prop :=
  n' + r = s ∧ LinearIndependent ArtinGaloisStruct462 u ∧ LinearIndependent ArtinGaloisStruct462 (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

section

variable (g n₀ n₁ N₀ m : ℕ) (X : Frame ArtinGaloisStruct462 K) {s : ℕ} (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K)

def wittSubspaceDef_946 {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (w : ℕ)
    (f : Fin r → K) (Q : Fin r → Place k K) : ℝ :=
  v (Matrix.of fun i j => (Q j).val (f i)).det * ∏ j, (⨅ l, v ((Q j).val X.x - b l)) ^ w

structure ConvexMeasurePermNs [NumberField F] (A₀ : ℝ) : Prop where
  branch : MatrixLinearNs118 X b
  card : deg_ne_lem X + s ≤ N₀
  ne : ∀ i, b i ≠ 0
  schemes_curves_eq_lem_248 : ∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) i, ∃ j, γ (b i) = b j
  rat : C.WittSubspaceNs42 F X.x ∧ ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (e w j)
  height : ht b ≤ A₀ * (C.H + 1)
  sum_ne_zero_of_abs_lem : ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (A₀ * (C.H + 1)) ∧ ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ,
    IsNonarchimedean v → v (N₀.factorial : ArtinGaloisStruct462) = 1 → ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, MatrixLinearExpansionNs v X b w (e w) (-Real.log (v M))

def IsMatrixLinearExistsPred40 {r : ℕ} (u : Fin r → Fin s → ArtinGaloisStruct462) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span ArtinGaloisStruct462 (.range f) = X.R m 0 → ∃ Z : Finset ArtinGaloisStruct462, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E ArtinGaloisStruct462] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ), (∀ a ∈ Z, ArtinGaloisNs846 E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → Place ArtinGaloisStruct462 K, (∀ j, (Q j).suppSumProdDef 0 X.x) →
    Real.exp (l v) * wittSubspaceDef_946 v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * artin_galois_exists_lem_16 (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * artin_galois_exists_lem_16 (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : ArtinGaloisStruct462) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ),
    0 ≤ θ ∧ CoreArithmeticNs156 (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) ν u 0 θ ∧
    (2 * g - 2) * (θ + artin_galois_exists_lem_16 (T.fin v) b u r - artin_galois_exists_lem_16 (T.fin v) b u 1) + 3 * ν * tau_2 (T.fin v) (up (q ν)) ≤ y (T.fin v)) →
    T.matrix_linear_eq_lem_60 l ≤ m * (m - 1) / 2 * T.matrix_linear_eq_lem_60 y + finrank ℚ E * (A + ε * h)

end

def SchemesCurvesGaloisNs : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (C : Plane F K n), genus ArtinGaloisStruct462 K = g →
    ∃ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K), ConvexMeasurePermNs C g n₀ n₁ N₀ X b e A₀ ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → ArtinGaloisStruct462), CoreArithmeticNs2844 p b u → ∀ ε > 0,
        IsMatrixLinearExistsPred40 g n₀ n₁ N₀ m X b e u ε (A₀ * (C.H + 1) + A m s n' p ε)

section

variable (X : Frame ArtinGaloisStruct462 K)

def IsArtinGaloisPropPred20 (V : ValuationSubring K) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) : Prop := ∀ a, algebraMap ArtinGaloisStruct462 K a ∈ V ↔ v a ≤ 1

def IsFinPlaceExistsPred6 (A : Set K) (w : ℕ) (φ : K) : Prop := ∃ c ∈ A, ∃ u, φ = c * (X.D u / u) ^ w

def IsSubmoduleSumFinPlaceIffPred [NumberField F] (g : ℕ) (l : FinitePlace F) (ν : ℕ) : Prop := ∃ (G : ∀ w, Fin (dim g w) → K)
  (T : Finset (Set K)), (∀ w ≥ 2, Submodule.span ArtinGaloisStruct462 (.range (G w)) = X.R w 0 ∧ ∀ j, C.WittSubspaceNs42 F (G w j)) ∧
  ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → ArtinGaloisStruct462) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, IsArtinGaloisPropPred20 V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, IsArtinGaloisPropPred20 V v → ∃ θ, θ ≠ 0 ∧ IsFinPlaceExistsPred6 X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.WittSubspaceNs42 F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap ArtinGaloisStruct462 K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → IsFinPlaceExistsPred6 X V.nonunits 2 (G 2 j))

def IsPolyNormIntegralLePred (σ : ArtinGaloisStruct462 →+* ℂ) (m : ℕ) (φ : K) : Prop := ∀ (Y : Frame ArtinGaloisStruct462 K) (d p : Polynomial ArtinGaloisStruct462) (i : ℕ),
  C.WittSubspaceNs42 F Y.x → 0 < i → Polynomial.aeval (AdjoinSimple.gen ArtinGaloisStruct462 Y.x) p =
    Algebra.trace ArtinGaloisStruct462⟮Y.x⟯ K ((φ * (Y.D X.x * Polynomial.aeval Y.x d) ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖d.eval₂ σ T‖ ^ 2) ≤ 1

end

def IsAbelianHeightsExistsPred270 : Prop := ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ,
  ∀ (F E K : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] [Field K]
    [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (C : Plane F K n) (X : Frame ArtinGaloisStruct462 K) (r : FinitePlace F →₀ ℕ) (N : ℕ) (s : Fin N → K)
    (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
    ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E → finrank ℚ F ≤ d → genus ArtinGaloisStruct462 K = g → C.WittSubspaceNs42 F X.x →
    (∀ l, 2 * g - 2 ≤ r l ∨ ∃ ν, IsSubmoduleSumFinPlaceIffPred C X g l ν ∧ 3 * ν ≤ r l) → (∀ j, C.WittSubspaceNs42 E (s j)) → LinearIndependent ArtinGaloisStruct462 s →
    Submodule.span ArtinGaloisStruct462 (.range s) = X.R m 0 →
    (∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : ArtinGaloisStruct462 →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) → IsPolyNormIntegralLePred C X σ m (∑ j, up (γ v i j) • s j)) →
    (∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue ArtinGaloisStruct462 ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
      IsArtinGaloisPropPred20 V v' → IsFinPlaceExistsPred6 X V m (∑ j, up (γ' v i j) • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
      ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤
        finrank ℚ E * (m ^ 2 / 2 * ((r.sum (fun l k => k * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) +
          (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) / finrank ℚ F + ε * C.H) + A)

end Arithmetic2.Parshin
