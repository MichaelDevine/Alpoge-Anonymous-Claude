import Proofs.CoreArithmetic.HCoreArithmetic490
import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
import Proofs.PolynomialRings.PolynomialRingsNs1194CoreArithmeticNs2564
import Proofs.PolynomialRings.ArtinGaloisNs2080MatrixLinearNs1698
import Proofs.ArtinGalois.MatrixLinearNs1030ArtinGaloisNs818

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080
open Matrix MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 PureShimura.H ArtinGaloisNs2270
open PureShimura.ArtinGaloisNs2080 hiding PolynomialRingsNs410
open PureShimuraBounds.H (Le)
open PureShimuraBounds.PolynomialRingsNs1402 (CoreArithmeticNs782 PolynomialRingsNs402 CoreArithmeticNs1462)
open MatrixLinearNs2372.CurveReduction (IsCoeffNatDegMvpolyLePred mvpolyPolyDef_146)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
open scoped IntermediateField
abbrev CoreArithmeticNs2466 := PureShimura.N.MatrixLinearNs1030.ArtinGaloisNs818
def MvpolyPolyStruct378 (R : ℕ) : AlgClosureLoc10 := .adjoin ℚ {z | PolynomialRingsNs410 R z}
def CoreArithmeticNs1236 (K : AlgClosureLoc10) (R : ℕ) : Prop := FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ R ∧
  ∃ d ≤ R, 0 < d ∧ ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | CoreArithmeticNs2466 K d ω}

def IsGaloisExistsPred2 : Prop := ∀ R, ContainsSpecialLinear R → CoreArithmeticNs1236 (MvpolyPolyStruct378 R) (A 9 R) ∧ IsGalois ℚ (MvpolyPolyStruct378 R) ∧ (∀ z, PolynomialRingsNs410 R z → CoreArithmeticNs2466 (MvpolyPolyStruct378 R) (R + 1).factorial z) ∧
  ∃ θ, PolynomialRingsNs410 (A 1 R) θ ∧ IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = MvpolyPolyStruct378 R
def IsMvpolyPolyTotDegExistsPred32 : Prop := ∀ R (f : Polynomial ℤ), ContainsSpecialLinear R → f.natDegree ≤ R → (∀ i, |f.coeff i| ≤ R) → f.Monic → 0 < f.natDegree →
  Le R 30 (IsMvpolyPolyCardExistsPred10 fun h : IsPolyPrimeSeparableExistsPred ∧ f.Monic ∧ 0 < f.natDegree ∧ (f.map (Int.castRingHom ℚ)).Separable => h.1 f h.2.1 h.2.2.1 h.2.2.2)
def IsMvpolyPolyCoeffEqPred2 : Prop := IsMatrixPrimePropPred2 fun Ω _ _ N submoduleAbsDef_18 => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → Ω) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ) (K : AlgClosureLoc10) (R d : ℕ), ContainsSpecialLinear R → CoreArithmeticNs1236 K R → Fintype.card ι + n + N ≤ R →
  0 < d → d ≤ R → (P.totalDegree ≤ R ∧ ∀ t r, (Q t r).totalDegree ≤ R) → (∀ ν, CoreArithmeticNs2466 K d (P.coeff ν) ∧ ∀ t r, CoreArithmeticNs2466 K d ((Q t r).coeff ν)) →
  CoreArithmeticNs2466 K d l → (∀ a, CoreArithmeticNs2466 K d (Λ a) ∧ ∀ r, CoreArithmeticNs2466 K d (submoduleAbsDef_18.mvpoly_poly_ideal_eq_zero_lem_10 [a] (G (b r)))) → (∀ t, CoreArithmeticNs2466 K d (submoduleAbsDef_18.ev (G t))) → submoduleAbsDef_18.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * submoduleAbsDef_18.d a (G t) = ∑ r, aeval G (Q t r) * submoduleAbsDef_18.d a (G (b r))) →
  (∀ w r, submoduleAbsDef_18.mvpoly_poly_ideal_eq_zero_lem_10 w (G (b' r)) = l * (w.map Λ).prod * submoduleAbsDef_18.mvpoly_poly_ideal_eq_zero_lem_10 w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : CoreArithmeticNs1920 n ℂ) - of fun r s => submoduleAbsDef_18.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  Le R 40 fun c => ∀ M, PureShimura.N.MatrixLinearNs466 K (submoduleAbsDef_18.IsAbsExistsPred204 G M) (2 ^ (M + 2) ^ c)
def IsMvpolyPolyDetExistsPred8 : Prop := IsMatrixPrimePropPred2 fun Ω _ _ N submoduleAbsDef_18 => IsDomain Ω → submoduleAbsDef_18.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → Ω) (I : Fin (N + 1) → κ) R, ContainsSpecialLinear R →
  Fintype.card κ + N ≤ R → submoduleAbsDef_18.ev (submoduleAbsDef_18.matrix_linear_ne_zero_lem_760 (φ ∘ I)).det ≠ 0 → (∀ a, ∃ e ≤ R, ∃ P : MvPolynomial (Option (Fin (N + 1))) ℂ, P ≠ 0 ∧
    P.IsHomogeneous e ∧ aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  Le R 30 fun c => ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → submoduleAbsDef_18.Flat (c * e) (aeval φ P) → aeval φ P = 0
def MatrixLinearNs1450 : Prop := ∀ R K r, ContainsSpecialLinear R → CoreArithmeticNs1236 K R → r ≤ R → Le R 30 (IsMvpolyPolyCardExistsPred10 fun h : PureShimura.ArtinGaloisNs2080.MatrixLinearNs1450 ∧ FiniteDimensional ℚ K => h.1 K r h.2)
def IsDetAbsExistsPred : Prop := ∀ R K N k, ContainsSpecialLinear R → N + k ≤ R → Le R 30 (IsMvpolyPolyCardExistsPred10 fun h : PureShimura.ArtinGaloisNs2080.IsDetAbsExistsPred => h K N k)

def IsSumExistsPred130 : Prop := ∀ (R N : ℕ) (J W : CoreArithmeticNs1920 (N + 1) ℂ) (T : CoreArithmeticNs1920 N ℂ), ContainsSpecialLinear R → N < R → (∀ i j, PolynomialRingsNs410 R (J i j)) → (∀ i, PolynomialRingsNs410 R (W i 0)) → W.det ≠ 0 →
  J * W = W * core_arithmetic_eq_lem_17920 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : CoreArithmeticNs1920 N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, PolynomialRingsNs410 (A 30 R) (Λ a)) ∧ ∀ i j, PolynomialRingsNs410 (A 30 R) ((W * core_arithmetic_eq_lem_17920 1 0 P) i j)
def ArtinGaloisNs2926 {κ : Type} (Z : (κ → ℂ) → Prop) : Prop := ∀ p, Z p → ∀ s : ℂ, s ≠ 0 → Z (s • p)
def MvpolyPolyStruct108 : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (Z : (κ → ℂ) → Prop) (u : τ → κ) R, ContainsSpecialLinear R → Fintype.card κ + Fintype.card τ ≤ R →
  IsArtinGaloisEqPred1512 R Z → ArtinGaloisNs2926 Z → (∃ P ≠ 0, ∀ p, Z p → eval (p ∘ u) P = 0) → Le R 20 fun e => ∃ P ≠ 0, P.IsHomogeneous e ∧ ∀ p, Z p → eval (p ∘ u) P = 0
def MvpolyPolyCardStruct74 : Prop := ∀ (σ : Type) [Fintype σ] (𝓕 : Set ((σ → ℂ) → ℂ)) (g : (σ → ℂ) → ℂ) R, ContainsSpecialLinear R → Fintype.card σ ≤ R →
  (∀ f ∈ insert g 𝓕, MatrixLinearNs2040 ℂ R f) → (∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) →
  ∀ O : ValuationSubring ℂ, O.valuation ((A 9 R).factorial : ℂ) = 1 → ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) →
    O.valuation (g x) < 1
def IsMvpolyPolyPropPred196 {Ω ι : Type} [CommRing Ω] [Algebra ℂ Ω] {N : ℕ} (submoduleAbsDef_18 : PureShimura.ArtinGaloisNs2080.MatrixLinearNs1698 Ω N) (G : ι → Ω) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := submoduleAbsDef_18.ev (aeval G P) = 1 ∧ ∀ t, aeval G P * G t = ∑ r, aeval G (Q t r) * G (b r) ∧
  ∀ a, aeval G P * submoduleAbsDef_18.d a (G t) = ∑ r, aeval G (Q t r) * submoduleAbsDef_18.d a (G (b r))
def IsMvpolyPolyDetIffPred : Prop := IsMatrixPrimePropPred2 fun Ω _ _ N submoduleAbsDef_18 => IsDomain Ω → ∀ (ι : Type) [Fintype ι] (G : ι → Ω) (b : Fin (N + 1) → ι) (Z : (ι → ℂ) → Prop) R j P Q,
  ContainsSpecialLinear R → Fintype.card ι + N + j < R → IsArtinGaloisEqPred1512 R Z → ArtinGaloisNs2926 Z →
  (∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → (aeval G f = 0 ↔ ∀ p, Z p → eval p f = 0)) → (submoduleAbsDef_18.matrix_linear_ne_zero_lem_760 (G ∘ b)).det ≠ 0 →
  (∀ t, ∃ e, ∃ f : MvPolynomial (Option (Fin (N + 1))) ℂ, f ≠ 0 ∧ f.IsHomogeneous e ∧ aeval (fun o : Option _ => G (o.elim t b)) f = 0) →
  (∀ t, PolynomialRingsNs410 R (submoduleAbsDef_18.ev (G t))) → (P.IsHomogeneous j ∧ ∀ t r, (Q t r).IsHomogeneous j) → IsMvpolyPolyPropPred196 submoduleAbsDef_18 G b P Q →
  ∃ P' Q', (PolynomialRingsNs8 (A 40 R) P' ∧ ∀ t r, PolynomialRingsNs8 (A 40 R) (Q' t r)) ∧ IsMvpolyPolyPropPred196 submoduleAbsDef_18 G b P' Q'

def PolynomialRingsNs64 {n : ℕ} (K : AlgClosureLoc10) (q : ℕ) (α g : CoreArithmeticNs1920 n ℚ) : Prop := ∀ v (μ : ℂ), coeff_deg_sum_mem_lem α *ᵥ v = μ • v → ∃ l, CoreArithmeticNs2466 K q l ∧ coeff_deg_sum_mem_lem g *ᵥ v = l • v
def artinGaloisDef_140 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) := IsMvpolyPolyCardExistsPred10 fun h : IsValExistsPred24 ∧ D.CombinatoricsGraphNs366 y => h.1 D y h.2
def IsPrimeValExistsPred14 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (K : AlgClosureLoc10) (α : CoreArithmeticNs1920 D.n ℚ) (N₀ c : ℕ) : Prop := ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, complexAnalyticDef_62 D q g ∧ (matrix_linear_eq_lem_120 D g y = y ∧ PolynomialRingsNs64 K q α g) ∧ ∀ i j,
      O.valuation ((coeff_deg_sum_mem_lem g * (D.mvpoly_poly_coeff_ne_zero_lem y).map σ : CoreArithmeticNs1920 D.n ℂ) i j) < 1 ∧ ((1 - (D.mvpoly_poly_coeff_ne_zero_lem y).map σ) * coeff_deg_sum_mem_lem g⁻¹ : CoreArithmeticNs1920 D.n ℂ) i j ∈ O
def IsSumLtPred2 : Prop := ∀ D R y N₀, ArtinGaloisNs818 D R → CoreArithmeticNs782 D R y → 0 < N₀ → N₀ ≤ R → ∃ α, (Le R 80 fun q => 0 < q ∧ complexAnalyticDef_62 D q α) ∧ MatrixLinearNs1734 (A 80 R) α ∧
  artinGaloisDef_140 D y α ∧ Le R 80 (IsPrimeValExistsPred14 D y (MvpolyPolyStruct378 R) α N₀)
def IsPolynomialRingsLePred174 : Prop := ∀ D R, ∀ y ∈ D.X, ArtinGaloisNs818 D R → IsAbsExistsPred132 D 3 R → IsArtinGaloisEqPred1018 ℝ R y → Le R 60 fun N₀ => ∃ Δ,
  norm_le_of_abs_lem_20 (fun h : PureShimura.H.IsPolynomialRingsLePred174 ∧ y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (D.mvpoly_poly_coeff_ne_zero_lem y i j) => h.1 D y h.2.1 h.2.2) N₀ Δ

def IsArtinGaloisExistsPred436 {κ : Type} (D : PolynomialRingsNs280) (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (p : κ → ℂ) : Prop := ∃ x ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ p = s • θ x
section
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (c : ComplexAnalyticNs30 D) (k R : ℕ)
def coreArithmeticDef_1170 (z : ℂ) : Prop := z ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous ((c.N + 1) * k + 1) ∧
  (∀ ν, PolynomialRingsNs410 R (Q.coeff ν)) ∧ ∀ x ∈ D.X, z * MatrixLinearNs806.deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) x ^ k = eval (C.θ 3 x) Q
def CoreArithmeticStruct98 (y : IsPolynomialRingsEqPred490 D.n ℝ) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ M k', 0 < M ∧ 3 ∣ M ∧ AbelianHeightsNs16.ConvexMeasureNs1494 D M (C.θ M) k' ∧ k' + C.r M ≤ R ∧
  (∀ i, D.ArtinGaloisNs1316 M k (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i))) ∧ IsArtinGaloisEqPred1512 R (IsArtinGaloisExistsPred436 D (C.θ M)) ∧ PolynomialRingsNs402 R (C.θ M y) ∧ PolynomialRingsNs402 R (C.θ 3 y) ∧ ∀ i,
    CoreArithmeticNs1462 D (PolynomialRingsNs410 R) k (C.θ M) (fun x j => mvpolyPolyDef_720 C i x ^ (k' - 1) * mvpolyPolyDef_720 C j x) ∧
    CoreArithmeticNs1462 D (PolynomialRingsNs410 R) k (C.θ M) fun x j => mvpolyPolyDef_720 C i x ^ (k' - 1) * cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C j) x
structure CoreArithmeticNs598 (ζ z : ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (α : CoreArithmeticNs1920 D.n ℚ) : Prop where
  sd : ArtinGaloisNs818 D R ∧ CoreArithmeticNs782 D R y ∧ MatrixLinearNs1734 R α ∧ c.N + k + C.r 3 ≤ R
  convexMeasureDef_860 : IsNormExistsPred56 C c k ζ z ∧ coreArithmeticDef_1170 C c k R z
  norm_sum_eq_lem_28 : artinGaloisDef_140 D y α
  polynomial_rings_eq_of_mvpoly_poly_lem_1356 : CoreArithmeticStruct98 C k R y α
end
def IsPolynomialRingsExistsPred296 : Prop := IsPolynomialRingsEqPred1004 fun _ C c k => ∀ R z ζ, coreArithmeticDef_1170 C c k R z → IsArtinGaloisMemPred14 C ζ → MvpolyPolyStruct378 R ≤ ℚ⟮ζ⟯ → IsNormExistsPred56 C c k ζ z
def IsDetIffPred4 : Prop := IsPolynomialRingsEqPred1004 fun D C c k => ∀ R ζ z y α, CoreArithmeticNs598 C c k R ζ z y α → ∃ (Ω : Type) (_ : CommRing Ω) (_ : Algebra ℂ Ω) (submoduleAbsDef_18 : PureShimura.ArtinGaloisNs2080.MatrixLinearNs1698 Ω c.N)
  (τ : CoreArithmeticNs3660 D →ₐ[ℂ] Ω) (e : Ω) (K : AlgClosureLoc10) (c₀ : ℕ) (t : Fin (C.r 3) → CoreArithmeticNs3660 D), IsDomain Ω ∧ submoduleAbsDef_18.Loc ∧ e ≠ 0 ∧ (CoreArithmeticNs1236 K (A 250 R) ∧ c₀ ≤ A 250 R) ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = mvpolyPolyDef_720 C i) ∧ (∃ I, submoduleAbsDef_18.ev (submoduleAbsDef_18.matrix_linear_ne_zero_lem_760 ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → PureShimura.N.MatrixLinearNs466 K (submoduleAbsDef_18.IsAbsExistsPred204 (fun i => e * τ (t i)) M ∪ submoduleAbsDef_18.IsAbsExistsPred204 (fun f : {f : CoreArithmeticNs3660 D // ∃ g a, MatrixLinearNs2350 D q g ∧ (matrix_linear_eq_lem_120 D g y = y ∧
    PolynomialRingsNs64 (MvpolyPolyStruct378 R) q α g) ∧ f.1 = z • matrix_det_ne_zero_of_lin_indep_lem_4 C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def IsCardExistsPred134 : Prop := IsPolynomialRingsEqPred1004 fun D C c k => ∀ R ζ z y α, CoreArithmeticNs598 C c k R ζ z y α → IsArtinGaloisEqPred1512 R (IsArtinGaloisExistsPred436 D (C.θ 3)) → Le R 320 fun c₀ => ∀ q, 0 < q →
  ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧ IsCoeffNatDegMvpolyLePred p ((q + 2) ^ c₀) ∧ IsMvpolyPolyExistsPred160 ((c.N + 1) * k + 1) p ∧ ∀ g, complexAnalyticDef_62 D q g →
    (matrix_linear_eq_lem_120 D g y = y ∧ PolynomialRingsNs64 (MvpolyPolyStruct378 R) q α g) → ∀ a, ∀ x ∈ D.X, p.eval₂ (mvpolyPolyDef_146 (C.θ 3 x)) (n * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k g a x)) = 0
variable (F : ℕ → ℕ)
def IsArtinGaloisMemPred6 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (R : ℕ) : Prop := ArtinGaloisNs818 D R ∧ IsAbsExistsPred132 D 3 R ∧ PolynomialRingsNs410 R (C.ζ 3) ∧ IsArtinGaloisEqPred1512 R (IsArtinGaloisExistsPred436 D (C.θ 3)) ∧ ∃ c k z y,
  AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k ∧ c.N + k + C.r 3 ≤ R ∧ coreArithmeticDef_1170 C c k R z ∧ CoreArithmeticNs782 D R y ∧
    ∀ B ≥ R, ∀ q ≤ B, ∀ α, 0 < q → complexAnalyticDef_62 D q α → MatrixLinearNs1734 B α → CoreArithmeticStruct98 C k (F B) y α
def IsMatrixLinearExistsPred296 : Prop := ∀ F, PolynomialRingsNs712 F → ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) R, IsArtinGaloisMemPred6 F C R → PureShimuraBounds.H.IsCoreArithmeticExistsPred432 (IsCombinatoricsGraphLePred60 F R) C
def IsArtinGaloisEqPred1272 : Prop := ∀ F, PolynomialRingsNs712 F → ∀ S, ExplicitInequalities F S → PolynomialRingsNs736.CombinatoricsGraphNs366 F → PolynomialRingsNs1194.IsPolynomialRingsEqPred1030 F → PolynomialRingsNs1194.IsFinrankLogAbsExistsPred F S → PolynomialRingsNs1194.IsPolynomialRingsLePred28 F S → PolynomialRingsNs1402.IsArtinGaloisLePred14 (IsCombinatoricsGraphLePred60 F) →
  ∀ D R, ArtinGaloisNs818 D R → IsArtinGaloisMemPred6 (IsCombinatoricsGraphLePred60^[3] F) (S.C D) (IsCombinatoricsGraphLePred60^[3] F R)
def MatrixLinearNs2598 : Prop := ∀ F (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) R k, IsArtinGaloisMemPred6 F C R → (∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i) →
  ∃ ζ, PolynomialRingsNs410 (A 1 R) ζ ∧ IsMvpolyPolyCardExistsPred10 (fun h : PureShimura.H.MatrixLinearNs2598 ∧ ∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i => h.1 D C k h.2) ζ
end PureShimuraBounds.ArtinGaloisNs2080
