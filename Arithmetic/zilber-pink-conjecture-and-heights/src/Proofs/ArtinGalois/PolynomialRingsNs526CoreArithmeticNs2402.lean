import Proofs.SchemesCurves.PolynomialRingsNs526AlgebraicNumbers
import Proofs.SchemesCurves.MatrixLinearNs2048ContEq14
import Proofs.ArtinGalois.CoreArithmeticNs3762AbsStruct20

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix MvPolynomial NumberField Filter Topology PureShimura.CoreArithmeticNs3762
open MatrixLinearNs2048 (MatrixLinearNs1610 ArtinGaloisNs1534 MatrixLinearNs62 ArtinGaloisNs2926)
open Subring (inclusion closure)

abbrev CoreArithmeticNs2402 := IntermediateField ℚ ℂ
def ConvexMeasureConeNs2 (K : CoreArithmeticNs2402) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ K, σ a = a
def ConvexMeasureNs412 (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M
def MatrixLinearNs2044 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (σ : ℂ ≃+* ℂ) (M : ℕ) : Prop := ∃ y y' u, C.SchemesCurvesNs244 σ y y' u ∧ MatrixLinearNs774 M (u M) 1
structure ArtinGaloisNs530 (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (s : WittSubspaceNs8) (K : CoreArithmeticNs2402) where
  F : Type
  [polynomialRingsDef_528 : Field F]
  [alg : Algebra AlgebraicNumbers F]
  L : IsPolynomialRingsEqPred490 D.n ℝ → Subring F
  ev : ∀ y, L y →+* ℂ
  π : CoreArithmeticNs1920 D.n ℚ → F ≃ₐ[AlgebraicNumbers] F
  k : ℕ
  ζ : CoreArithmeticNs1920 D.n ℚ → Fin (C.r 3) → F
  κ : 𝓞 K →+* F
  n : ℕ
  i : Fin n → Fin (C.r 3)
  U : Fin n → MvPolynomial (Fin (C.r 3)) (𝓞 K)
  S : Fin n → Subring F
  P : ∀ j, MatrixLinearNs1610 (S j) s.N s.m
  d : Fin n → Fin s.m → Derivation ℤ F F
  𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  E : Fin n → IsPolynomialRingsEqPred490 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  c : Fin n → Fin n → CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 s.N F
attribute [instance] ArtinGaloisNs530.polynomialRingsDef_528 ArtinGaloisNs530.alg
namespace ArtinGaloisNs530
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} (W : ArtinGaloisNs530 D C s K)
def PolynomialRingsNs1928 (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : W.F) (z : ℂ) : Prop := y ∈ D.X ∧ ∃ h : a ∈ W.L y, W.ev y ⟨a, h⟩ = z
def ArtinGaloisNs1088 {S : Subring W.F} (y : IsPolynomialRingsEqPred490 D.n ℝ) (ε : S →+* ℂ) : Prop := ∀ a : S, W.PolynomialRingsNs1928 y a (ε a)
def f (i l : Fin (C.r 3)) : W.F := W.ζ 1 l / W.ζ 1 i
def ConvexMeasureSitesNs (M : ℕ) : Subring W.F := ⨅ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, RingHom.eqLocus (W.π (matrixMatrixDef_106 γ.1) : W.F →+* W.F) (.id _)
def Z (O : Subring ℂ) (i : Fin (C.r 3)) : Subring W.F := IsAbelianHeightsLePred24 W.F O ⊔ closure (Set.range (W.f i))
def artinGaloisDef_822 (S : Subring W.F) : Subring W.F := (integralClosure S W.F).toSubring
def B (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) : Subring W.F := W.ConvexMeasureSitesNs M ⊓ W.artinGaloisDef_822 (W.Z O i)
def h (i : Fin (C.r 3)) (j' : Fin W.n) (α : CoreArithmeticNs1920 D.n ℚ) : W.F := eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) (W.U j')
def pS (α : CoreArithmeticNs1920 D.n ℚ) (S : Subring W.F) : Subring W.F := S.map (W.π α : W.F →+* W.F)
def SchemesCurvesNs856 (O : Subring ℂ) (M : ℕ) : Prop := ∀ j, ∃ l : W.S j ⊔ IsAbelianHeightsLePred24 W.F O ≤ W.S j ⊔ W.B O M (W.i j), (inclusion l).Etale ∧ (inclusion l).Finite
def CoreArithmeticNs3204 (σ : ℂ ≃+* ℂ) (M : ℕ) (u₀ : CoreArithmeticNs1920 D.n ℤ) (a a' : W.F) : Prop :=
  ∀ y y' u z, C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) u₀ → W.PolynomialRingsNs1928 y a z → W.PolynomialRingsNs1928 y' a' (σ z)
structure ConvexMeasureNs1594 (σ : ℂ ≃+* ℂ) (u₀ : ℕ → CoreArithmeticNs1920 D.n ℤ) (Ψ : W.F ≃+* W.F) : Prop where
  cs : ∀ c c' : AlgebraicNumbers, c'.1 = σ c → Ψ (algebraMap _ _ c) = algebraMap _ _ c'
  fx : ∀ i l, Ψ (W.f i l) = W.f i l
  lv : ∀ M, ConvexMeasureNs412 M → ∀ a, (Ψ a ∈ W.ConvexMeasureSitesNs M ↔ a ∈ W.ConvexMeasureSitesNs M) ∧ (a ∈ W.ConvexMeasureSitesNs M → W.CoreArithmeticNs3204 σ M (u₀ M) a (Ψ a))
  hk : ∀ d α β x x' u, ArtinGaloisNs3002 D D d α → ArtinGaloisNs3002 D D d β → C.SchemesCurvesNs244 σ x x' u → CoreArithmeticNs2200 u₀ u α β → ∀ i l, Ψ (W.ζ α l / W.ζ 1 i) = W.ζ β l / W.ζ 1 i
variable {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (N : ℕ)
structure SchemesCurvesNs726 : Prop where
  fin : FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K ∧ 0 < N ∧ ∀ (a : 𝓞 K) (c : AlgebraicNumbers), c.1 = (a : K) → W.κ a = algebraMap _ _ c
  loc : ∀ y ∈ D.X, (∀ c : AlgebraicNumbers, W.PolynomialRingsNs1928 y (algebraMap _ _ c) c) ∧ ∀ a : W.L y, W.ev y a ≠ 0 → a.1⁻¹ ∈ W.L y
  den : ∀ A : Finset W.F, ∃ y ∈ D.X, ∀ a ∈ A, ∃ z, W.PolynomialRingsNs1928 y a z ∧ (z = 0 → a = 0)
  pull : ∀ d α, ArtinGaloisNs3002 D D d α → ∀ y ∈ D.X, ∀ a z, W.PolynomialRingsNs1928 y (W.π α a) z ↔ W.PolynomialRingsNs1928 (mvpoly_poly_eq_lem_4 α y) a z
  val : ∀ d α, ArtinGaloisNs3002 D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.artinGaloisDef_822 (W.Z ⊤ i) ∧ ∀ y ∈ D.X, D.detDef_26 (coeff_deg_sum_mem_lem α) y ≠ 0 ∧ (C.θ 3 y i ≠ 0 →
    W.PolynomialRingsNs1928 y (W.ζ α l / W.ζ 1 i) (C.θ 3 (mvpoly_poly_eq_lem_4 α y) l / (D.detDef_26 (coeff_deg_sum_mem_lem α) y ^ W.k * C.θ 3 y i)) ∧ W.PolynomialRingsNs1928 y (W.f i l) (C.θ 3 y l / C.θ 3 y i))
  IsAbsPropPred42 : ∀ d α d' β, ArtinGaloisNs3002 D D d α → ArtinGaloisNs3002 D D d' β → (∀ i l, W.π α (W.ζ β l / W.ζ 1 i) = W.ζ (β * α) l / W.ζ α i) ∧
    ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, W.ζ (matrixMatrixDef_106 γ.1 * α) = W.ζ α
  polynomial_rings_prop_lem_952 : ∀ a, ∃ M, ConvexMeasureNs412 M ∧ a ∈ W.ConvexMeasureSitesNs M
  reg : ∀ y ∈ D.X, ∀ i, C.θ 3 y i ≠ 0 ↔ W.ζ 1 i ≠ 0 ∧ W.artinGaloisDef_822 (W.Z ⊤ i) ≤ W.L y
  matrix_linear_nonempty_lem_12 : ∀ M i (ε : W.B ⊤ M i →+* ℂ), ConvexMeasureNs412 M → (∀ a (c : AlgebraicNumbers), a.1 = algebraMap _ _ c → ε a = c) → W.ζ 1 i ≠ 0 →
    (∃ T ∈ C.𝒯 3, ∀ l ∈ T, ∀ a, a.1 = W.f i l → ε a ≠ 0) → ∃ y, W.ArtinGaloisNs1088 y ε
  sep : ∀ M i (ε : W.B ⊤ M i →+* ℂ) y y', ConvexMeasureNs412 M → W.ζ 1 i ≠ 0 → W.ArtinGaloisNs1088 y ε → W.ArtinGaloisNs1088 y' ε → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y
  free : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
  norm_integral_eq_of_measurable_lem : ∀ i, W.B ⊤ 3 i ≤ W.Z ⊤ i
  act : ∀ σ y y' u, ConvexMeasureConeNs2 K σ → C.SchemesCurvesNs244 σ y y' u → ∃ Ψ, W.ConvexMeasureNs1594 σ u Ψ
  mvpoly_poly_tot_deg_exists_lem_44 : ∀ M, ConvexMeasureNs412 M → W.SchemesCurvesNs856 ⊤ M
  gen : ∀ j, W.S j = closure (Set.range W.κ ∪ Set.range (W.f (W.i j)) ∪ {(N : W.F)⁻¹, (W.h (W.i j) j 1)⁻¹}) ∧ W.h (W.i j) j 1 ≠ 0 ∧
    (∃ e, (W.U j).IsHomogeneous e) ∧ ∃ T ∈ C.𝒯 3, X (W.i j) * ∏ l ∈ T, X l ∣ W.U j
  polynomial_rings_iff_lem_290 : ∀ T ∈ C.𝒯 3, ∀ i, W.ζ 1 i ≠ 0 → ∃ (a n : ℕ) (b : Fin W.n → _),
    (N : W.F) ^ a * (∏ l ∈ T, W.f i l) ^ n = ∑ j, eval₂ W.κ (W.f i) (b j * W.U j)
  val_lt_lem_294 : ∀ M, ConvexMeasureNs412 M → ∀ a ∈ W.ConvexMeasureSitesNs M, ∃ A : Finset AlgebraicNumbers, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → MatrixLinearNs2044 C σ M ∧ W.CoreArithmeticNs3204 σ M 1 a a
  measurableDef_2 : ∀ j, MatrixLinearNs2828 (W.P j).t ∧ (W.P j).ConvexMeasureSitesNs2 ∧ MatrixLinearNs2048.CoreArithmeticNs1252 s (W.S j) ∧ (∀ b a, ((W.P j).d b a).1 = W.d j b a) ∧
    ∀ κ' : 𝓞 K →+* W.S j, (∀ a, (κ' a).1 = W.κ a) → (eval₂Hom κ' (W.P j).t).Etale
  mvpoly_poly_iff_of_prime_lem : ∀ j (p e : ℕ), p.Prime → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : W.S j →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (R : Type) (_ : CommRing R) (ι : W.S j →+* R) (g : CoreArithmeticNs1920 s.N R) (y : R →+* k),
      ι.Etale ∧ MatrixLinearNs62 (W.P j) W.𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
  fr : ∀ j y (ε : W.S j →+* ℂ), W.ArtinGaloisNs1088 y ε → (∃ g, MatrixLinearNs62 (W.P j) W.𝒬 ε g) ∧ (∀ g, MatrixLinearNs62 (W.P j) W.𝒬 ε g → Frame s y (g * W.E j y) ∧
    ∃ k ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), g * W.E j y = k * W.E₀) ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, W.E j (PureShimura.arithmeticAction γ y) * γ.1.map (Int.cast : ℤ → ℂ) = W.E j y
  abs_ne_zero_of_mvpoly_poly_lem_22 : ∀ j y (ε₀ : W.S j →+* ℂ) w, W.ArtinGaloisNs1088 y ε₀ → D.ArtinGaloisNs2220 w → w 0 = y → ∃ ε : ℂ → W.S j →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), W.ArtinGaloisNs1088 (w z) (ε z) ∧
    (∀ a, DifferentiableAt ℂ (ε · a) z) ∧ ∀ i k, HasDerivAt (fun z => W.E j (w z) i k)
      (((∑ b, deriv (ε · ((W.P j).t b)) z • ((W.P j).Γ b).map (ε z)) * W.E j (w z)) i k) z
  hk : ∀ j j' d α, ArtinGaloisNs3002 D D d α → (W.P j).ArtinGaloisNs82 (W.S j).subtype (W.P j') ((W.π α : W.F →+* W.F).comp (W.S j').subtype) (W.d j) (W.c j j' α) ∧
    ∀ y ∈ D.X, W.S j ≤ W.L y → W.S j' ≤ W.L (mvpoly_poly_eq_lem_4 α y) → ∃ c₀ : CoreArithmeticNs1920 s.N ℂ, (∀ a b, W.PolynomialRingsNs1928 y (W.c j j' α a b) (c₀ a b)) ∧
      W.E j' (mvpoly_poly_eq_lem_4 α y) * coeff_deg_sum_mem_lem α = c₀ * W.E j y
def AbsStruct68 (O : Subring ℂ) (d : ℕ) : Prop := W.SchemesCurvesNs856 O (3 * d ^ 2) ∧ ∀ α, ArtinGaloisNs3002 D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.artinGaloisDef_822 (W.Z O i)
def IsPrimeMemPred8 : Prop := ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ v : CoreArithmeticNs226 p, ∀ d ∈ IsSumEqZeroPred4 D.n p, W.AbsStruct68 v.V.toSubring d
variable {p : ℕ} (v : CoreArithmeticNs226 p)
structure PolynomialRingsNs172 : Prop where
  pr : p.Prime ∧ ¬ p ∣ 3 * N ∧ CoreArithmeticNs782 p v.V ∧ ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V
  measurableDef_2 : ∀ M, ConvexMeasureNs412 M → M.Coprime p → W.SchemesCurvesNs856 v.V.toSubring M
  iso : ∀ d : ℕ, d.Coprime p → W.AbsStruct68 v.V.toSubring d
  norm_integral_eq_of_measurable_lem : ∀ i, W.B v.V.toSubring 3 i ≤ W.Z v.V.toSubring i
  IsMvpolyPolyCardExistsPred10 : ∀ d α y, ArtinGaloisNs3002 D D d α → IsArtinGaloisExistsPred334 v C y → IsArtinGaloisExistsPred334 v C (mvpoly_poly_eq_lem_4 α y)
  norm_le_of_abs_lem_10 : ∀ M i, ConvexMeasureNs412 M → ∀ b ∈ W.B v.V.toSubring M i, ∃ g, AbelianHeightsNs314 v C M i g ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → W.PolynomialRingsNs1928 y b (g y)
  norm_le_of_abs_lem_20 : ∀ M j g, ConvexMeasureNs412 M → M.Coprime p → AbelianHeightsNs314 v C M (W.i j) g → ∃ (n : ℕ) (a : Fin n → v.V) (b : Fin n → ↥(W.S j ⊔ W.B v.V.toSubring M (W.i j))),
    ∀ y ε, W.ArtinGaloisNs1088 y ε → g y = ∑ l, a l * ε (b l)
  polynomial_rings_eq_lem_5384 : ∀ σ M, ArtinGaloisNs846 v.V σ → ConvexMeasureNs412 M → M.Coprime p → ∃ y y' u, C.SchemesCurvesNs244 σ y y' u ∧ MatrixLinearNs774 M (u M) 1 ∧ ∀ Ψ, W.ConvexMeasureNs1594 σ u Ψ → ∀ i,
    ∀ b ∈ W.B v.V.toSubring M i, ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B v.V.toSubring M i
  off : ∀ [Fact p.Prime] σ d α β y y' u u', ConvexMeasureConeNs2 K σ → ArtinGaloisNs3002 D D d α → C.SchemesCurvesNs244 σ y y' u → C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 β y') u' → CoreArithmeticNs2200 u u' α β →
    IsDisjointExistsPred12 v D α → IsDisjointExistsPred12 v D β
  res : ∀ b ∈ v.V, ∃ c : AlgebraicNumbers, v.V.valuation (b - c) < 1
def mvpolyPolyDef_48 (S : Subring W.F) (σ : ℂ ≃+* ℂ) : Prop := ∀ c : AlgebraicNumbers, algebraMap _ _ c ∈ S → σ c = c
def CoreArithmeticNs112 (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) (S : Subring W.F) : Prop := ConvexMeasureNs412 M ∧ S ≤ W.ConvexMeasureSitesNs M ∧ ∃ h ∈ W.ConvexMeasureSitesNs M, h ≠ 0 ∧
  h⁻¹ ∈ W.artinGaloisDef_822 (S ⊔ IsAbelianHeightsLePred24 W.F O) ∧ ∀ a ∈ S, ∃ n, h ^ (n + 1) * a ∈ W.artinGaloisDef_822 (W.Z O i)
structure IsSumExistsPred (V : ValuationSubring ℂ) (M : ℕ) (j : Fin W.n) (S : Subring W.F) : Prop where
  le : W.S j ≤ S
  measurableDef_2 : (inclusion le).Etale
  full : W.B V.toSubring M (W.i j) ≤ S ⊔ IsAbelianHeightsLePred24 W.F V.toSubring
  val_lt_lem_294 : W.CoreArithmeticNs112 V.toSubring M (W.i j) S
  convex_measure_eq_lem_4656 : ∀ σ, (W.mvpolyPolyDef_48 S σ → MatrixLinearNs2044 C σ M) ∧ (W.mvpolyPolyDef_48 S σ ∨ ArtinGaloisNs78 V σ → ∀ a ∈ S, W.CoreArithmeticNs3204 σ M 1 a a)
abbrev polynomialRingsDef_562 {R : Type} [CommRing R] (x : R →+* v.V) : R →+* ℂ := v.V.subtype.comp x
structure ArtinGaloisNs2300 (M : ℕ) (R : Type) [CommRing R] where
  j : Fin W.n
  S : Subring W.F
  primeDef_224 : W.IsSumExistsPred v.V M j S
  core_arithmetic_eq_of_prime_lem_4 : M.Coprime p
  lam : S →+* R
  g : CoreArithmeticNs1920 s.N R
  matrixLinearDef_1292 : PolynomialRingsNs712 p (lam.comp (inclusion primeDef_224.le) ∘ (W.P j).t)
  iso : MatrixLinearNs62 (W.P j) W.𝒬 (lam.comp (inclusion primeDef_224.le)) g
  pt : ∃ (x : R →+* v.V) (y : _), W.ArtinGaloisNs1088 y ((polynomialRingsDef_562 v x).comp lam)
variable {W v} {M M' : ℕ} {R R' : Type} [CommRing R] [CommRing R']
abbrev ArtinGaloisNs2300.φ (δ : W.ArtinGaloisNs2300 v M R) : W.S δ.j →+* R := δ.lam.comp (inclusion δ.primeDef_224.le)
abbrev ArtinGaloisNs2300.ArtinGaloisNs1958 (δ : W.ArtinGaloisNs2300 v M R) (x : R →+* v.V) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := W.ArtinGaloisNs1088 y ((polynomialRingsDef_562 v x).comp δ.lam)
def ArtinGaloisNs2300.ArtinGaloisNs82 (δ : W.ArtinGaloisNs2300 v M R) (δ' : W.ArtinGaloisNs2300 v M' R') (α : CoreArithmeticNs1920 D.n ℚ) (η : R' →+* R) : Prop := (∃ d, ArtinGaloisNs3002 D D d α) ∧
  (∀ a : δ'.S, ∃ h : W.π α a ∈ δ.S, η (δ'.lam a) = δ.lam ⟨_, h⟩) ∧ ∀ a b, (W.c δ.j δ'.j α)⁻¹ a b ∈ δ.S ∧ W.c δ.j δ'.j α a b ∈ δ.S
def ArtinGaloisNs2300.CoreArithmeticNs3798 (δ : W.ArtinGaloisNs2300 v M R) (δ' : W.ArtinGaloisNs2300 v M' R') (η : R' →+* R) : Prop := ∃ e : δ'.j = δ.j, δ'.g.map η = δ.g ∧
  ∀ a : W.S δ'.j, η (δ'.φ a) = δ.φ ⟨a.1, e ▸ a.2⟩
variable [Fact p.Prime]
structure ConvexMeasureNs74 (a : ComplexAnalyticNs64 v C s M) (δ : W.ArtinGaloisNs2300 v M R) (ι : R →+* a.R) : Prop where
  cp : LinearRecurrenceNatNs8 p ι
  t : ∀ b, a.t b = ι (δ.φ ((W.P δ.j).t b)) ∧ ArtinGaloisNs2926 (W.P δ.j) (ι.comp δ.φ) (δ.g.map ι) (a.d b) (a.A b)
  on : ∀ x y E, a.ArtinGaloisNs2186 x y E ↔ δ.ArtinGaloisNs1958 (x.comp ι) y ∧ E = δ.g.map (polynomialRingsDef_562 v (x.comp ι)) * W.E δ.j y
variable (W v)
def IsAbsExistsPred2 (M : ℕ) : Set (ComplexAnalyticNs64 v C s M) := {a | ∃ (R : Type) (_ : CommRing R) (δ : W.ArtinGaloisNs2300 v M R), ∃ ι, ConvexMeasureNs74 a δ ι}
structure ArtinGaloisStruct394 {N : ℕ} (a : MatrixDetStruct4 C s K N) (j : Fin W.n) (φ : W.S j →+* a.R) (g : CoreArithmeticNs1920 s.N a.R) : Prop where
  measurableDef_2 : φ.Etale ∧ MatrixLinearNs62 (W.P j) W.𝒬 φ g
  t : ∀ b, a.t b = φ ((W.P j).t b) ∧ ArtinGaloisNs2926 (W.P j) φ g (a.d b) (a.A b)
  on : ∀ x y E, a.ArtinGaloisNs2186 x y E ↔ W.ArtinGaloisNs1088 y (RingHom.comp x φ) ∧ E = g.map x * W.E j y
def IsArtinGaloisExistsPred202 (𝒢 : Set (MatrixDetStruct4 C s K N)) : Prop := 𝒢.Finite ∧ (∀ a ∈ 𝒢, ∃ j φ g, W.ArtinGaloisStruct394 a j φ g) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k]
  (x : W.S j →+* k), ∃ a ∈ 𝒢, ∃ φ g, ∃ y : a.R →+* k, W.ArtinGaloisStruct394 a j φ g ∧ y.comp φ = x
def artinGaloisDef_584 : Subring ℂ := ⨅ σ, ⨅ _ : ArtinGaloisNs78 v.V σ, RingHom.eqLocus (σ : ℂ →+* ℂ) (.id _)
def MatrixLinearSizeNs2 (j : Fin W.n) (𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)) (q : 𝓗 → W.F) : Prop := ∀ β, q β ∈ W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤) ∧ ∀ σ y y' u u' β' z, ArtinGaloisNs78 v.V σ →
  C.SchemesCurvesNs244 σ y y' u → C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 β.1 y) (mvpoly_poly_eq_lem_4 β'.1 y') u' → CoreArithmeticNs2200 u u' β.1 β'.1 → W.PolynomialRingsNs1928 y (q β) z → W.PolynomialRingsNs1928 y' (q β') (σ z)
def PolynomialRingsNs1332 {T : ArtinGaloisNs1350.CombinatoricsGraphNs618} (o : ArtinGaloisNs1350.ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (e : Fin (C.r 3) → m.κ) : Prop := ∀ y (τ : T.R →ₐ[ArtinGaloisNs1350.AlgebraicNumbers] SchemesCurvesNs.PolynomialRingsNs8 T ℂ),
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev y f) → ∃ τ' : W.L (o.pr y) →+* SchemesCurvesNs.PolynomialRingsNs8 T ℂ, (∀ a, MvPowerSeries.constantCoeff (τ' a) =
    W.ev _ a) ∧ ∀ i, C.θ 3 (o.pr y) i ≠ 0 → T.ev y (m.z (e i)) ≠ 0 ∧ ∀ β l a, a.1 = W.ζ (o.mat β) l / W.ζ 1 i →
      τ' a * τ (m.z (e i)) = τ (T.ρ β⁻¹ (m.z (e l)))
end ArtinGaloisNs530

end PureShimura.PolynomialRingsNs526
