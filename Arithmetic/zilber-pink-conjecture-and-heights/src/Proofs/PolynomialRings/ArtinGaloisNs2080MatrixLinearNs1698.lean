import Proofs.ArtinGalois.HMatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 PureShimura.H
open MatrixLinearNs2372.CurveReduction (IsCoeffNatDegMvpolyLePred mvpolyPolyDef_146)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
open PureShimura.N (MatrixLinearNs466)
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem CoreArithmeticNs3214)

structure MatrixLinearNs1698 (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) where
  d : Fin N → Derivation ℂ A A
  ev : A →ₐ[ℂ] ℂ
namespace MatrixLinearNs1698
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : MatrixLinearNs1698 A N)
def mvpoly_poly_ideal_eq_zero_lem_10 : List (Fin N) → A → ℂ
  | [], f => R.ev f
  | a :: w, f => mvpoly_poly_ideal_eq_zero_lem_10 w (R.d a f)
def IsAbsExistsPred204 {ι : Type} (G : ι → A) (M : ℕ) : Set ℂ := {z | ∃ t w, w.length ≤ M ∧ z = R.mvpoly_poly_ideal_eq_zero_lem_10 w (G t)}
def Flat (M : ℕ) (f : A) : Prop := ∀ w, w.length ≤ M → R.mvpoly_poly_ideal_eq_zero_lem_10 w f = 0
def matrix_linear_ne_zero_lem_760 (f : Fin (N + 1) → A) : Matrix (Fin (N + 1)) (Fin (N + 1)) A := of fun i => Fin.cons (f i) fun p => R.d p (f i)
def Loc : Prop := ∀ a, R.ev a ≠ 0 → IsUnit a
def Sub (ψ : A →ₐ[ℂ] A) (T : CoreArithmeticNs1920 N ℂ) : Prop := ∀ x, R.ev (ψ x) = R.ev x ∧ ∀ a, R.d a (ψ x) = ∑ b, T b a • ψ (R.d b x)
end MatrixLinearNs1698
def IsMatrixPrimePropPred2 (P : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ), MatrixLinearNs1698 A N → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) (R : MatrixLinearNs1698 A N), P A N R
abbrev PolynomialRingsNs410 (z : ℂ) : Prop := IsAlgebraic ℚ z
def IsMvpolyPolyExistsPred160 {σ S : Type} [CommRing S] (j : ℕ) (p : Polynomial (MvPolynomial σ S)) : Prop :=
  ∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e))

def IsMvpolyPolyCoeffEqPred2 : Prop := IsMatrixPrimePropPred2 fun A _ _ N R => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → A) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ), (∀ ν, PolynomialRingsNs410 (P.coeff ν) ∧ ∀ t r, PolynomialRingsNs410 ((Q t r).coeff ν)) → PolynomialRingsNs410 l →
  (∀ a, PolynomialRingsNs410 (Λ a) ∧ ∀ r, PolynomialRingsNs410 (R.mvpoly_poly_ideal_eq_zero_lem_10 [a] (G (b r)))) → (∀ t, PolynomialRingsNs410 (R.ev (G t))) → R.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * R.d a (G t) = ∑ r, aeval G (Q t r) * R.d a (G (b r))) →
  (∀ w r, R.mvpoly_poly_ideal_eq_zero_lem_10 w (G (b' r)) = l * (w.map Λ).prod * R.mvpoly_poly_ideal_eq_zero_lem_10 w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : CoreArithmeticNs1920 n ℂ) - of fun r s => R.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  ∃ (K : AlgClosureLoc10) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, MatrixLinearNs466 K (R.IsAbsExistsPred204 G M) (2 ^ (M + 2) ^ c)
def IsMvpolyPolyDetExistsPred8 : Prop := IsMatrixPrimePropPred2 fun A _ _ N R => IsDomain A → R.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → A) (I : Fin (N + 1) → κ),
  R.ev (R.matrix_linear_ne_zero_lem_760 (φ ∘ I)).det ≠ 0 → (∀ a, ∃ (e : ℕ) (P : MvPolynomial (Option (Fin (N + 1))) ℂ), P ≠ 0 ∧ P.IsHomogeneous e ∧
    aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  ∃ c : ℕ, ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → R.Flat (c * e) (aeval φ P) → aeval φ P = 0
def MatrixLinearNs1450 : Prop := ∀ (K : AlgClosureLoc10) (r : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ, IsMatrixPrimePropPred2 fun A _ _ _ R => ∀ (ι : Type) (t : Fin r → A) (f : ι → A)
  (j d M H : ℕ) (p : Polynomial (MvPolynomial (Fin r) ℂ)), MatrixLinearNs466 K (R.IsAbsExistsPred204 t M ∪ R.IsAbsExistsPred204 f M) (2 ^ H) → p.Monic → p.natDegree ≤ d →
  IsMvpolyPolyExistsPred160 j p → (∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) → ∃ (n : ℕ) (p' : Polynomial (MvPolynomial (Fin r) ℤ)), 0 < n ∧
    IsCoeffNatDegMvpolyLePred p' ((M + H + j + d + 2) ^ c) ∧ p'.natDegree ≤ c * d ∧ IsMvpolyPolyExistsPred160 j p' ∧
    ∀ a, R.Flat M (p'.eval₂ (eval₂Hom (Int.castRingHom A) t) (n * f a))
def IsDetAbsExistsPred : Prop := ∀ (K : AlgClosureLoc10) (N k : ℕ), ∃ c : ℕ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (R : MatrixLinearNs1698 A N) (κ ι : Type) (φ : κ → A)
  (ψ : ι → A →ₐ[ℂ] A) (T : ι → CoreArithmeticNs1920 N ℂ) (z : ℂ) (M H : ℕ), (∀ g, R.Sub (ψ g) (T g)) →
  MatrixLinearNs466 K (R.IsAbsExistsPred204 φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}) (2 ^ H) →
  MatrixLinearNs466 K (R.IsAbsExistsPred204 φ M ∪ R.IsAbsExistsPred204 (fun p : ι × (Fin (N + 1) → κ) × Fin (N + 1) × κ => z •
    ((R.matrix_linear_ne_zero_lem_760 (Function.update (φ ∘ p.2.1) p.2.2.1 ((T p.1).det ^ k • ψ p.1 (φ p.2.2.2)))).det * (R.matrix_linear_ne_zero_lem_760 (φ ∘ p.2.1)).det ^ (k - 1))) M)
      (2 ^ (M + H + 2) ^ c)
def IsSumExistsPred130 : Prop := ∀ (N : ℕ) (J W : CoreArithmeticNs1920 (N + 1) ℂ) (T : CoreArithmeticNs1920 N ℂ), (∀ i j, PolynomialRingsNs410 (J i j)) → (∀ i, PolynomialRingsNs410 (W i 0)) → W.det ≠ 0 →
  J * W = W * core_arithmetic_eq_lem_17920 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : CoreArithmeticNs1920 N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, PolynomialRingsNs410 (Λ a)) ∧ ∀ i j, PolynomialRingsNs410 ((W * core_arithmetic_eq_lem_17920 1 0 P) i j)

abbrev coeff_deg_sum_mem_lem {n : ℕ} (α : CoreArithmeticNs1920 n ℚ) : CoreArithmeticNs1920 n ℂ := α.map Rat.cast
def complexAnalyticDef_62 (D : PolynomialRingsNs280) (q : ℕ) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := MatrixLinearNs2350 D q α ∧ MatrixLinearNs2350 D q α⁻¹ ∧ ∀ a, (∀ x ∈ D.X, CoreArithmeticNs3214 D x a) → α *ᵥ a = a
def IsSumLtPred2 : Prop := ∀ (D : PolynomialRingsNs280) y, D.CombinatoricsGraphNs366 y → (∀ i j, PolynomialRingsNs410 (D.mvpoly_poly_coeff_ne_zero_lem y i j)) ∧ ∀ N₀ : ℕ, 0 < N₀ → ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, complexAnalyticDef_62 D q g ∧ matrix_linear_eq_lem_120 D g y = y ∧ ∀ i j,
      O.valuation ((coeff_deg_sum_mem_lem g * (D.mvpoly_poly_coeff_ne_zero_lem y).map σ : CoreArithmeticNs1920 D.n ℂ) i j) < 1 ∧ ((1 - (D.mvpoly_poly_coeff_ne_zero_lem y).map σ) * coeff_deg_sum_mem_lem g⁻¹ : CoreArithmeticNs1920 D.n ℂ) i j ∈ O
def IsValExistsPred24 : Prop := ∀ (D : PolynomialRingsNs280) y, D.CombinatoricsGraphNs366 y → ∃ g, D.MatrixLinearNs62 D g ∧ matrix_linear_eq_lem_120 D g y = y ∧ ⨆ μ, Module.End.eigenspace (coeff_deg_sum_mem_lem g).mulVecLin μ = ⊤ ∧
  ∃ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 < γ ∧ ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → coeff_deg_sum_mem_lem g *ᵥ v = μ • v → O.valuation μ = γ

def MeasurableSubmoduleStruct4 : Prop := ∀ (D : PolynomialRingsNs280) (q : ℕ), 0 < q → ∃ T : Finset (CoreArithmeticNs1920 D.n ℚ), T.card ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧ (∀ t ∈ T, complexAnalyticDef_62 D q t) ∧
  ∀ α, complexAnalyticDef_62 D q α → (∃ t ∈ T, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 δ * t) ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, complexAnalyticDef_62 D q (α * submoduleDef_162 γ)
def IsPolynomialRingsEqPred850 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ x x' u y y' v α β q, C.SchemesCurvesNs244 σ x x' u → C.SchemesCurvesNs244 σ y y' v → CoreArithmeticNs2200 u v α β → D.MatrixLinearNs62 D β →
  complexAnalyticDef_62 D q α → complexAnalyticDef_62 D q β
variable {D : PolynomialRingsNs280}
structure MatrixLinearNs1324 (C : D.LinearRecurrenceNs6) (ζ : ℂ) (l q j Y : ℕ) (𝒜 : Set (CoreArithmeticNs1920 D.n ℚ)) {m : ℕ} (b : CoreArithmeticNs1920 D.n ℚ → Fin m → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop where
  val_iff_lem_160 : 0 < q ∧ l ∣ q ∧ (3 * q ^ 3) ^ D.n ^ 2 ≤ Y
  den : ∀ α ∈ 𝒜, complexAnalyticDef_62 D q α ∧ ∀ a, b α a ∈ D.IsNormAbsExistsPred8
  polynomial_rings_eq_lem_5700 : ∀ α ∈ 𝒜, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α * submoduleDef_162 γ ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b (submoduleDef_162 γ * α) a x = b α a x ∧
    ∀ i, b α a (arithmeticAction γ x) * C.θ 3 x i ^ j = b (α * submoduleDef_162 γ) a x * C.θ 3 (arithmeticAction γ x) i ^ j
  galois_mem_lem_4 : ∀ σ x x' u, σ ζ = ζ → C.SchemesCurvesNs244 σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ y y' v, C.SchemesCurvesNs244 σ y y' v ∧ CoreArithmeticNs2200 u v α β) ∧
    ∀ i a, σ (b α a x / C.θ 3 x i ^ j) = b β a x' / C.θ 3 x' i ^ j
  small : ∃ p, IsCoeffNatDegMvpolyLePred p Y ∧ ∀ α ∈ 𝒜, ∀ i, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (mvpolyPolyDef_146 (MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i x)) (b α a x / C.θ 3 x i ^ j) = 0
  sep : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b α a x = b β a x) → ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β = submoduleDef_162 δ * α
  core : ∀ w : CoreArithmeticNs1920 D.n ℤ, IsCoprime w.det q → (∀ a, MatrixLinearNs774 q (w * ad D.L ℤ a) (ad D.L ℤ (w *ᵥ a) * w)) →
    (∀ a, (∀ x ∈ D.X, CoreArithmeticNs3214 D x (submoduleDef_248 a)) → ∀ i, (q : ℤ) ∣ (w *ᵥ a - a) i) → (∀ α ∈ 𝒜, ∃ s, α * IsZmodLePred10 w = IsZmodLePred10 s * α) → MatrixLinearNs774 l w 1
def IsPolynomialRingsEqPred1560 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) ζ l q j Y 𝒜 m (b : _ → Fin m → _), MatrixLinearNs1324 C ζ l q j Y 𝒜 b → Nonempty (CoreArithmeticNs428 C ζ m l Y)

def cont_measurable_norm_eq_lem (α : CoreArithmeticNs1920 D.n ℚ) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := f (matrix_linear_eq_lem_120 D α x) / D.detDef_26 (coeff_deg_sum_mem_lem α) x ^ k
def IsMatrixDetIffPred : Prop := ∀ (D : PolynomialRingsNs280) (c : ComplexAnalyticNs30 D), ∀ y ∈ D.X, ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : MatrixLinearNs1698 A c.N) (τ : CoreArithmeticNs3660 D →ₐ[ℂ] A)
  (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ) (G : Matrix (Fin c.N) (Fin D.n) ℂ), IsDomain A ∧ R.Loc ∧ G * B = 1 ∧ B * G = D.pm y ∧
  R.ev e ≠ 0 ∧ (∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)) ∧
  (∀ k (f : Fin (c.N + 1) → CoreArithmeticNs3660 D) (w : CoreArithmeticNs3660 D), w.1 = deriv_dvd_lem c (fun i => (f i).1) →
    e ^ ((c.N + 1) * k + 1) * τ w = (R.matrix_linear_ne_zero_lem_760 fun i => e ^ k * τ (f i)).det) ∧
  ∀ g, D.MatrixLinearNs62 D g → matrix_linear_eq_lem_120 D g y = y → ∃ ψ, R.Sub ψ (G * coeff_deg_sum_mem_lem g * B) ∧
    ∀ k (f f' : CoreArithmeticNs3660 D), f'.1 = cont_measurable_norm_eq_lem g k f.1 → e ^ k * τ f' = (G * coeff_deg_sum_mem_lem g * B).det ^ k • ψ (e ^ k * τ f)
def IsMvpolyPolyAbsExistsPred12 : Prop := ∀ (D : PolynomialRingsNs280) (M k j : ℕ) (κ : Type) (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (S : Finset (D.X → ℂ)), AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k →
  (∀ f ∈ S, ∃ F ∈ D.IsNormAbsExistsPred8, f = D.X.restrict F ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, D.X.restrict (CombinatoricsGraphNs1064.idealIdealDef D γ (k * j) F) ∈ S) →
  ∃ p : Polynomial (MvPolynomial κ ℂ), p.Monic ∧ p.natDegree = S.card ∧ IsMvpolyPolyExistsPred160 j p ∧
    ∀ (x : D.X) (Y : ℂ), p.eval₂ (eval (θ x)) Y = ∏ f ∈ S, (Y - f x)
section
variable (C : D.LinearRecurrenceNs6) (c : ComplexAnalyticNs30 D) (k : ℕ)
abbrev MatrixLinearNs1568 := (Fin (c.N + 1) → Fin (C.r 3)) × Fin (c.N + 1) × Fin (C.r 3)
def mvpolyPolyDef_720 (i : Fin (C.r 3)) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := C.θ 3 x i
def matrix_det_ne_zero_of_lin_indep_lem_4 (α : CoreArithmeticNs1920 D.n ℚ) (a : MatrixLinearNs1568 C c) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ :=
  deriv_dvd_lem c (Function.update (mvpolyPolyDef_720 C ∘ a.1) a.2.1 (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C a.2.2))) x * deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ a.1) x ^ (k - 1)
def IsNormExistsPred56 (ζ z : ℂ) : Prop := IsArtinGaloisMemPred14 C ζ ∧ z ≠ 0 ∧ ∀ σ u α β M, σ ζ = ζ → D.MatrixLinearNs62 D α → D.MatrixLinearNs62 D β → 0 < M →
  (∀ x x', C.IsMatrixLinearExistsPred124 σ u M x x' → ∃ v, C.SchemesCurvesNs244 σ (matrix_linear_eq_lem_120 D α x) (matrix_linear_eq_lem_120 D β x') v) → ∀ x x', C.IsMatrixLinearExistsPred124 σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧
    (∀ i, mvpolyPolyDef_720 C i x' = s * σ (mvpolyPolyDef_720 C i x) ∧ cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i) x' = s * σ (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) x)) ∧
    ∀ a, z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k β a x' = s ^ ((c.N + 1) * k + 1) * σ (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a x)
end
def IsPolynomialRingsEqPred1004 (P : ∀ (D : PolynomialRingsNs280) (_ : D.LinearRecurrenceNs6) (_ : ComplexAnalyticNs30 D), ℕ → Prop) : Prop := ∀ D C c k, AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k → P D C c k
def IsPolynomialRingsExistsPred296 : Prop := IsPolynomialRingsEqPred1004 fun _ C c k => ∃ ζ z, IsNormExistsPred56 C c k ζ z
def ConvexMeasureNs2218 : Prop := IsPolynomialRingsEqPred1004 fun D C c k => ∀ α, D.MatrixLinearNs62 D α → ∀ a, matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a ∈ D.IsNormAbsExistsPred8 ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ D.X,
  matrix_det_ne_zero_of_lin_indep_lem_4 C c k (submoduleDef_162 γ * α) a x = matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a x ∧ matrix_det_ne_zero_of_lin_indep_lem_4 C c k (α * submoduleDef_162 γ) a x = CombinatoricsGraphNs1064.idealIdealDef D γ (k * ((c.N + 1) * k + 1)) (matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a) x
def IsPolyCoeffNatDegNeZeroPred8 : Prop := IsPolynomialRingsEqPred1004 fun D C c k => ∀ q α β, complexAnalyticDef_62 D q α → complexAnalyticDef_62 D q β → ∀ x ∈ D.X, (∀ a, matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a x = matrix_det_ne_zero_of_lin_indep_lem_4 C c k β a x) →
  ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β = submoduleDef_162 δ * α
def IsDetIffPred4 : Prop := IsPolynomialRingsEqPred1004 fun D C c k => ∀ ζ z y, IsNormExistsPred56 C c k ζ z → D.CombinatoricsGraphNs366 y → ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : MatrixLinearNs1698 A c.N)
  (τ : CoreArithmeticNs3660 D →ₐ[ℂ] A) (e : A) (K : AlgClosureLoc10) (c₀ : ℕ) (t : Fin (C.r 3) → CoreArithmeticNs3660 D), IsDomain A ∧ R.Loc ∧ e ≠ 0 ∧ FiniteDimensional ℚ K ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = mvpolyPolyDef_720 C i) ∧ (∃ I, R.ev (R.matrix_linear_ne_zero_lem_760 ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → MatrixLinearNs466 K (R.IsAbsExistsPred204 (fun i => e * τ (t i)) M ∪ R.IsAbsExistsPred204 (fun f : {f : CoreArithmeticNs3660 D // ∃ g a, MatrixLinearNs2350 D q g ∧ matrix_linear_eq_lem_120 D g y = y ∧
    f.1 = z • matrix_det_ne_zero_of_lin_indep_lem_4 C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def IsCardExistsPred134 : Prop := IsPolynomialRingsEqPred1004 fun D C c k => ∀ ζ z y, IsNormExistsPred56 C c k ζ z → D.CombinatoricsGraphNs366 y → ∃ c₀ : ℕ, ∀ q, 0 < q → ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧
  IsCoeffNatDegMvpolyLePred p ((q + 2) ^ c₀) ∧ IsMvpolyPolyExistsPred160 ((c.N + 1) * k + 1) p ∧ ∀ g, complexAnalyticDef_62 D q g → matrix_linear_eq_lem_120 D g y = y → ∀ a, ∀ x ∈ D.X,
    p.eval₂ (mvpolyPolyDef_146 (C.θ 3 x)) (n * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k g a x)) = 0
def IsPolynomialRingsEqPred182 : Prop := N.PolynomialRingsMapsNs → F.CanonicalHeights → F.MatrixLinearNs992 → F.IsLinIndepCardExistsPred → CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8 → CombinatoricsGraphNs1064.IsDiffAbsExistsPred → IsMvpolyPolyDetExistsPred8 → MatrixLinearNs1450 → MeasurableSubmoduleStruct4 → IsMvpolyPolyAbsExistsPred12 → ConvexMeasureNs2218 → IsDetIffPred4 → IsCardExistsPred134
def IsPolynomialRingsEqPred986 : Prop := F.CanonicalHeights → F.IsAbsMemPred16 → ComplexAnalyticNs6.IsDiffExistsPred10 → CombinatoricsGraphNs1064.IsDiffAbsExistsPred → MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.TensorLiouvilleNs122 → MatrixLinearNs806.IsMatrixLinearExistsPred430 → IsPolynomialRingsLePred174 → IsSumLtPred2 → MeasurableSubmoduleStruct4 → IsPolynomialRingsEqPred850 → IsPolynomialRingsEqPred1560 → IsPolynomialRingsExistsPred296 → ConvexMeasureNs2218 → IsPolyCoeffNatDegNeZeroPred8 → IsCardExistsPred134 →
  ∀ S, IsFinrankSubmoduleAbsExistsPred S
end PureShimura.ArtinGaloisNs2080
