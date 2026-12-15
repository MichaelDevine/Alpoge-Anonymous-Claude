import Proofs.SchemesCurves.CoreArithmeticNs3762Exists

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1350
open Matrix MvPolynomial
open scoped Classical

abbrev AlgebraicNumbers := algebraicClosure ℚ ℂ
def MatrixLinearNs2814 {X : Type} [MulAction ℂˣ X] (j : ℕ) (f : X → ℂ) : Prop := ∀ (s : ℂˣ) x, f (s • x) = s.1 ^ j * f x
structure CombinatoricsGraphNs618 where
  X : Type
  [sc : MulAction ℂˣ X]
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [alg : Algebra AlgebraicNumbers R]
  [norm_integral_eq_of_measurable_lem : IsIntegrallyClosed R]
  ev : X → R →ₐ[AlgebraicNumbers] ℂ
  matrixLinearDef_1292 : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, MatrixLinearNs2814 j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  ind : ∀ s : Set R, LinearIndepOn AlgebraicNumbers id s → LinearIndepOn ℂ (fun f x => ev x f) s
  Ω : Type
  [polynomialRingsDef_528 : Field Ω]
  [val_fld_5146 : Algebra R Ω]
  [mvpoly_poly_exists_lem_126 : IsFractionRing R Ω]
  F : Type
  [IsArtinGaloisExistsPred252 : Field F]
  φ : F →+* Ω
  matrix_linear_iff_lem_150 : ∀ a, a ∈ φ.range ↔ ∃ (j : ℕ) (f g : R), MatrixLinearNs2814 j (ev · f) ∧ MatrixLinearNs2814 j (ev · g) ∧ a = algebraMap R Ω f / algebraMap R Ω g
  G : Type
  [grp : Group G]
  [act : MulAction G X]
  polynomialRingsDef_124 : ∀ (g : G) (s : ℂˣ) (x : X), g • s • x = s • g • x
  ρ : G →* (R ≃ₐ[AlgebraicNumbers] R)
  matrix_linear_eq_lem_3452 : ∀ g f x, ev (g • x) (ρ g f) = ev x f
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
  val_lt_lem_294 : ∀ f, ∃ A ∈ Op, ∀ g ∈ A, ρ g f = f
  n : ℕ
  k : ℕ
  kpos : 0 < k
  d : Module.Basis (Fin n) F (Derivation ℤ F F)
  ν : R
  val_fld_3136 : ν ≠ 0 ∧ MatrixLinearNs2814 1 (ev · ν)
  h : Fˣ
attribute [instance] CombinatoricsGraphNs618.sc CombinatoricsGraphNs618.ring CombinatoricsGraphNs618.dom CombinatoricsGraphNs618.alg CombinatoricsGraphNs618.norm_integral_eq_of_measurable_lem CombinatoricsGraphNs618.polynomialRingsDef_528 CombinatoricsGraphNs618.val_fld_5146 CombinatoricsGraphNs618.mvpoly_poly_exists_lem_126 CombinatoricsGraphNs618.IsArtinGaloisExistsPred252 CombinatoricsGraphNs618.grp CombinatoricsGraphNs618.act
namespace CombinatoricsGraphNs618
variable (T : CombinatoricsGraphNs618)
abbrev ι : T.R →+* T.Ω := algebraMap _ _
abbrev PolynomialRingsNs64 (j : ℕ) (f : T.R) : Prop := MatrixLinearNs2814 j (T.ev · f)
def convex_measure_eq_lem_7024 (t : Fin T.n → T.F) : T.Ω := T.ι T.ν * T.φ (T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k)
def ext (Φ : T.R ≃+* T.R) : T.Ω ≃+* T.Ω := IsFractionRing.ringEquivOfRingEquiv Φ
def CoreArithmeticNs3736 (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) : Prop := (∀ (a : AlgebraicNumbers) x, T.ev x (Φ (algebraMap AlgebraicNumbers _ a)) = σ a) ∧
  (∀ j f, T.PolynomialRingsNs64 j f → T.PolynomialRingsNs64 j (Φ f)) ∧ ∀ t t' : Fin T.n → T.F, (∀ b, T.φ (t' b) = T.ext Φ (T.φ (t b))) → T.convex_measure_eq_lem_7024 t' = T.ext Φ (T.convex_measure_eq_lem_7024 t)
def IsCompactAbsExistsPred2 : Prop := ∀ g, T.CoreArithmeticNs3736 (.refl ℂ) (T.ρ g).toRingEquiv
def polynomial_rings_exists_lem (A : Subgroup T.G) : Set T.R := {f | ∀ g ∈ A, T.ρ g f = f}
def CombinatoricsGraphNs820 (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) (A : Subgroup T.G) (x x' : T.X) : Prop := ∀ f ∈ T.polynomial_rings_exists_lem A, T.ev x' (Φ f) = σ (T.ev x f)
def CoeffStruct6 (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (τ : T.R →ₐ[AlgebraicNumbers] MvPowerSeries (Fin T.n) ℂ) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev x f) ∧ τ t₀ = .C (T.ev x t₀) ∧ ∀ b, τ (t b) = .C (T.ev x (t b)) + .X b
structure MatrixLinearNs1644 where
  κ : Type
  [fin : Fintype κ]
  z : κ → T.R
  matrix_linear_mem_lem_1776 : ∀ i, T.PolynomialRingsNs64 1 (z i)
  Γ : Subgroup T.G
  op : Γ ∈ T.Op ∧ ∀ A ∈ T.Op, A.relIndex Γ ≠ 0
  full : ∀ f, f ∈ T.polynomial_rings_exists_lem Γ ↔ f ∈ Algebra.adjoin AlgebraicNumbers (Set.range z)
  free : ∀ g ∈ Γ, ∀ (x : T.X) (s : ℂˣ), g • x = s • x → g = 1
  sep : ∀ A ∈ T.Op, A ≤ Γ → ∀ x x', T.CombinatoricsGraphNs820 (.refl ℂ) (.refl _) A x x' → ∃ g ∈ A, x' = g • x
  e : ℕ
  χ : Finset (κ →₀ ℕ)
  deg_lt_fld_2 : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  matrix_linear_nonempty_lem_12 : ∀ w : κ → ℂ, (∃ x, w = fun i => T.ev x (z i)) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ AlgebraicNumbers, aeval z P = 0 → aeval w P = 0
  J : (Fin (T.n + 1) → κ) → T.R
  jac : ∀ I (t : Fin T.n → T.F), (∀ b, T.φ (t b) = T.ι (z (I b.succ)) / T.ι (z (I 0))) →
    T.ι (J I) = T.ι (z (I 0)) ^ (T.k * (T.n + 1)) * T.convex_measure_eq_lem_7024 t
  matrixLinearDef_602 : ∀ I, J I ∈ T.polynomial_rings_exists_lem Γ
  core_arithmetic_eq_lem_19028 : ∀ x, ∃ I, T.ev x (z (I 0) * J I) ≠ 0 ∧ ∃! τ, T.CoeffStruct6 x (z (I 0)) (fun b => z (I b.succ)) τ
attribute [instance] MatrixLinearNs1644.fin
variable {T} (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ)
def MatrixLinearNs1644.prod_eq_lem_2 (c : m.κ →₀ ℕ) : T.R := c.prod fun i j => m.z i ^ j
def IsAbelianHeightsLePred24 (T : CombinatoricsGraphNs618) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring T.R :=
  ((V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap AlgebraicNumbers ℂ)).map (algebraMap AlgebraicNumbers T.R)
def MatrixLinearNs1644.A : Subring T.R := .closure ((T.IsAbelianHeightsLePred24 V K : Set T.R) ∪ Set.range m.z)
def MatrixLinearNs1644.IsDiffMatrixExistsPred6 : Prop := ∀ i, ∃ (N : ℕ) (a : (m.κ →₀ ℕ) → m.A V ⊤), m.z i ^ N = ∑ c ∈ m.χ, (a c).1 * m.prod_eq_lem_2 c
def MatrixLinearNs1644.coreArithmeticDef_62 : Ideal (m.A V K) := .span {a | ∃ b : AlgebraicNumbers, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap AlgebraicNumbers T.R b}
def MatrixLinearNs1644.B (A : Subgroup T.G) : Subring T.R := .closure {f | f ∈ T.polynomial_rings_exists_lem A ∧ IsIntegral (m.A V ⊤) f}
def MatrixLinearNs1644.ArtinGaloisNs1088 (x : T.X) : Prop := (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, V.valuation (T.ev x (m.prod_eq_lem_2 c)) = 1
def MatrixLinearNs1644.MatrixLinearNs774 (A : Subgroup T.G) (x x' : T.X) : Prop := m.ArtinGaloisNs1088 V x ∧ m.ArtinGaloisNs1088 V x' ∧ ∀ f ∈ m.B V A, V.valuation (T.ev x f - T.ev x' f) < 1
def MatrixLinearNs1644.SchemesCurvesNs856 (A : Subgroup T.G) : Prop := ∃ l : m.A V ⊤ ≤ m.B V A, ∀ c ∈ m.χ, ∀ a : m.A V ⊤, a.1 = m.prod_eq_lem_2 c →
  (Localization.awayMap (Subring.inclusion l) a).Etale ∧ (Localization.awayMap (Subring.inclusion l) a).Finite
def MatrixLinearNs1644.PolynomialRingsNs106 (w : ValuationSubring T.Ω) : Prop := ∀ a : m.A V ⊤, T.ι a.1 ∈ w ∧ (w.valuation (T.ι a.1) < 1 ↔ a ∈ m.coreArithmeticDef_62 V ⊤)
def MatrixLinearNs1644.PolynomialRingsNs30 : Prop := FiniteDimensional ℚ K ∧ ∀ s : Set T.R, s ⊆ m.A ⊤ K → LinearIndepOn (T.IsAbelianHeightsLePred24 ⊤ K) id s → LinearIndepOn AlgebraicNumbers id s
def MatrixLinearNs1644.WittSubspaceNs42 (x : T.X) : Prop := ∀ i, T.ev x (m.z i) ∈ K
structure MatrixLinearNs1644.CoreArithmeticNs3170 (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ) (p : ℕ) : Prop where
  polynomial_rings_eq_zero_of_inj_lem_4 : V.valuation p < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V
  mvpoly_poly_ideal_eq_zero_lem_18 : (m.coreArithmeticDef_62 V ⊤).IsPrime
  matrix_linear_le_lem_2338 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.IsAbelianHeightsLePred24 V K' ≤ m.A V K'), a.1 = m.prod_eq_lem_2 c →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth
  gen : (∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K), m.prod_eq_lem_2 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)
  polynomial_rings_prop_of_mvpoly_poly_lem_412 : ∃ x, m.ArtinGaloisNs1088 V x
  measurableDef_2 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.IsAbelianHeightsLePred24 V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
    a.1 = m.prod_eq_lem_2 c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale
  deriv_eq_of_has_deriv_lem : ∃ S, LinearIndepOn AlgebraicNumbers id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.IsAbelianHeightsLePred24 V K') S
  core_arithmetic_eq_lem_22208 : let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    let A₀ := Subring.closure ((T.IsAbelianHeightsLePred24 V K : Set T.R) ∪ Set.range x)
    AlgebraicIndependent AlgebraicNumbers x ∧ (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤,
      D.1 = Polynomial.aeval (∑ i, s i • m.z i) (minpoly A₀ (∑ i, s i • m.z i)).derivative →
        D ∉ m.coreArithmeticDef_62 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {∑ i, s i • m.z i}
def IsPrimeValExistsPred4 (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def MatrixLinearNs1644.MatrixLinearNs62 (m' : T.MatrixLinearNs1644) (g : T.G) : Prop := (∀ f, T.ρ g f ∈ m'.B V ⊥ ↔ f ∈ m.B V ⊥) ∧ ∀ x, m'.ArtinGaloisNs1088 V (g • x) ↔ m.ArtinGaloisNs1088 V x
def MatrixLinearNs1644.WittSubspaceWeightsNs (m' : T.MatrixLinearNs1644) (p : ℕ) (g : T.G) (x : T.X) (w : ℤ) : Prop :=
  m.ArtinGaloisNs1088 V x ∧ ∃ s : ℂˣ, V.valuation s.1 = V.valuation p ^ (-w) ∧ m'.ArtinGaloisNs1088 V (s • g • x)
end CombinatoricsGraphNs618

structure ArtinGaloisNs300 (T : CombinatoricsGraphNs618) (D : PolynomialRingsNs280) where
  pr : T.X → IsPolynomialRingsEqPred490 D.n ℝ
  mat : T.G →* CoreArithmeticNs1920 D.n ℚ
  im : Set.range pr = D.X ∧ ∀ x x', pr x = pr x' ↔ ∃ s : ℂˣ, x' = s • x
  inj : Function.Injective mat ∧ ∀ α, α ∈ Set.range mat ↔ ∃ d, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α
  eqv : ∀ g x, pr (g • x) = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (mat g) (pr x)
  op : ∀ A, A ∈ T.Op ↔ ∃ M, 0 < M ∧ ∀ g, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, mat g = CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 → g ∈ A
  can : T.IsCompactAbsExistsPred2 ∧ T.n = matrixLinearDef_510 D.L D.y₀
  sec : IsPolynomialRingsEqPred490 D.n ℝ → T.X
  sc : ∀ y ∈ D.X, pr (sec y) = y ∧ ∀ g, ∃ s : ℂˣ, sec (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (mat g) y) = s • g • sec y ∧ s.1 = D.detDef_26 (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (mat g)) y ^ T.k
  polynomial_rings_iff_lem_218 : ∀ M j (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < M → (D.ArtinGaloisNs1316 M (T.k * j) f ↔ ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R), (∀ i, T.PolynomialRingsNs64 j (g i) ∧
    ∀ a, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, mat a = CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 → T.ρ a (g i) = g i) ∧ ∀ y ∈ D.X, f y = ∑ i, c i * T.ev (sec y) (g i))
structure Is {T : CombinatoricsGraphNs618} {D D' : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.LinearRecurrenceNs6) (M : ℕ) (m : T.MatrixLinearNs1644) : Prop where
  core_arithmetic_eq_of_matrix_lem_476 : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, α * o.mat g = CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 * α
  prodDef_104 : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → Fin (C.r M))), (∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ M (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α (o.pr x)) (e i j)) ∧
    (∀ A ∈ C.𝒯 M, A.card ≤ m.e) ∧ ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, e i j = l
  core_arithmetic_eq_lem_2488 : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u, σ ζ = ζ → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) 1 → ∃ Φ, T.CoreArithmeticNs3736 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 N, α * o.mat g = CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 * α → g ∈ A) → ∀ x x' v,
      C.SchemesCurvesNs244 σ (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α (o.pr x)) (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α (o.pr x')) v → MatrixLinearNs774 (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.CombinatoricsGraphNs820 σ Φ A x (s • x')
def IsMatrixExistsPred248 : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) (D' : Fin l → PolynomialRingsNs280) (C : ∀ i, (D' i).LinearRecurrenceNs6) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ),
  0 < l → (∀ i, (∃ d, CoreArithmeticNs3762.ArtinGaloisNs3002 D (D' i) d (α i)) ∧ 0 < M i ∧ 3 ∣ M i) → ∃ (T : CombinatoricsGraphNs618) (o : ArtinGaloisNs300 T D), ∀ i, ∃ m, Is o (α i) (C i) (M i) m

open CombinatoricsGraphNs618
def IsArtinGaloisExistsPred296 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644), ∃ K₀ π s, m.PolynomialRingsNs30 K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
  m.PolynomialRingsNs30 K ∧ IsPrimeValExistsPred4 fun p V => m.CoreArithmeticNs3170 V K π s p
def IsPrimeCoeffValExistsPred : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) V K π s (p : ℕ), p.Prime → m.PolynomialRingsNs30 K → m.CoreArithmeticNs3170 V K π s p → ∀ A ∈ T.Op, A ≤ m.Γ →
  (A.subgroupOf m.Γ).Normal → (¬ p ∣ A.relIndex m.Γ ∨ ∃ x I τ, m.ArtinGaloisNs1088 V x ∧ m.WittSubspaceNs42 AlgebraicNumbers x ∧ V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧
    T.CoeffStruct6 x (m.z (I 0)) (fun b => m.z (I b.succ)) τ ∧ ∀ f ∈ m.B V A, ∀ a, MvPowerSeries.coeff a (τ f) ∈ V) → m.SchemesCurvesNs856 V A
def IsPrimeIffPred : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644) V K π s π' s' (p : ℕ) g, T.IsCompactAbsExistsPred2 → p.Prime → m.PolynomialRingsNs30 K → m'.PolynomialRingsNs30 K → m.CoreArithmeticNs3170 V K π s p →
  m'.CoreArithmeticNs3170 V K π' s' p → ∀ A ∈ T.Op, A ≤ m.Γ → A.map (MulAut.conj g).toMonoidHom ≤ m'.Γ → m.SchemesCurvesNs856 V A →
    m'.SchemesCurvesNs856 V (A.map (MulAut.conj g).toMonoidHom) → (∀ x, (∃ s : ℂˣ, m.ArtinGaloisNs1088 V (s • x)) ↔ ∃ s : ℂˣ, m'.ArtinGaloisNs1088 V (s • g • x)) → m.MatrixLinearNs62 V m' g
def IsConvexMeasureExistsPred152 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) V K π s (p : ℕ), p.Prime → m.PolynomialRingsNs30 K → m.CoreArithmeticNs3170 V K π s p → m.IsDiffMatrixExistsPred6 V → ∀ A ∈ T.Op, A ≤ m.Γ →
  m.SchemesCurvesNs856 V A → ∀ w w', m.PolynomialRingsNs106 V w → m.PolynomialRingsNs106 V w' → ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → w'.valuation (T.ι f) < 1

end PureShimura.ArtinGaloisNs1350
