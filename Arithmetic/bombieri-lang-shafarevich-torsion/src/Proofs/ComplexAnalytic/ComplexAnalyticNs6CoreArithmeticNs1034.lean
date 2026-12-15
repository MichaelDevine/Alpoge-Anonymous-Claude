import Proofs.PolynomialRings.MatrixLinearNs1428MvpolyPolyEqPart2
import Proofs.ComplexAnalytic.MatrixLinearNs1428Lift
set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6
open Matrix Complex Filter Topology Metric MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

structure CoreArithmeticNs1034 where
  κ : Type
  n : Type
  Γ : Type
  [val_fld_5940 : Fintype κ]
  [val_fld_2694 : DecidableEq κ]
  [fn : Fintype n]
  [deriv_norm_integral_le_lem_2 : DecidableEq n]
  [matrixLinearDef_1292 : Group Γ]
  X : Set (κ → ℂ)
  a : Γ → (κ → ℂ) → κ → ℂ
  ρ : Γ →* Matrix n n ℤ
  MatrixLinearNs1262 : Matrix n n (MvPolynomial κ ℂ)
  WittSubspaceNs282 : Matrix n n (MvPolynomial κ ℂ)
  E : Matrix n n ℂ
  op : IsOpen X
  law : ∀ v ∈ X, a 1 v = v ∧ ∀ γ, a γ v ∈ X ∧ AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : WittSubspaceNs282 * MatrixLinearNs1262 = 1 ∧ E * E = E
attribute [instance] CoreArithmeticNs1034.val_fld_5940 CoreArithmeticNs1034.val_fld_2694 CoreArithmeticNs1034.fn CoreArithmeticNs1034.deriv_norm_integral_le_lem_2 CoreArithmeticNs1034.matrixLinearDef_1292
abbrev complexAnalyticDef_106 (g : CoreArithmeticNs1034) := g.κ
abbrev PolynomialRingsNs1822 (g : CoreArithmeticNs1034) := g.n
abbrev IsMultiplicativeSpectrumPoint (g : CoreArithmeticNs1034) := g.Γ
abbrev complexAnalyticDef_90 (g : CoreArithmeticNs1034) := complexAnalyticDef_106 g → ℂ
abbrev AbelianHeightsNs14 (g : CoreArithmeticNs1034) (R : Type) := Matrix (PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g) R
variable {g : CoreArithmeticNs1034}
open Classical in
def complexAnalyticDef_36 (γ : IsMultiplicativeSpectrumPoint g) (v : complexAnalyticDef_90 g) : complexAnalyticDef_90 g := if v ∈ g.X then g.a γ v else v
theorem complex_analytic_eq_lem_334 (γ : IsMultiplicativeSpectrumPoint g) {v : complexAnalyticDef_90 g} (h : v ∈ g.X) : complexAnalyticDef_36 γ v = g.a γ v := if_pos h
def IsAnalyticLtPred (_ : IsMultiplicativeSpectrumPoint g) (v : complexAnalyticDef_90 g) : Prop := v ∈ g.X
def complexAnalyticDef_30 (R : Type) [CommRing R] (γ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g R := (g.ρ γ).map (Int.cast : ℤ → R)
def complexAnalyticDef_136 (R : Type) [CommRing R] (γ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g R) : AbelianHeightsNs14 g R := complexAnalyticDef_30 R γ * b * complexAnalyticDef_30 R γ⁻¹
def CoreArithmeticNs32 (v : complexAnalyticDef_90 g) (y : AbelianHeightsNs14 g ℂ) : Prop := (1 - g.E) * g.WittSubspaceNs282.map (MvPolynomial.eval v) * y * g.E = 0
def ev (v : complexAnalyticDef_90 g) (a : AbelianHeightsNs14 g ℂ) : AbelianHeightsNs14 g ℂ :=
  (1 - g.E) * g.WittSubspaceNs282.map (MvPolynomial.eval v) * a * g.MatrixLinearNs1262.map (MvPolynomial.eval v) * g.E
def IsComplexAnalyticEqPred162 : Prop := ∀ (g : CoreArithmeticNs1034) (v : complexAnalyticDef_90 g), complexAnalyticDef_36 1 v = v ∧ ∀ γ : IsMultiplicativeSpectrumPoint g, IsAnalyticLtPred γ v → AnalyticAt ℂ (complexAnalyticDef_36 γ) v ∧ True ∧ True ∧
  ∀ γ' : IsMultiplicativeSpectrumPoint g, IsAnalyticLtPred γ' (complexAnalyticDef_36 γ v) ∧ complexAnalyticDef_36 (γ' * γ) v = complexAnalyticDef_36 γ' (complexAnalyticDef_36 γ v)
theorem complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred162 := fun g v => ⟨by
  by_cases h : v ∈ g.X
  exacts [(complex_analytic_eq_lem_334 1 h).trans (g.law v h).1, if_neg h], fun γ h => by
  obtain ⟨h1, h2, h3⟩ := (g.law v h).2 γ
  exact ⟨h2.congr ((g.op.eventually_mem h).mono fun _ hy => (complex_analytic_eq_lem_334 γ hy).symm), trivial, trivial,
    fun δ => by rw [complex_analytic_eq_lem_334 γ h, complex_analytic_eq_lem_334 _ h, complex_analytic_eq_lem_334 δ h1]; exact ⟨h1, h3 δ⟩⟩⟩
structure MatrixLinearNs1134 (g : CoreArithmeticNs1034) (m : Type) [Fintype m] where
  Γ : Subgroup (IsMultiplicativeSpectrumPoint g)
  Ω : Set (complexAnalyticDef_90 g)
  x : complexAnalyticDef_90 g → m → ℂ
  isOpen : IsOpen Ω
  schemes_curves_eq_lem_3268 : ∀ γ ∈ Γ, ∀ v ∈ Ω, IsAnalyticLtPred γ v
  schemes_curves_eq_lem_248 : ∀ γ ∈ Γ, ∀ v ∈ Ω, complexAnalyticDef_36 γ v ∈ Ω ∧ x (complexAnalyticDef_36 γ v) = x v
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ x Ω
  core_arithmetic_eq_lem_19028 : ∀ v ∈ Ω, ∃ f : complexAnalyticDef_106 g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, complexAnalyticDef_36 γ v ∈ K'
structure ComplexAnalyticNs122 {m : Type} [Fintype m] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g) where
  IsPrimeAbsMemPred : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ
  μ : complexAnalyticDef_90 g → ℂ
  f : complexAnalyticDef_106 g → m
  W : Set (complexAnalyticDef_90 g)
  B : complexAnalyticDef_106 g → complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ
  val_fld_4678 : IsAnalyticMatrixMatrixEqPred ℂ IsPrimeAbsMemPred U.Ω
  zmod_eq_lem_226 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ IsPrimeAbsMemPred (complexAnalyticDef_36 γ v) = κ • (complexAnalyticDef_30 ℂ γ * IsPrimeAbsMemPred v)
  flag : ∀ v ∈ U.Ω, CoreArithmeticNs32 v (IsPrimeAbsMemPred v)
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  artin_galois_eq_lem_7100 : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  analytic_fld_6 : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (IsPrimeAbsMemPred v).det ≠ 0
  prop_fld_1390 : ∀ k, IsAnalyticMatrixMatrixEqPred ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, convexMeasureDef_96 ℂ (fun y => (μ y)⁻¹ • IsPrimeAbsMemPred y) v w =
    ((μ v)⁻¹ • IsPrimeAbsMemPred v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  abs_eq_lem_1334 : ∀ j, ComplexAnalyticNs22 W (fun v p => U.x v (f p)) (fun v => U.x v j)
  prop_fld_1152 : ∀ k i j, ComplexAnalyticNs22 W (fun v p => U.x v (f p)) (fun v => B k v i j)
abbrev TensorLiouvilleUltraNs (g : CoreArithmeticNs1034) (e : Type) := complexAnalyticDef_90 g × (e → ℂ)
abbrev WittSubspaceNs134 (g : CoreArithmeticNs1034) (d e : Type) := (d → ℂ) × TensorLiouvilleUltraNs g e
def IsAbsEqPred26 {e : Type} (γ : IsMultiplicativeSpectrumPoint g) (q : TensorLiouvilleUltraNs g e) : TensorLiouvilleUltraNs g e := (complexAnalyticDef_36 γ q.1, q.2)
section
variable {G : CoreArithmeticNs1034} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def CoreArithmeticOneNs (U : MatrixLinearNs1134 g m) (Q : ComplexAnalyticNs60 d (m ⊕ e)) (w : d → ℂ) (q : TensorLiouvilleUltraNs g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, zmodDef_250 (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def IsMvpolyPolyAbsEventuallyPred (U : MatrixLinearNs1134 g m) (Q : ComplexAnalyticNs60 d (m ⊕ e)) : Set (WittSubspaceNs134 g d e) :=
  {p | ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, CoreArithmeticOneNs U Q w (σ w)}
structure AnalyticMvpolyPolyStruct (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, IsAnalyticLtPred γ p.2.1
  schemes_curves_eq_lem_248 : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, IsAbsEqPred26 γ p.2) ∈ S
  loc : ∀ polynomial_rings_lt_lem_158, MvPolynomial.eval polynomial_rings_lt_lem_158 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → TensorLiouvilleUltraNs g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball polynomial_rings_lt_lem_158 r) ∧ ∀ w ∈ Metric.ball polynomial_rings_lt_lem_158 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball polynomial_rings_lt_lem_158 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = IsAbsEqPred26 γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
def IsAnalyticExpNormExistsPred2 (U : MatrixLinearNs1134 G m) (β : ℂ → complexAnalyticDef_90 G) : Prop := AnalyticOnNhd ℂ β MatrixLinearNs4 ∧ Set.MapsTo β MatrixLinearNs4 U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def ArtinGaloisNs2378 (U : MatrixLinearNs1134 G m) (φ : complexAnalyticDef_90 G → ℂ) : Prop := ∀ β, IsAnalyticExpNormExistsPred2 U β → AbelianHeightsNs380 fun u => φ (β u)
def IsMvpolyPolyPrimeEqPred (U : MatrixLinearNs1134 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def CoreArithmeticNs82 (U : MatrixLinearNs1134 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = complexAnalyticDef_36 γ v
end
structure Lift {G : CoreArithmeticNs1034} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
    (β : ℂ → WittSubspaceNs134 G d e) : Prop where
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ β MatrixLinearNs4
  mem : ∀ u ∈ MatrixLinearNs4, β u ∈ S
  core_arithmetic_prop_of_prime_lem_8 : ∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : MatrixLinearNs1134 g m} {v1 : complexAnalyticDef_90 g}
def ComplexAnalyticNs122.G (C : ComplexAnalyticNs122 U v1) (v : complexAnalyticDef_90 g) : AbelianHeightsNs14 g ℂ := (C.μ v)⁻¹ • C.IsPrimeAbsMemPred v
structure CoreArithmeticNs228 (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  analytic_fld_2 : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  sum_eq_of_diff_lem : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : ComplexAnalyticNs160 (ball 0 ρ) a
  ne : Nonempty d1
  prop_fld_2358 : ∀ p, ComplexAnalyticNs22 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  abs_eq_lem_1334 : ∀ j, ComplexAnalyticNs22 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  prop_fld_2276 : ∀ i j, ComplexAnalyticNs22 (ball 0 ρ) a (fun u => C.G (α u) i j)
structure ComplexAnalyticNs2 (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : ComplexAnalyticNs60 (d1 ⊕ d2) (m ⊕ PolynomialRingsNs1822 g × PolynomialRingsNs1822 g)
  σ : (d1 ⊕ d2 → ℂ) → complexAnalyticDef_90 g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  artinGaloisDef_1108 : (d1 ⊕ d2 → ℂ) → AbelianHeightsNs14 g ℂ
  abs_ne_zero_of_mvpoly_poly_lem_22 : AnalyticConvexStruct a Δ D
  sub : Δ ⊆ ball 0 ρ
  polynomial_rings_eq_lem_5700 : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  analytic_fld_4 : AnalyticOnNhd ℂ σ D
  analytic_fld : AnalyticOnNhd ℂ ξ D
  convexMeasureDef_704 : IsAnalyticMatrixMatrixEqPred ℂ artinGaloisDef_1108 D
  prop_fld_968 : ∀ p, IsMatrixLinearEqPred582 D fun w => σ w p
  mvpoly_poly_exists_lem_76 : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, zmodDef_250 (Q.P j) w (Sum.elim (ξ w) (fun e : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => artinGaloisDef_1108 w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ artinGaloisDef_1108 (a u) = C.G (α u)
structure ComplexAnalyticNs64 (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends ComplexAnalyticNs2 C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → complexAnalyticDef_90 g
  card_ne_zero_of_mvpoly_poly_lem : AnalyticOnNhd ℂ s D
  matrix_linear_eventually_lem_18 : ∀ w ∈ D, s w ∈ C.W ∧ (artinGaloisDef_1108 w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  val_prod_le_lem : ∀ u ∈ Δ, s (a u) = α u
def ComplexAnalyticNs64.c {C : ComplexAnalyticNs122 U v1} {α : ℂ → complexAnalyticDef_90 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : ComplexAnalyticNs64 C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : AbelianHeightsNs14 g ℂ := X.artinGaloisDef_1108 w * (C.G (X.s w))⁻¹
end
def IsInjExistsPred34 : Prop := ∀ (g : CoreArithmeticNs1034) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 g m)
  (Q : ComplexAnalyticNs60 d (m ⊕ e)) (polynomial_rings_lt_lem_158 : d → ℂ) (q0 : TensorLiouvilleUltraNs g e), CoreArithmeticOneNs U Q polynomial_rings_lt_lem_158 q0 → ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs g e,
    AnalyticAt ℂ σ polynomial_rings_lt_lem_158 ∧ σ polynomial_rings_lt_lem_158 = q0 ∧ ∀ᶠ p in 𝓝 (polynomial_rings_lt_lem_158, q0), CoreArithmeticOneNs U Q p.1 p.2 → p.2 = σ p.1
def IsComplexAnalyticEqPred98 : Prop := CoreArithmeticNs100 → DerivInjStruct → IsInjExistsPred34
def IsMvpolyPolyCompactEventuallyPred : Prop := ∀ (g : CoreArithmeticNs1034) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 g m)
  (Q : ComplexAnalyticNs60 d (m ⊕ e)) (polynomial_rings_lt_lem_158 : d → ℂ), MvPolynomial.eval polynomial_rings_lt_lem_158 Q.h ≠ 0 → ∃ K : Set (TensorLiouvilleUltraNs g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, ∀ q, CoreArithmeticOneNs U Q w q → ∃ γ ∈ U.Γ, IsAbsEqPred26 γ q ∈ K
def IsMvpolyPolyAnalyticExistsPred : Prop := ∀ (g : CoreArithmeticNs1034) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 g m)
  (Q : ComplexAnalyticNs60 d (m ⊕ e)) (polynomial_rings_lt_lem_158 : d → ℂ), MvPolynomial.eval polynomial_rings_lt_lem_158 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → TensorLiouvilleUltraNs g e) × Set (TensorLiouvilleUltraNs g e)), 𝓑.Finite ∧
      (∀ w ∈ ball polynomial_rings_lt_lem_158 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball polynomial_rings_lt_lem_158 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball polynomial_rings_lt_lem_158 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, CoreArithmeticOneNs U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball polynomial_rings_lt_lem_158 r, ∀ q, CoreArithmeticOneNs U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, IsAbsEqPred26 γ q ∈ b.2
def IsComplexAnalyticEqPred8 : Prop := IsInjExistsPred34 → IsMvpolyPolyCompactEventuallyPred → IsMvpolyPolyAnalyticExistsPred
def SchemesCurvesNs34 : Prop := ∀ (g : CoreArithmeticNs1034) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 g m)
  (Q : ComplexAnalyticNs60 d (m ⊕ e)), AnalyticMvpolyPolyStruct Q.h (IsMvpolyPolyAbsEventuallyPred U Q) U.Γ
def IsComplexAnalyticEqPred4 : Prop := IsComplexAnalyticEqPred162 → IsInjExistsPred34 → IsMvpolyPolyAnalyticExistsPred → SchemesCurvesNs34
def MatrixStruct112 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → ∀ p ∈ S,
    ∃ h_step_hyp_34788 ≤ Γ, AnalyticMvpolyPolyStruct h (connectedComponentIn S p) h_step_hyp_34788
def IsComplexAnalyticEqPred178 : Prop := IsComplexAnalyticEqPred162 → MatrixStruct112
def MatrixZmodStruct : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def IsComplexAnalyticEqPred190 : Prop := MvpolyPolyAbsStruct10 → MatrixZmodStruct
def CardZmodStruct : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → ∀ F : WittSubspaceNs134 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ polynomial_rings_lt_lem_158 σ, ContinuousAt σ polynomial_rings_lt_lem_158 ∧ ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def IsComplexAnalyticEqPred226 : Prop := IsComplexAnalyticEqPred162 → CardZmodStruct
def IsMvpolyPolyAbsNeZeroPred4 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def IsComplexAnalyticEqPred244 : Prop := IsComplexAnalyticEqPred162 → IsMvpolyPolyAbsNeZeroPred4
def IsMvpolyPolyAnalyticExistsPred2 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f MatrixLinearNs4 →
    (∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ MatrixLinearNs4, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → TensorLiouvilleUltraNs g e, AnalyticOnNhd ℂ β MatrixLinearNs4 ∧ β u0 = q ∧ ∀ u ∈ MatrixLinearNs4, (f u, β u) ∈ S
def IsComplexAnalyticEqPred238 : Prop := IsComplexAnalyticEqPred162 → IsMvpolyPolyAbsNeZeroPred4 → IsMvpolyPolyAnalyticExistsPred2
def IsMvpolyPolyEqZeroPred20 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → ∀ F F' : WittSubspaceNs134 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def IsComplexAnalyticEqPred72 : Prop := CardZmodStruct → IsMvpolyPolyEqZeroPred20
def PolynomialRingsNs2176 : Prop := ∀ (g : CoreArithmeticNs1034) (m d : Type) [Fintype m] [Fintype d] (U : MatrixLinearNs1134 g m) (Q : ComplexAnalyticNs60 d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, zmodDef_250 (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (polynomial_rings_lt_lem_158 : d → ℂ) (σ : (d → ℂ) → TensorLiouvilleUltraNs g Empty), AnalyticAt ℂ σ polynomial_rings_lt_lem_158 ∧
      ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, CoreArithmeticOneNs U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def IsComplexAnalyticEqPred80 : Prop := MvpolyPolyAbsStruct10 → IsMvpolyPolyAnalyticExistsPred → PolynomialRingsNs2176
def MatrixLinearNs1284 : Prop := ∀ (g : CoreArithmeticNs1034) (m : Type) [Fintype m] (U : MatrixLinearNs1134 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (WittSubspaceNs134 g (Fin n) Empty)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), P.IsPrime →
    ComplexAnalyticNs160 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, ComplexAnalyticNs22 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → AnalyticMvpolyPolyStruct h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def IsComplexAnalyticEqPred172 : Prop := MatrixLinearNs2372.MvpolyPolyIdealStruct116 → MatrixLinearNs1124 → MatrixLinearNs1284
def IsMvpolyPolyIdealExistsPred170 : Prop := ∀ (G : CoreArithmeticNs1034) (m : Type) [Fintype m] (U : MatrixLinearNs1134 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : ComplexAnalyticNs60 (Fin n) (m ⊕ Empty))
    (S : Set (WittSubspaceNs134 G (Fin n) Empty)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), Γ ≤ U.Γ ∧ AnalyticMvpolyPolyStruct Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, CoreArithmeticOneNs U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def IsComplexAnalyticEqPred242 : Prop := ComplexAnalyticStruct24 → MvpolyPolyStruct14 → SchemesCurvesNs34 → MatrixStruct112 → CardZmodStruct → PolynomialRingsNs1186 → PolynomialRingsNs2176 → MatrixLinearNs1284 → IsMvpolyPolyIdealExistsPred170
def MatrixLinearNs1506 : Prop := ∀ (g : CoreArithmeticNs1034) (m : Type) [Fintype m] (U : MatrixLinearNs1134 g m) (α : ℂ → complexAnalyticDef_90 g) (C : ComplexAnalyticNs122 U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (complexAnalyticDef_106 g ⊕ complexAnalyticDef_106 g)) (t : Finset (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), CoreArithmeticNs228 C α ρ a ∧
      IsMvpolyPolyEventuallyPred6 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def IsComplexAnalyticEqPred294 : Prop := WittSubspaceWeightNs10 → MvpolyPolyAnalyticStruct → MvpolyPolyAnalyticStruct2 → ComplexAnalyticStruct24 → MatrixLinearNs1506
def IsComplexAnalyticEqPred148 : Prop := ∀ (g : CoreArithmeticNs1034) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g)
  (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), CoreArithmeticNs228 C α ρ a → Nonempty (ComplexAnalyticNs2 C α ρ a)
def IsComplexAnalyticEqPred258 : Prop := CoreArithmeticNs100 → WittSubspaceWeightNs10 → MvpolyPolyStruct14 → IsComplexAnalyticEqPred148
def IsComplexAnalyticEqPred184 : Prop := ∀ (g : CoreArithmeticNs1034) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g)
  (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), CoreArithmeticNs228 C α ρ a → ComplexAnalyticNs2 C α ρ a → Nonempty (ComplexAnalyticNs64 C α ρ a)
def IsComplexAnalyticEqPred280 : Prop := PolynomialRingsNs994 → DerivInjStruct → IsComplexAnalyticEqPred184
def IsDerivEqZeroPred2 : Prop := ∀ (g : CoreArithmeticNs1034) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g)
  (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), CoreArithmeticNs228 C α ρ a → ∀ X : ComplexAnalyticNs64 C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ CoreArithmeticNs32 (X.σ w) (X.artinGaloisDef_1108 w) ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def IsComplexAnalyticEqPred100 : Prop := MatrixLinearNs996 → WittSubspaceWeightNs10 → MvpolyPolyAnalyticStruct → MvpolyPolyAnalyticStruct2 → ArtinGaloisNs2224 → IsDerivEqZeroPred2
def MatrixLinearNs2746 : Prop := ∀ (g : CoreArithmeticNs1034) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g) (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : ComplexAnalyticNs64 C α ρ a),
    IsAnalyticMatrixMatrixEqPred ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, IsMatrixLinearEqPred582 X.D fun w => artinGaloisDef_26 X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      artinGaloisDef_26 X.c i w = convexMeasureDef_96 ℂ X.artinGaloisDef_1108 w (Pi.single i 1) * (X.artinGaloisDef_1108 w)⁻¹
def IsComplexAnalyticEqPred18 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → MatrixLinearNs996 → MvpolyPolyAnalyticStruct → MvpolyPolyAnalyticStruct2 → ArtinGaloisNs2224 → MatrixLinearNs2746
def NormStruct38 : Prop := ∀ (g : CoreArithmeticNs1034) (d : Type) [Fintype d] (artinGaloisDef_1108 : (d → ℂ) → AbelianHeightsNs14 g ℂ) (σ : (d → ℂ) → complexAnalyticDef_90 g) (w z : d → ℂ),
  IsAnalyticMatrixMatrixEqPred ℂ artinGaloisDef_1108 {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, CoreArithmeticNs32 (σ y) (artinGaloisDef_1108 y)) →
    (artinGaloisDef_1108 w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (σ w) (convexMeasureDef_96 ℂ artinGaloisDef_1108 w z * (artinGaloisDef_1108 w)⁻¹) = 0
def IsComplexAnalyticEqPred262 : Prop := PolynomialRingsNs994 → NormStruct38
def SumStruct94 : Prop := ∀ (g : CoreArithmeticNs1034) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : complexAnalyticDef_90 g) (ω : d1 ⊕ d2 → AbelianHeightsNs14 g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (AbelianHeightsNs14 g ℂ), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def PolynomialRingsNs120 : Prop := ∀ (g : CoreArithmeticNs1034) (m d : Type) [Fintype m] [Fintype d] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g) (C : ComplexAnalyticNs122 U v1)
  (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g))) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (𝔥 : Submodule ℂ (AbelianHeightsNs14 g ℂ))
  (s : (d → ℂ) → complexAnalyticDef_90 g) (artinGaloisDef_1108 : (d → ℂ) → AbelianHeightsNs14 g ℂ) (polynomial_rings_lt_lem_158 : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s polynomial_rings_lt_lem_158 → IsAnalyticMatrixMatrixEqPred ℂ artinGaloisDef_1108 {polynomial_rings_lt_lem_158} → artinGaloisDef_1108 polynomial_rings_lt_lem_158 = C.G (s polynomial_rings_lt_lem_158) →
    (∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, s w, fun e : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => artinGaloisDef_1108 w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ artinGaloisDef_1108 w * (C.G (s w))⁻¹ ∈ AbelianHeightsNs252 𝔥) →
    ∀ γ ∈ Γ, IsAbelianHeightsExistsPred94 𝔥 (complexAnalyticDef_136 ℂ γ)
def IsComplexAnalyticEqPred260 : Prop := PolynomialRingsNs994 → CardZmodStruct → PolynomialRingsNs120
def IsPolynomialRingsLePred174 : Prop := ∀ (g : CoreArithmeticNs1034) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g) (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    CoreArithmeticNs228 C α ρ a → ∀ X : ComplexAnalyticNs64 C α ρ a, ∃ core_arithmetic_eq_lem_20322 ∈ X.Δ, ∃ (S : Set (WittSubspaceNs134 g (d1 ⊕ d2) (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g)))
      (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (𝔥 : Submodule ℂ (AbelianHeightsNs14 g ℂ)) (E : Submodule ℂ (AbelianHeightsNs14 g ℂ)),
      Γ ≤ U.Γ ∧ AnalyticMvpolyPolyStruct X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => X.artinGaloisDef_1108 w e.1 e.2) ∈ S ∧ ∀ j, artinGaloisDef_26 X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 X.c i (a core_arithmetic_eq_lem_20322)) ∧ IsSubmoduleMatrixMemPred 𝔥 ∧ (∀ γ ∈ Γ, IsAbelianHeightsExistsPred94 𝔥 (complexAnalyticDef_136 ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (α core_arithmetic_eq_lem_20322) b ∈ E
def IsPolynomialRingsEqPred248 : Prop := SchemesCurvesNs34 → MatrixStruct112 → IsDerivEqZeroPred2 → MatrixLinearNs2746 → WittSubspaceNs1172 → SchemesCurvesNs650 → NormStruct38 → SumStruct94 → PolynomialRingsNs120 → IsPolynomialRingsLePred174
def IsMvpolyPolyAnalyticExistsPred6 : Prop := ∀ (G : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f MatrixLinearNs4 →
    (∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → TensorLiouvilleUltraNs G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β MatrixLinearNs4 ∧ ∀ u ∈ MatrixLinearNs4, (f u, β u) ∈ S) ∧
      ∀ u ∈ MatrixLinearNs4, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = IsAbsEqPred26 γ (β u)
def IsComplexAnalyticEqPred12 : Prop := IsComplexAnalyticEqPred162 → IsMvpolyPolyAnalyticExistsPred2 → IsMvpolyPolyAnalyticExistsPred6
def IsMvpolyPolyEventuallyPred14 : Prop := ∀ (G : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → ∀ φ : WittSubspaceNs134 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, IsAbsEqPred26 γ p.2) = φ p) →
    (∀ (β : ℂ → WittSubspaceNs134 G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ derivDef_38 (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → IsAbsExistsPred294 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def IsComplexAnalyticEqPred68 : Prop := MatrixZmodStruct → CardZmodStruct → CoreArithmeticNs234 → IsMvpolyPolyAnalyticExistsPred6 → IsMvpolyPolyEventuallyPred14
def IsMvpolyPolyDerivEventuallyPred2 : Prop := ∀ (G : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → ∀ φ : WittSubspaceNs134 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → WittSubspaceNs134 G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def IsComplexAnalyticEqPred60 : Prop := CardZmodStruct → IsMvpolyPolyDerivEventuallyPred2
def IsPolyDiffExistsPred : Prop := ∀ (G : CoreArithmeticNs1034) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 G m) (Q : ComplexAnalyticNs60 d (m ⊕ e))
  (S : Set (WittSubspaceNs134 G d e)) β, (∀ p ∈ S, CoreArithmeticOneNs U Q p.1 p.2) → Lift Q.h S β →
    IsAnalyticExpNormExistsPred2 U (fun u => (β u).2.1) ∧ ∀ j, AbelianHeightsNs380 fun u => (β u).2.2 j

end PureShimura.ComplexAnalyticNs6
