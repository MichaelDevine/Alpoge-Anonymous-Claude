import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ArtinGaloisNs1088

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev PolynomialRingsNs1822 (g : ℕ) := Fin g ⊕ Fin g
abbrev complexAnalyticDef_106 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev complexAnalyticDef_90 (g : ℕ) := complexAnalyticDef_106 g → ℂ
def sym (v : complexAnalyticDef_90 g) : ArtinGaloisNs1088 g :=
  of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
def mvpolyPolySuppDef_10 (τ : ArtinGaloisNs1088 g) : complexAnalyticDef_90 g := fun p => τ p.1.1 p.1.2
def ArtinGaloisNs2080 (g : ℕ) : Set (complexAnalyticDef_90 g) := {v | sym v ∈ absDef_314 g}
def complexAnalyticDef_36 (γ : IsMultiplicativeSpectrumPoint g) (v : complexAnalyticDef_90 g) : complexAnalyticDef_90 g := mvpolyPolySuppDef_10 (arithmeticAction γ.1 (sym v))
def MatrixLinearNs1444 (τ : ArtinGaloisNs1088 g) : AbelianHeightsNs14 g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def IsAbsExistsPred380 (v : complexAnalyticDef_90 g) : AbelianHeightsNs14 g ℝ := MatrixLinearNs1444 (sym v)
def IsMatrixMatrixEqZeroPred2 {R : Type} [CommRing R] (a : AbelianHeightsNs14 g R) : Prop :=
  aᵀ * Matrix.J (Fin g) R + Matrix.J (Fin g) R * a = 0
def complexAnalyticDef_30 (R : Type) [CommRing R] (γ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g R := γ.1.map (Int.cast : ℤ → R)
def complexAnalyticDef_136 (R : Type) [CommRing R] (γ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g R) : AbelianHeightsNs14 g R := complexAnalyticDef_30 R γ * b * complexAnalyticDef_30 R γ⁻¹
def pp (J : AbelianHeightsNs14 g ℝ) : Submodule ℝ (AbelianHeightsNs14 g ℝ) :=
  LinearMap.ker (LinearMap.mulRight ℝ J + LinearMap.mulLeft ℝ J)
def ev (τ : ArtinGaloisNs1088 g) (a : AbelianHeightsNs14 g ℂ) : ArtinGaloisNs1088 g := fromCols (1 : ArtinGaloisNs1088 g) (-τ) * a * fromRows τ (1 : ArtinGaloisNs1088 g)
def IsSubmoduleMatrixEqPred (J : AbelianHeightsNs14 g ℝ) : Prop :=
  J * J = -1 ∧ IsMatrixMatrixEqZeroPred2 J ∧ (-(Matrix.J (Fin g) ℝ * J)).PosDef
def PolynomialRingsNs74 (J : AbelianHeightsNs14 g ℝ) (U : Submodule ℝ (AbelianHeightsNs14 g ℝ)) : Prop := ∀ a ∈ U, J * a - a * J ∈ U
def matrix_linear_exists_lem_284 {R n : Type} [CommRing R] [Fintype n] (U : Set (Matrix n n R)) : Submodule R (Matrix n n R) :=
  Submodule.span R {c | ∃ a ∈ U, ∃ b ∈ U, c = a * b - b * a}
def IsMatrixSumExistsPred6 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (a : AbelianHeightsNs14 g ℚ) : Prop :=
  ∃ (s : Finset (IsMultiplicativeSpectrumPoint g)) (c : IsMultiplicativeSpectrumPoint g → ℚ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b : AbelianHeightsNs14 g R,
    a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R) = ∑ γ ∈ s, (c γ : R) • (complexAnalyticDef_136 R γ b - b)

section
variable (𝕜 : Type) [RCLike 𝕜] {E m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
def IsAnalyticMatrixMatrixEqPred (f : E → Matrix m n 𝕜) (s : Set E) : Prop := ∀ i j, AnalyticOnNhd 𝕜 (fun x => f x i j) s
def convexMeasureDef_96 (f : E → Matrix m n 𝕜) (x v : E) : Matrix m n 𝕜 := of fun i j => fderiv 𝕜 (fun y => f y i j) x v
end
def derivDef_38 (f : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z 1) u 1 + fderiv ℝ (fun z => fderiv ℝ f z I) u I
def MatrixLinearNs4 : Set ℂ := {u | 0 < u.im}
def ackermannBound (u : ℂ) : ℝ := ‖u + I‖ ^ 2 / u.im

def mvpolyPolyMatrixDef_12 {p : Type} (Hp : p → p → MvPolynomial (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ) (J : AbelianHeightsNs14 g ℝ) : Matrix p p ℝ :=
  of fun i j => MvPolynomial.eval (fun e => J e.1 e.2) (Hp i j)
structure MvpolyPolyStruct122 (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : IsMultiplicativeSpectrumPoint g →* Matrix p p ℤ
  matrix_fld_24 : AbelianHeightsNs14 g ℝ →ₗ[ℝ] Matrix p p ℝ
  Hp : p → p → MvPolynomial (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ
  pos : ∀ v ∈ ArtinGaloisNs2080 g, (mvpolyPolyMatrixDef_12 Hp (IsAbsExistsPred380 v)).PosDef
  inv : ∀ γ, ∀ v ∈ ArtinGaloisNs2080 g, ((ρ γ).map (Int.cast : ℤ → ℝ))ᵀ * mvpolyPolyMatrixDef_12 Hp (IsAbsExistsPred380 (complexAnalyticDef_36 γ v)) *
    (ρ γ).map (Int.cast : ℤ → ℝ) = mvpolyPolyMatrixDef_12 Hp (IsAbsExistsPred380 v)
  deriv_sum_eq_of_coeff_lem : ∀ v ∈ ArtinGaloisNs2080 g, ∀ w : complexAnalyticDef_90 g, convexMeasureDef_96 ℝ (fun y => mvpolyPolyMatrixDef_12 Hp (IsAbsExistsPred380 y)) v w = mvpolyPolyMatrixDef_12 Hp (IsAbsExistsPred380 v) * matrix_fld_24 (convexMeasureDef_96 ℝ IsAbsExistsPred380 v (I • w))

structure MatrixLinearNs1134 (g : ℕ) (m : Type) [Fintype m] where
  Γ : Subgroup (IsMultiplicativeSpectrumPoint g)
  Ω : Set (complexAnalyticDef_90 g)
  x : complexAnalyticDef_90 g → m → ℂ
  isOpen : IsOpen Ω
  schemes_curves_eq_lem_3268 : ∀ γ ∈ Γ, ∀ v ∈ Ω, (den γ.1 (sym v)).det ≠ 0
  schemes_curves_eq_lem_248 : ∀ γ ∈ Γ, ∀ v ∈ Ω, complexAnalyticDef_36 γ v ∈ Ω ∧ x (complexAnalyticDef_36 γ v) = x v
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ x Ω
  core_arithmetic_eq_lem_19028 : ∀ v ∈ Ω, ∃ f : complexAnalyticDef_106 g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, complexAnalyticDef_36 γ v ∈ K'

def zmodDef_250 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ :=
  (P.map (MvPolynomial.eval w)).eval y
def ComplexAnalyticNs22 {E d : Type} (D : Set E) (ξ : E → d → ℂ) (φ : E → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial d ℂ), P ≠ 0 ∧ ∀ w ∈ D, zmodDef_250 P (ξ w) (φ w) = 0
def IsMatrixLinearEqPred582 {d : Type} (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) : Prop := ComplexAnalyticNs22 D id φ
def IsMvpolyPolyEventuallyPred6 {d : Type} (u0 : ℂ) (a : ℂ → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ᶠ u in 𝓝 u0, MvPolynomial.eval (a u) P = 0) → P = 0

structure ComplexAnalyticNs122 {m : Type} [Fintype m] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g) where
  IsPrimeAbsMemPred : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ
  μ : complexAnalyticDef_90 g → ℂ
  f : complexAnalyticDef_106 g → m
  W : Set (complexAnalyticDef_90 g)
  B : complexAnalyticDef_106 g → complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ
  val_fld_4678 : IsAnalyticMatrixMatrixEqPred ℂ IsPrimeAbsMemPred U.Ω
  zmod_eq_lem_226 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ IsPrimeAbsMemPred (complexAnalyticDef_36 γ v) = κ • (complexAnalyticDef_30 ℂ γ * IsPrimeAbsMemPred v)
  flag : ∀ v ∈ U.Ω, (IsPrimeAbsMemPred v).toBlocks₁₂ = sym v * (IsPrimeAbsMemPred v).toBlocks₂₂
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

structure ComplexAnalyticNs60 (d ι : Type) where
  P : ι → Polynomial (MvPolynomial d ℂ)
  h : MvPolynomial d ℂ
  ne : h ≠ 0
  lc : ∀ j, (P j).leadingCoeff ∣ h
  sep : ∀ j, ∃ u v, u * P j + v * Polynomial.derivative (P j) = Polynomial.C h

abbrev TensorLiouvilleUltraNs (g : ℕ) (e : Type) := complexAnalyticDef_90 g × (e → ℂ)
abbrev WittSubspaceNs134 (g : ℕ) (d e : Type) := (d → ℂ) × TensorLiouvilleUltraNs g e
def IsAbsEqPred26 {e : Type} (γ : IsMultiplicativeSpectrumPoint g) (q : TensorLiouvilleUltraNs g e) : TensorLiouvilleUltraNs g e := (complexAnalyticDef_36 γ q.1, q.2)
section
variable {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def CoreArithmeticOneNs (U : MatrixLinearNs1134 g m) (Q : ComplexAnalyticNs60 d (m ⊕ e)) (w : d → ℂ) (q : TensorLiouvilleUltraNs g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, zmodDef_250 (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def IsMvpolyPolyAbsEventuallyPred (U : MatrixLinearNs1134 g m) (Q : ComplexAnalyticNs60 d (m ⊕ e)) : Set (WittSubspaceNs134 g d e) :=
  {p | ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, CoreArithmeticOneNs U Q w (σ w)}
structure AnalyticMvpolyPolyStruct (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, (den γ.1 (sym p.2.1)).det ≠ 0
  schemes_curves_eq_lem_248 : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, IsAbsEqPred26 γ p.2) ∈ S
  loc : ∀ polynomial_rings_lt_lem_158, MvPolynomial.eval polynomial_rings_lt_lem_158 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → TensorLiouvilleUltraNs g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball polynomial_rings_lt_lem_158 r) ∧ ∀ w ∈ Metric.ball polynomial_rings_lt_lem_158 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball polynomial_rings_lt_lem_158 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = IsAbsEqPred26 γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
structure ConvexMeasureNs2114 (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (g' : ℕ) where
  pr : complexAnalyticDef_90 g → complexAnalyticDef_90 g'
  π : Γ →* IsMultiplicativeSpectrumPoint g'
  matrix_linear_eq_lem_6810 : ∀ p ∈ S, AnalyticAt ℂ pr p.2.1 ∧ pr p.2.1 ∈ ArtinGaloisNs2080 g'
  zmod_eq_lem_226 : ∀ γ : Γ, ∀ p ∈ S, pr (complexAnalyticDef_36 γ.1 p.2.1) = complexAnalyticDef_36 (π γ) (pr p.2.1)
structure PolynomialRingsPolyNs (S : Set (complexAnalyticDef_90 g)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (𝔫 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ)) : Prop where
  sp : ∀ a ∈ 𝔫, IsMatrixMatrixEqZeroPred2 a
  diff : ∀ v ∈ S, ∀ v' ∈ S, IsAbsExistsPred380 v - IsAbsExistsPred380 v' ∈ submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ))
  least : ∀ 𝔪 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ),
    (∀ v ∈ S, ∀ v' ∈ S, IsAbsExistsPred380 v - IsAbsExistsPred380 v' ∈ submoduleDef_216 (𝔪 : Set (AbelianHeightsNs14 g ℚ))) → 𝔫 ≤ 𝔪
  normal : ∀ v ∈ S, PolynomialRingsNs74 (IsAbsExistsPred380 v) (submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ)))
  span : ∀ a ∈ 𝔫, IsMatrixSumExistsPred6 ℚ Γ a
def artinGaloisDef_26 {n : Type} [Fintype n] [DecidableEq n] [DecidableEq d] (c : (d → ℂ) → Matrix n n ℂ) (i : d)
    (w : d → ℂ) : Matrix n n ℂ := convexMeasureDef_96 ℂ c w (Pi.single i 1) * (c w)⁻¹
end
def norm_integral_eq_of_measurable_lem {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {b | ∀ a ∈ 𝔥, b * a - a * b ∈ 𝔥}
def IsAbelianHeightsExistsPred94 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) (T : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ (V : Submodule ℂ (Matrix n n ℂ)) (b : Matrix n n ℂ), (∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) →
    (∀ a ∈ 𝔥, a * b - b * a ∈ V) → T b - b ∈ V
def AbelianHeightsNs252 {n : Type} [Fintype n] [DecidableEq n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {c | c.det ≠ 0 ∧ IsAbelianHeightsExistsPred94 𝔥 fun b => c * b * c⁻¹}

def IsFinrankCardEventuallyPred {ι : Type} (α : ℂ → complexAnalyticDef_90 g) (y : ℂ → ι → ℂ) : Prop :=
  ∃ 𝔫 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ), (∀ a ∈ 𝔫, IsMatrixMatrixEqZeroPred2 a) ∧
    PolynomialRingsNs74 (IsAbsExistsPred380 (α 0)) (submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ))) ∧
    (∀ᶠ u in 𝓝 (0 : ℂ), IsAbsExistsPred380 (α u) - IsAbsExistsPred380 (α 0) ∈ submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ))) ∧
    ∃ s : Finset (complexAnalyticDef_106 g ⊕ ι), IsMvpolyPolyEventuallyPred6 0 (fun u (i : s) => Sum.elim (α u) (y u) i.1) ∧
      Module.finrank ℝ ↥(submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ)) ⊓ pp (IsAbsExistsPred380 (α 0))) + 2 ≤ 2 * s.card

def IsMatrixLinearEventuallyPred34 : Prop :=
  ∀ (g : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 g m) (α : ℂ → complexAnalyticDef_90 g) (C : ComplexAnalyticNs122 U (α 0)), U.Ω ⊆ ArtinGaloisNs2080 g →
    AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) → IsFinrankCardEventuallyPred α (fun u p => U.x (α u) (C.f p))
def IsMatrixLinearNeZeroPred52 : Prop :=
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
    (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∀ (g' : ℕ) (X : ConvexMeasureNs2114 S Γ g'),
      ∃ 𝔫, PolynomialRingsPolyNs ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
end MatrixLinearNs2372.MatrixLinearNs1428
