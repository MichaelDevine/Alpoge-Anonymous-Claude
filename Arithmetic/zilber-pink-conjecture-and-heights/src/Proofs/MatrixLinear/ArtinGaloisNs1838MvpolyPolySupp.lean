import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs1734IdealExistsPred74
import Proofs.CoreArithmetic.CoreArithmeticNs3762CoreArithmeticNs3258

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 PolynomialRingsNs280
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ComplexAnalyticNs64 ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over IsDisjointExistsPred12)

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D 𝒞 p)
abbrev mvpolyPolySuppDef_14 := SchemesCurvesNs794 p e.W e.s.m
abbrev CoreArithmeticNs3552 (L : ℕ) := ComplexAnalyticNs64 e.w 𝒞 e.s L
abbrev ArtinGaloisNs1350 := CoreArithmeticNs1920 e.s.N e.W
def CoreArithmeticNs170 (D : PolynomialRingsNs280) (p : ℕ) (β : CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ d, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d β
def mvpolyPolyDef_574 {a b : Type} (g : Matrix a b e.W) : Matrix a b ℂ := g.map fun w => (e.ι w : ℂ)
def IsMeasurableAbsEqZeroPred2 : Set (CoreArithmeticNs1920 e.s.N e.W) := {t | t ∈ MatrixLinearNs1452.T e.H ⊤ ∧ t.map e.artinGaloisDef_1360 = t}
def zmodDef_386 (N : ℕ) (τ : CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ h, CoreArithmeticNs3762.WittSubspaceNs24 e.w e.𝔱 3 h τ ∧ ArtinGaloisNs3002 D D (p ^ N) τ ∧
  h ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 e.𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ))) ∧ ∀ x, (∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0
structure SchemesCurvesNs856 (F : Matrix (Fin e.s.N) (Fin D.n) e.W) : Prop where
  fr : CoreArithmeticNs3762.Frame e.s D.y₀ (mvpolyPolyDef_574 e F) ∧ F.map e.artinGaloisDef_1360 = F ∧ ∀ a ∈ e.𝔱, MatrixLinearNs1452.SchemesCurvesNs156 e.H (mvpolyPolyDef_574 e F *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a))
  sec : ∃ S : Matrix (Fin D.n) (Fin e.s.N) e.W, F * S = 1 ∧ ∀ d α, ArtinGaloisNs3002 D D d α → Commute (coeff_deg_sum_mem_lem α) (mvpolyPolyDef_574 e (S * F))
  sum_eq_lem_2258 : ∀ L, ∀ a ∈ e.𝒜 L, ∀ x y E, a.ArtinGaloisNs2186 x y E → ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), E = g * mvpolyPolyDef_574 e F
  del : ArtinGaloisNs3002 D D p e.δ ∧ IsDisjointExistsPred12 e.w D e.δ
  ty1 : ∀ N τ, zmodDef_386 e N τ → IsDisjointExistsPred12 e.w D τ ∧ ∃ ν, ∃ t ∈ IsMeasurableAbsEqZeroPred2 e, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧
    (p : ℂ) ^ (2 * N) • (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem (τ * e.δ ^ N)) = mvpolyPolyDef_574 e (t * cont_eq_lem_108 p e.H e.μ N ν e.W * F)
  ty2 : ∀ (N : ℕ) ν, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) → ∃ τ, ∃ t ∈ IsMeasurableAbsEqZeroPred2 e, zmodDef_386 e N τ ∧
    (p : ℂ) ^ (2 * N) • (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem (τ * e.δ ^ N)) = mvpolyPolyDef_574 e (t * cont_eq_lem_108 p e.H e.μ N ν e.W * F)
def ArtinGaloisNs2632 (E₀ : ArtinGaloisNs1316 e) : Prop := (∃ F, ∃ t ∈ MatrixLinearNs1452.T e.H (⊤ : Subring ℂ), SchemesCurvesNs856 e F ∧ E₀ = t * mvpolyPolyDef_574 e F) ∧ ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M),
  ∀ β ξ E, CoreArithmeticNs170 D p β → a.ArtinGaloisNs2186 ξ (mvpoly_poly_eq_lem_4 β D.y₀) E → ∃ x, ∃ ε : ArtinGaloisNs1350 e, ξ = e.ι.comp x ∧ MatrixLinearNs34 e.H.L ε ∧ CoreArithmeticNs3732 e.H e.μ ε ∧ mvpolyPolyDef_574 e ε * E * coeff_deg_sum_mem_lem β = E₀ ∧
    ∀ G, MatrixLinearNs1196 e a e.artinGaloisDef_1360 x G → ConvexMeasureCellNs6 e.artinGaloisDef_1360 G (coeffDef_30 p e.H e.μ e.W) ε
def MatrixLinearNs1250 (θ : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (E : ArtinGaloisNs1316 e) (l : Fin e.s.N → e.W) : Prop := CoreArithmeticNs170 D p θ ∧ mvpoly_poly_eq_lem_4 θ y = y ∧ CoreArithmeticNs3762.Frame e.s y E ∧
  E * coeff_deg_sum_mem_lem θ = mvpolyPolyDef_574 e (diagonal l) * E ∧ (∀ i j, e.H.wt i ≠ e.H.wt j → IsUnit (l i - l j)) ∧ (∀ i, e.H.wt i = 0 → l i = 1) ∧
  ∀ i, ∃ j, e.artinGaloisDef_1360 (l i) = l j ∧ e.s.w i = e.s.w j
variable {e} {L L' : ℕ} (a : CoreArithmeticNs3552 e L) (N : ℕ) (a' : CoreArithmeticNs3552 e L) (κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (U : mvpolyPolySuppDef_14 e)
def CoreArithmeticNs1070 (x : a.R →+* U.S) : Prop := (∀ i, x (a.t i) = U.t i) ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E, a.ArtinGaloisNs2186 (z.comp x) y E
def CoreArithmeticNs2402 {A : Type} [CommRing A] (b : CoreArithmeticNs3552 e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : CoreArithmeticNs1920 e.s.N A) : Prop :=
  ∀ φ φ' d, IsSumEqPred30 e.H (e.complex_analytic_eq_lem_4 a φ) (e.complex_analytic_eq_lem_4 b φ') d x x' Γ
def CoreArithmeticNs782 {A : Type} [CommRing A] (b : CoreArithmeticNs3552 e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : CoreArithmeticNs1920 e.s.N A) : Prop :=
  ∀ (B : Type) [CommRing B] φ (z : A →+* B) G G', MatrixLinearNs1720 p B → Lift p φ → MatrixLinearNs1196 e a φ (z.comp x) G → MatrixLinearNs1196 e b φ (z.comp x') G' →
    ConvexMeasureCellNs6 φ G G' (Γ.map z)
structure CoreArithmeticNs1898 (x : a.R →+* U.S) (x' : a'.R →+* U.S) (Γ : CoreArithmeticNs1920 e.s.N U.S) : Prop where
  nb : CoreArithmeticNs1070 a U x ∧ ∀ φ, CoreArithmeticNs3762.Lift a φ → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a φ).map x))
  deriv_norm_integral_le_lem_2 : U.CoreArithmeticNs3878 {z | ∃ α y, AbsVariant e N α y ∧ CoreArithmeticNs1322 e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}
  fl : CoreArithmeticNs2402 a a' x x' Γ
def MatrixLinearNs948 (b : CoreArithmeticNs3552 e L') (β : CoreArithmeticNs1920 D.n ℚ) (x : a.R →+* U.S) (x' : b.R →+* U.S) (c : CoreArithmeticNs1920 e.s.N U.S) : Prop := MatrixLinearNs34 e.H.L c ∧ CoreArithmeticNs3732 e.H e.μ c ∧
  CoreArithmeticNs2402 a b x x' c ∧ CoreArithmeticNs782 a b x x' c ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E E', a.ArtinGaloisNs2186 (z.comp x) y E ∧
    b.ArtinGaloisNs2186 (z.comp x') (mvpoly_poly_eq_lem_4 β y) E' ∧ E' * coeff_deg_sum_mem_lem β = (c.map fun f => (z f : ℂ)) * E
variable (e) in
def ArtinGaloisNs636 (α : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := CoreArithmeticNs3762.Eqv p 3 α 1 ∧ ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ a' ∈ e.𝒜 (3 * M), ∃ U x x' Γ,
  CoreArithmeticNs1898 a N a' (matrix_linear_prop_lem_860 p α) U x x' Γ ∧ ∃ z ∈ U.CoreArithmeticStepNs2, CoreArithmeticNs1322 e N a a' (matrix_linear_prop_lem_860 p α) α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))
abbrev matrixLinearDef_1556 (φ : a.R →+* a.R) (k : ℕ) := PolynomialRingsNs1006 p e.H e.μ e.artinGaloisDef_1360 k (e.complex_analytic_eq_lem_4 a φ) U
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : matrixLinearDef_1556 a U φ k)
def IsAbsExistsPred258 (E₀ : ArtinGaloisNs1316 e) (g : CoreArithmeticNs1920 e.s.N e.W) : Set (U.S →+* e.W) := {z | z ∈ U.CoreArithmeticStepNs2 ∧ ∃ β E, ∃ ε : ArtinGaloisNs1350 e, CoreArithmeticNs170 D p β ∧
  a.ArtinGaloisNs2186 ((e.ι.comp z).comp I.x) (mvpoly_poly_eq_lem_4 β D.y₀) E ∧ mvpolyPolyDef_574 e ε * E * coeff_deg_sum_mem_lem β = E₀ ∧ LinearRecurrenceNatNs8 p k (I.e.map z) (g * ε)}
def towerBound (E₀ : ArtinGaloisNs1316 e) : Set (U.S →+* e.W) := {z | z ∈ U.CoreArithmeticStepNs2 ∧ ∀ f, (∀ z' ∈ IsAbsExistsPred258 I E₀ 1, (p : e.W) ∣ z' f) → (p : e.W) ∣ z f}
def PolynomialRingsNs1658 (n : CoreArithmeticNs1920 e.s.N e.W) (V : mvpolyPolySuppDef_14 e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (g : CoreArithmeticNs1920 e.s.N V.S) : Prop := a' ∈ e.𝒜 L ∧ κ ∈ matrix_linear_exists_lem_1216 D p 3 ∧
  MatrixLinearNs2814 U V π ∧ MatrixLinearNs34 e.H.L g ∧ CoreArithmeticNs1898 a N a' κ V (π.comp I.x) x' (g * n.map V.j * I.e.map π)
variable (e)
def IsPrimePrimeLtPred (Q : ∀ {L : ℕ}, CoreArithmeticNs3552 e L → Prop) : Prop := ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), Q a
def IsMatrixLinearEqPred1472 (k : ℕ) (Q : ∀ {L : ℕ} {a : CoreArithmeticNs3552 e L} {U : mvpolyPolySuppDef_14 e} {φ : a.R →+* a.R}, matrixLinearDef_1556 a U φ k → Prop) : Prop :=
  IsPrimePrimeLtPred e fun a => ∀ U φ (I : matrixLinearDef_1556 a U φ k), CoreArithmeticNs3762.Lift a φ → CoreArithmeticNs1070 a U I.x → Q I
def CoreArithmeticNs1650 (k : ℕ) (E₀ : ArtinGaloisNs1316 e) : Set (CoreArithmeticNs1920 e.s.N e.W) := {g | g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360 ∧ IsMatrixLinearEqPred1472 e k fun I => IsAbsExistsPred258 I E₀ g ⊆ towerBound I E₀}

def IsMatrixLinearEqPred1518 : Prop := IsPrimePrimeExistsPred fun {D _ _ _} e _ => CoreArithmeticNs3762.IsCoprimeSumExistsPred e.𝒜 e.r 3 D.y₀ e.𝔱
def IsMatrixLinearEqPred2020 : Prop := IsPrimePrimeExistsPred fun e _ => CoreArithmeticNs3762.IsCoreArithmeticExistsPred236 e.𝒜
def ConvexMeasureNs918 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsPrimePrimeLtPred e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), MatrixLinearNs1720 p A → (polynomial_rings_eq_lem_4420 p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, CoreArithmeticNs1070 a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A → CoreArithmeticInjNs2 e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, CoreArithmeticNs1070 a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (polynomial_rings_eq_lem_4420 p A) A → (polynomial_rings_eq_lem_4420 p A).IsPrime →
      CoreArithmeticInjNs2 e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ CoreArithmeticNs3762.IsFinrankEqZeroPred D.y₀ e.𝔱 T → ∀ z ∈ U.CoreArithmeticStepNs2, ∀ y ∈ D.submoduleAbsDef T D.y₀, ∀ E f, a.ArtinGaloisNs2186 ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, CoreArithmeticNs3762.CoreArithmeticNs3258 D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.ArtinGaloisNs2186 (z'.comp x) (mvpoly_poly_eq_lem_4 α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, CoreArithmeticNs3762.Lift a φ → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : mvpolyPolySuppDef_14 e) (I : matrixLinearDef_1556 a J φ k), ∃ π, IsMatrixInjIffPred I π x
def IsSubmoduleAbsProdEventuallyPred : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsPrimePrimeLtPred e fun a => IsPrimePrimeLtPred e fun b => (∀ η g β U x, CoreArithmeticNs170 D p β → Over a b η g β → CoreArithmeticNs1070 a U x →
    SchemesCurvesNs418 p η ∧ MatrixLinearNs948 a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : mvpolyPolySuppDef_14 e) x x' y E E', ∀ z ∈ U.CoreArithmeticStepNs2, ∀ z' ∈ V.CoreArithmeticStepNs2, CoreArithmeticNs170 D p β → CoreArithmeticNs1070 a U x → CoreArithmeticNs1070 b V x' →
  a.ArtinGaloisNs2186 ((e.ι.comp z).comp x) y E → b.ArtinGaloisNs2186 ((e.ι.comp z').comp x') (mvpoly_poly_eq_lem_4 β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : mvpolyPolySuppDef_14 e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.CoreArithmeticStepNs2, Over c a η g 1 ∧ Over c b η' g' β ∧ MatrixLinearNs2814 U T π ∧
      T.AbelianHeightsNs490 ∧ ρ.comp V.j = T.j ∧ SchemesCurvesNs418 p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ SchemesCurvesNs418 p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.ArtinGaloisNs2186 ((e.ι.comp w).comp x₁) y E₁
def IsMatrixLinearExistsPred500 : Prop := IsPrimePrimeExistsPred fun {D 𝒞 _ _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ val_fld_48 Γ, (MatrixLinearNs4 e N a a' κ e.ι ξ val_fld_48 Γ → ∃ α y, CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', IsDisjointExistsPred12 e.w D α →
    CoreArithmeticNs1322 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ val_fld_48 Γ f = 0) →
      ∃ α y, IsDisjointExistsPred12 e.w D α ∧ CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, MatrixLinearNs4 e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), CoreArithmeticNs3762.SchemesCurvesNs6 a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def IsPolyExistsPred36 : Prop := IsPrimePrimeExistsPred fun e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* CoreArithmeticNs1734.MatrixLinearNs1250 e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → CoreArithmeticNs3732 e.H e.μ Γ → CoreArithmeticNs2402 a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  CoreArithmeticNs1322 e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0

def IsConvexMeasureIffPred6 : Prop := IsPrimePrimeExistsPred fun e _ => ∃ F, SchemesCurvesNs856 e F
def IsMatrixLinearExistsPred372 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ F, SchemesCurvesNs856 e F → (∀ k, ∀ t ∈ IsMeasurableAbsEqZeroPred2 e, ∃ θ, ∃ t' ∈ IsMeasurableAbsEqZeroPred2 e, CoreArithmeticNs170 D p θ ∧ mvpoly_poly_eq_lem_4 θ D.y₀ = D.y₀ ∧
  mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem θ = mvpolyPolyDef_574 e (t' * F) ∧ LinearRecurrenceNatNs8 p k t' t) ∧ ∃ θ l, MatrixLinearNs1250 e θ D.y₀ (mvpolyPolyDef_574 e F) l ∧ ∀ i, e.artinGaloisDef_1360 (l i) = l i
def normSumDef_14 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ F, SchemesCurvesNs856 e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : ArtinGaloisNs1350 e, ∃ y ∈ D.submoduleAbsDef T D.y₀,
  ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), CoreArithmeticNs3762.IsFinrankEqZeroPred D.y₀ e.𝔱 T ∧ MatrixLinearNs1762 e.H π i ∧ MatrixLinearNs1250 e θ' y (g * mvpolyPolyDef_574 e F) l ∧
    (∃ j, MatrixLinearNs1762 e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), IsMvpolyPolyTotDegEqZeroPred2 e.H π i ν → e.artinGaloisDef_1360 u = u → ∃ θ, ∃ t ∈ IsMeasurableAbsEqZeroPred2 e, CoreArithmeticNs170 D p θ ∧
      mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem θ = mvpolyPolyDef_574 e (t * F) ∧ LinearRecurrenceNatNs8 p 1 t (e.H.tensorPower ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.submoduleAbsDef T D.y₀, mvpoly_poly_eq_lem_4 θ x = x) ∧
      ∀ α, CoreArithmeticNs3762.CoreArithmeticNs3258 D e.r 3 T α → Commute α θ
def IsMatrixLinearExistsPred486 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => IsPrimePrimeLtPred e fun a => ∀ θ y (E : ArtinGaloisNs1316 e) l ξ, ∀ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), a.ArtinGaloisNs2186 ξ y E → MatrixLinearNs1250 e θ y (g * E) l →
  ∃ x, ∃ ε : ArtinGaloisNs1350 e, ∃ t ∈ MatrixLinearNs1452.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ IsSchemesCurvesMemPred4 e.H ε ∧ CoreArithmeticNs3732 e.H e.μ ε ∧ mvpolyPolyDef_574 e ε = t * g ∧ ∀ G, MatrixLinearNs1196 e a e.artinGaloisDef_1360 x G →
    ∃ u : ArtinGaloisNs1350 e, IsArtinGaloisNeZeroPred6 e.H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) u ∧ ConvexMeasureCellNs6 e.artinGaloisDef_1360 G (coeffDef_30 p e.H e.μ e.W * u) ε ∧ diagonal (e.artinGaloisDef_1360 ∘ l) * u = u * diagonal l
def IsLogSumNeZeroPred6 : Prop := IsPrimePrimeExistsPred fun e _ => ∃ E₀, ArtinGaloisNs2632 e E₀
def IsMatrixLinearMemPred76 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ k E₀, ArtinGaloisNs2632 e E₀ → (∀ g ∈ CoreArithmeticNs1650 e k E₀, ∀ g' ∈ CoreArithmeticNs1650 e k E₀, g * g' ∈ CoreArithmeticNs1650 e k E₀) ∧
  (∀ g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, LinearRecurrenceNatNs8 p k g 1 ∨ g ∈ MatrixLinearNs1452.T e.H ⊤ → g ∈ CoreArithmeticNs1650 e k E₀) ∧ IsMatrixLinearEqPred1472 e k fun {_ a _ _} I => ∀ z ∈ towerBound I E₀, ∀ θ y E (c : ArtinGaloisNs1350 e),
    ∀ g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, CoreArithmeticNs170 D p θ → mvpoly_poly_eq_lem_4 θ y = y → a.ArtinGaloisNs2186 ((e.ι.comp z).comp I.x) y E → E * coeff_deg_sum_mem_lem θ = mvpolyPolyDef_574 e c * E →
      LinearRecurrenceNatNs8 p k (g * I.e.map z * c) (I.e.map z) → g ∈ CoreArithmeticNs1650 e k E₀
def IsMatrixLinearExistsPred594 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => ∀ k E₀, 0 < k → ArtinGaloisNs2632 e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ CoreArithmeticNs1650 e k E₀, ∃ π : ArtinGaloisNs1350 e,
  MatrixLinearNs1762 e.H π i ∧ (∀ ν (u : e.Wˣ), IsMvpolyPolyTotDegEqZeroPred2 e.H π i ν → e.artinGaloisDef_1360 u = u → LinearRecurrenceNatNs8 p 1 (h * e.H.tensorPower ν u) (e.H.tensorPower ν u * h)) ∧ ∃ (x : e.W) (v : IsPolynomialRingsEqPred490 e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def IsMatrixLinearMemPred16 : Prop := IsPrimePrimeExistsPred fun e _ => ∀ k E₀, ArtinGaloisNs2632 e E₀ → IsMatrixLinearEqPred1472 e k fun {_ _ U _} I => ∀ g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, U.CoreArithmeticNs3878 (IsAbsExistsPred258 I E₀ g)

def IsMatrixLinearExistsPred380 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, CoreArithmeticNs1898 a N a' κ U x x' Γ →
  ArtinGaloisNs2456 e N a a' κ U.j x x' Γ ∧ CoreArithmeticNs3732 e.H e.μ Γ ∧ CoreArithmeticNs782 a a' x x' Γ ∧
  (∀ φ, CoreArithmeticNs3762.Lift a' φ → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, IsDisjointExistsPred12 e.w D α ∧ CoreArithmeticNs1322 e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, MatrixLinearNs2814 U V π → CoreArithmeticNs1898 a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A → ζ.comp η = z.comp x' → ∃ (V : mvpolyPolySuppDef_14 e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      MatrixLinearNs2814 U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ CoreArithmeticNs1898 a N b (matrix_linear_prop_lem_860 p (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def PolynomialRingsNs1888 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => ∀ N, IsMatrixLinearEqPred1472 e (4 * N + 1) fun {_ _ U _} I => U.AbelianHeightsNs490 → ∀ n ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N,
  ∃ a' κ V π x' g, PolynomialRingsNs1658 N a' κ I n V π x' g ∧ V.AbelianHeightsNs490
def IsSumLtPred2 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ N α y β β' α', ArtinGaloisNs636 e N α y → CoreArithmeticNs170 D p β → CoreArithmeticNs170 D p β' → α' * β = β' * α →
  ArtinGaloisNs3002 D D (p ^ (2 * N)) α' → IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ val_fld_48 E E', a.ArtinGaloisNs2186 ξ (mvpoly_poly_eq_lem_4 β y) E → a'.ArtinGaloisNs2186 val_fld_48 (mvpoly_poly_eq_lem_4 α' (mvpoly_poly_eq_lem_4 β y)) E' →
    ∃ U x x' Γ, CoreArithmeticNs1898 a N a' (matrix_linear_prop_lem_860 p α') U x x' Γ ∧ ∃ z ∈ U.CoreArithmeticStepNs2, ξ = (e.ι.comp z).comp x ∧ val_fld_48 = (e.ι.comp z).comp x' ∧
      CoreArithmeticNs1322 e N a a' (matrix_linear_prop_lem_860 p α') α' (mvpoly_poly_eq_lem_4 β y) ξ val_fld_48 (Γ.map (e.ι.comp z))
def IsFinrankEqPred26 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ N α, ArtinGaloisNs636 e N α D.y₀ → IsDisjointExistsPred12 e.w D α ∧ ArtinGaloisNs3002 D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ ArtinGaloisNs3002 D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def IsMatrixLinearNeZeroPred4 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ N β, CoreArithmeticNs170 D p β → (∀ α, AbsVariant e N α (mvpoly_poly_eq_lem_4 β D.y₀) → ArtinGaloisNs3002 D D (p ^ (2 * N)) α → CoreArithmeticNs3762.Eqv p 3 α 1 →
    ArtinGaloisNs636 e N α (mvpoly_poly_eq_lem_4 β D.y₀)) ∧ ∀ α α', ArtinGaloisNs636 e N α (mvpoly_poly_eq_lem_4 β D.y₀) → ArtinGaloisNs636 e N α' (mvpoly_poly_eq_lem_4 β D.y₀) → IsPrimePrimeLtPred e fun b => IsPrimePrimeLtPred e fun b' => ∀ ξ val_fld_48 (E E' : ArtinGaloisNs1316 e)
      (g : CoreArithmeticNs1920 e.s.N e.w.V), b.ArtinGaloisNs2186 ξ (mvpoly_poly_eq_lem_4 α (mvpoly_poly_eq_lem_4 β D.y₀)) E → b'.ArtinGaloisNs2186 val_fld_48 (mvpoly_poly_eq_lem_4 α' (mvpoly_poly_eq_lem_4 β D.y₀)) E' → IsUnit g →
      E' * coeff_deg_sum_mem_lem α' = g.map e.w.V.subtype * E * coeff_deg_sum_mem_lem α → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α' = CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 * α
def MatrixLinearNs310 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ matrix_linear_exists_lem_1216 D p 3, ∀ κ₂ ∈ matrix_linear_exists_lem_1216 D p 3,
  ∀ (U : mvpolyPolySuppDef_14 e) x x₁ x₂ (Γ g : CoreArithmeticNs1920 e.s.N U.S), IsUnit g → CoreArithmeticNs1898 a N a₁ κ₁ U x x₁ Γ → CoreArithmeticNs1898 a N a₂ κ₂ U x x₂ (g * Γ) →
    ArtinGaloisNs2456 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def IsPolyCoeffNatDegNeZeroPred8 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), MatrixLinearNs1720 p A →
  ∀ κ ∈ matrix_linear_exists_lem_1216 D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', ArtinGaloisNs2456 e 0 a b κ j x x' g → CoreArithmeticNs3762.SchemesCurvesNs6 a i f → CoreArithmeticNs3762.SchemesCurvesNs6 b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, ArtinGaloisNs2456 e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ IsNormLePred52 L κ 1
def IsDetExistsPred26 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => ∀ N k, IsMatrixLinearEqPred1472 e k fun I => ∀ n a' κ V π x' g, PolynomialRingsNs1658 N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), MatrixLinearNs1720 p O → Function.Surjective ρ →
    RingHom.ker ρ = polynomial_rings_eq_lem_4420 p O → MatrixLinearNs1276 ρ (z.comp (π.comp I.x)) → ∃ (V' : mvpolyPolySuppDef_14 e) (z' : V'.S →+* O), ∃ b π' y g', MatrixLinearNs2814 V V' π' ∧
      PolynomialRingsNs1658 N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ MatrixLinearNs1276 ρ (z'.comp y)
def LinIndepAbsStruct : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => ∀ N, IsMatrixLinearEqPred1472 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, PolynomialRingsNs1658 N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def ClosedSubmoduleStruct : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ N, IsMatrixLinearEqPred1472 e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ matrix_linear_exists_lem_1216 D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, SchemesCurvesNs752 p φ φ (RingHom.id O) → ArtinGaloisNs2456 e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, ∃ (V : mvpolyPolySuppDef_14 e) (w : V.S →+* T), ∃ π y g, SchemesCurvesNs752 p φ ψ i ∧
      PolynomialRingsNs1658 N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
def IsMatrixLinearEqPred1542 : Prop := IsNcardAbsExistsPred22 → IsCoreArithmeticExistsPred112 → IsIdealPrimeExistsPred12 → IsInjMemPred2 → IsCoreArithmeticIffPred100 → IsFinrankExistsPred178 → IsCoreArithmeticEqZeroPred38 → IsIdealExistsPred70 → IsMatrixPrimeNormExistsPred4 → IsAbsSumLePred38 → IsMvpolyPolyDetExistsPred6 → IsPolyValExistsPred2 → SeparableStruct → IsSchemesCurvesExistsPred76 → IsArtinGaloisExistsPred476 → IsMvpolyPolyMemPred14 → IsSchemesCurvesEqPred224 → ConvexMeasureNs918 → IsMatrixLinearExistsPred500 →
  IsMatrixLinearExistsPred380 → MatrixLinearNs310 → IsPolyCoeffNatDegNeZeroPred8 → IsDetExistsPred26 → LinIndepAbsStruct → ClosedSubmoduleStruct → IsSubmoduleAbsExistsPred60
def IsMatrixLinearEqPred104 : Prop := IsNcardAbsExistsPred22 → SumStruct6 → IsMvpolyPolyDetExistsPred6 → IsAbsEventuallyPred4 → ConvexMeasureNs918 → IsSubmoduleAbsProdEventuallyPred → IsLogSumNeZeroPred6 → IsCoreArithmeticMemPred56

end PureShimura.ArtinGaloisNs1838
