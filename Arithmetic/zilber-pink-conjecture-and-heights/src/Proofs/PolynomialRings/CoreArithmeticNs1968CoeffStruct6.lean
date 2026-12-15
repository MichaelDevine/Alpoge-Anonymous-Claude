import Proofs.ArtinGalois.CoreArithmeticNs1734ComplexAnalyticNs18
import Proofs.PolynomialRings.ArtinGaloisNs2080MatrixLinearNs1698

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968
open Matrix PureShimura.CoreArithmeticNs1734 Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 PolynomialRingsNs232 CoreArithmeticNs28 val_iff_lem_8)

def CoeffStruct6 (φ : ℂ → ℂ) (S : PowerSeries ℂ) : Prop :=
  AnalyticAt ℂ φ 0 ∧ ∀ n, PowerSeries.coeff n S = iteratedDeriv n φ 0 / n.factorial
section
variable {D : PolynomialRingsNs280} (s : PolynomialRingsNs1658)
abbrev MatrixLinearNs718 (D : PolynomialRingsNs280) := Matrix (Fin s.s.N) (Fin D.n) ℂ
def PolynomialRingsNs8 (E : MatrixLinearNs718 s D) (Z : IsPolynomialRingsEqPred490 s.s.N ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := x ∈ D.X ∧ CoreArithmeticNs3762.Frame s.s x (ex s.H (-Z) * E)
def CoreArithmeticNs1946 (E : MatrixLinearNs718 s D) (Z : IsPolynomialRingsEqPred490 s.s.N ℂ) (w : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ad s.H.L ℂ Z ^ 3 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), PolynomialRingsNs8 s E (z • Z) (w z)
def CoreArithmeticNs2402 (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l) (E : MatrixLinearNs718 s D) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {x | ∃ Z, AbelianHeightsNs112 s.H s.μ Λ Z ∧ PolynomialRingsNs8 s E Z x}
def MatrixLinearNs556 (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l) (E : MatrixLinearNs718 s D) (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop :=
  ∀ Z w, AbelianHeightsNs112 s.H s.μ Λ Z → CoreArithmeticNs1946 s E Z w → ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S
def contDef_50 (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l) : Set (IsPolynomialRingsEqPred490 s.s.N ℂ) := {a | ∀ i, a i ≠ 0 → s.H.wt i ∈ Λ}
def IsPolynomialRingsEqPred386 (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l) (E : MatrixLinearNs718 s D) : Prop :=
  GeneralPosition D U t y ∧ PolynomialRingsNs8 s E 0 y ∧ E.mulVec '' convexMeasureDef_320 D U t y = contDef_50 s Λ
def matrixDef_2 (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l) : ℕ := Nat.card {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
end
def IsMatrixLinearPropPred20 (Q : ∀ (D : PolynomialRingsNs280) (s : PolynomialRingsNs1658), MatrixLinearNs718 s D → IsPolynomialRingsEqPred490 D.n ℝ → Prop) : Prop := ∀ D s E y, PolynomialRingsNs8 s E 0 y → Q D s E y
def IsPolynomialRingsExistsPred156 : Prop := IsMatrixLinearPropPred20 fun D s E y => (∀ x, PolynomialRingsNs8 s E 0 x → x = y) ∧ (∀ q, Lie.MatrixLinearNs34 s.H.L q → CoreArithmeticNs3732 s.H s.μ q → PolynomialRingsNs8 s (q * E) 0 y) ∧
  (∀ E', PolynomialRingsNs8 s E' 0 y → ∃ q, Lie.MatrixLinearNs34 s.H.L q ∧ CoreArithmeticNs3732 s.H s.μ q ∧ E' = q * E) ∧
  (∀ d α E', CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → E' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = E → PolynomialRingsNs8 s E' 0 (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y)) ∧ ∀ Z, ad s.H.L ℂ Z ^ 3 = 0 → (∃ w, CoreArithmeticNs1946 s E Z w) ∧
    ∀ w, CoreArithmeticNs1946 s E Z w → AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 ∧ (fun z => w z - y) =O[𝓝 0] fun z => z
def IsMvpolyPolyIffPred2 : Prop := IsMatrixLinearPropPred20 fun D s E _ => ∀ V y₁, D.ArtinGaloisNs1668 V y₁ → ∃ T : Set (MvPolynomial (Fin s.s.N) ℂ), ∀ Z x,
  AbelianHeightsNs112 s.H s.μ ⊤ Z → PolynomialRingsNs8 s E Z x → (x ∈ D.submoduleAbsDef V y₁ ↔ ∀ P ∈ T, MvPolynomial.eval Z P = 0)
def IsPolyExistsPred36 : Prop := IsMatrixLinearPropPred20 fun D s E _ => ∀ Λ M U y₀, D.ArtinGaloisNs1668 U y₀ → MatrixLinearNs556 s Λ E (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y₀)) →
  ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, CoreArithmeticNs2402 s Λ E ⊆ arithmeticAction γ '' D.submoduleAbsDef U y₀
def IsPolynomialRingsMemPred16 : Prop := IsMatrixLinearPropPred20 fun _ s E _ => ∀ Λ, ∀ q ∈ MatrixLinearNs1452.G s.H Λ ⊤, CoreArithmeticNs3732 s.H s.μ q → MatrixLinearNs556 s Λ (q * E) (CoreArithmeticNs2402 s Λ E)
def IsPolynomialRingsEventuallyPred30 : Prop := ∀ (D : PolynomialRingsNs280) s U t y Λ (E : MatrixLinearNs718 s D), IsPolynomialRingsEqPred386 s U t y Λ E → CoreArithmeticNs2402 s Λ E ⊆ D.submoduleAbsDef U y ∧ matrixDef_2 s Λ = D.finrankDef_12 U y ∧
  ∀ᶠ x in 𝓝[D.submoduleAbsDef U y] y, x ∈ CoreArithmeticNs2402 s Λ E

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ}
def matrix_linear_le_lem_4 (C : D.LinearRecurrenceNs6) (v : ArtinGaloisNs2550 p) (κ : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := v.ν (f y) / val_iff_lem_8 C v y ^ κ
def CoreArithmeticNs1650 (D : PolynomialRingsNs280) {p : ℕ} (j M : ℕ) (k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : Set (CoreArithmeticNs1920 D.n ℚ) := {α | CoreArithmeticNs3762.ArtinGaloisNs3002 D D (p ^ j) α ∧ IsNormLePred52 M (matrix_linear_prop_lem_860 p α) k}
def IsMvpolyPolyFinrankExistsPred30 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) p (v : ArtinGaloisNs2550 p) k M, AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k → 0 < M → 3 ∣ M →
  (∀ κ f, (PolynomialRingsNs232 C v M κ f → D.ArtinGaloisNs1316 M (k * κ) f) ∧ (D.ArtinGaloisNs1316 M (k * κ) f → ∃ a : ℂ, a ≠ 0 ∧ PolynomialRingsNs232 C v M κ (a • f))) ∧
  (∀ y ∈ D.X, ∃ (κ : ℕ) (g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), g y ≠ 0 ∧ ∀ a, PolynomialRingsNs232 C v M κ fun x => g x * C.θ M x a) ∧
  (∀ S, MatrixLinearNs806.ConvexMeasureGenNs D M S → ∀ y ∈ D.X, y ∉ S → ∃ κ f, PolynomialRingsNs232 C v M κ f ∧ f y ≠ 0 ∧ ∀ x ∈ S, f x = 0) ∧
  ∀ (w : CoreArithmeticNs3762.CoreArithmeticNs226 p) κ f i, (∀ x, x ∈ w.V ↔ v.ν x ≤ 1) → PolynomialRingsNs232 C v M κ f → CoreArithmeticNs3762.AbelianHeightsNs314 w C M i fun x => f x / C.θ 3 x i ^ κ
def IsMvpolyPolyDerivExistsPred : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) k M κ f i, Top.IsMvpolyPolyMvpolyExistsPred18 D → AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k → 0 < M → 3 ∣ M → D.ArtinGaloisNs1316 M (k * κ) f →
  ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → ∃ (n : ℕ) (g : Bool → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ x ∈ D.X, f x * C.θ 3 x i ^ n = g true x - g false x) ∧
    ∀ b, D.ArtinGaloisNs1316 M (k * (κ + n)) (g b) ∧ ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ),
      (∀ x ∈ D.X, C.θ 3 x i ≠ 0 → P.eval₂ (MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i x)) (g b x / C.θ 3 x i ^ (κ + n)) = 0) ∧
      P.derivative.eval₂ (MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i y)) (g b y / C.θ 3 y i ^ (κ + n)) ≠ 0
def IsCoprimeCardExistsPred : Prop := ∀ (D : PolynomialRingsNs280) (d M : ℕ), 0 < M → (∃ T : Finset (CoreArithmeticNs1920 D.n ℚ), ∀ α, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → ∃ β ∈ T, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M,
    α = submoduleDef_162 γ * β) ∧ ∀ (p j : ℕ) (k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)), M.Coprime p → ∃ T : Finset (CoreArithmeticNs1920 D.n ℚ), T.card ≤ p ^ (2 * j * D.n ^ 2) ∧
    ↑T ⊆ CoreArithmeticNs1650 D j M k ∧ ∀ α ∈ CoreArithmeticNs1650 D j M k, ∃! β, β ∈ T ∧ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α = submoduleDef_162 γ * β
def IsArtinGaloisExistsPred568 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (p : ℕ) [Fact p.Prime] (v : ArtinGaloisNs2550 p) j a M κ f (k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)), ConvexMeasureSitesNs p M → CoreArithmeticNs2000 C v j a →
  PolynomialRingsNs232 C v M κ f → (CoreArithmeticNs1650 D j M k).Nonempty →
  ∃ (n : ℕ) (Ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < n ∧ n ≤ p ^ (2 * j * D.n ^ 2) ∧ PolynomialRingsNs232 C v M (n * κ) Ψ ∧ ∀ y ∈ D.X,
    (∀ β ∈ CoreArithmeticNs1650 D j M k, matrix_linear_le_lem_4 C v (n * κ) Ψ y ≤ matrix_linear_le_lem_4 C v κ f (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β y) ∧ ∀ m, CoreArithmeticNs28 D f (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β y) m → CoreArithmeticNs28 D Ψ y m) ∧
    ∃ β ∈ CoreArithmeticNs1650 D j M k, matrix_linear_le_lem_4 C v κ f (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β y) ^ n ≤ p ^ ((a + 1) * κ * n) * matrix_linear_le_lem_4 C v (n * κ) Ψ y
def IsPolynomialRingsEqPred1678 : Prop := IsMvpolyPolyFinrankExistsPred30 → IsCoprimeCardExistsPred → IsConvexMeasureEventuallyPred14

def CoreArithmeticOneNs (s : PolynomialRingsNs1658) {m : ℕ} {R A : Type} [CommRing R] [CommRing A] (t : Fin m → R) (B : Fin m → IsPolynomialRingsEqPred490 s.s.N R)
    (ψ : R →+* PowerSeries A) (Z : IsPolynomialRingsEqPred490 s.s.N A) : Prop := ∃ Y : CoreArithmeticNs1920 s.s.N (PowerSeries A),
  Y.map PowerSeries.constantCoeff = 1 ∧ CoreArithmeticNs3732 s.H s.μ (Y * ex s.H fun i => .X * .C (Z i)) ∧
    Y.map PowerSeries.derivativeFun = ad s.H.L _ (∑ j, (ψ (t j)).derivativeFun • fun c => ψ (B j c)) * Y
def IsPolynomialRingsEqPred1606 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (s : PolynomialRingsNs1658) K N (g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N) (ψ ψ' : g.R →+* PowerSeries ℂ) Z,
  (∀ r, (ψ r).constantCoeff = (ψ' r).constantCoeff) → (∀ a, ψ (g.o a) = ψ' (g.o a)) → CoreArithmeticOneNs s g.t g.A ψ Z → CoreArithmeticOneNs s g.t g.A ψ' Z → ψ = ψ'
def IsPolynomialRingsExistsPred318 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (s : PolynomialRingsNs1658) K N (g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N) x y E Z w, g.ArtinGaloisNs2186 x y E → CoreArithmeticNs1946 s E Z w →
  ∃ ψ : g.R →+* PowerSeries ℂ, (∀ r, (ψ r).constantCoeff = x r) ∧ (∀ a, ψ (g.o a) = .C (x (g.o a))) ∧ CoreArithmeticOneNs s g.t g.A ψ Z ∧
    ∀ j, CoeffStruct6 (fun z => MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) g.i (w z) j) (ψ (g.f j))
def IsIdealExistsPred62 : Prop := IsMatrixLinearPropPred30 fun {p} e _ => ∀ (R : Type) [CommRing R] (a : CoreArithmeticNs812 e.s.N e.s.m R) (x : R →+* e.w.V) (Z : IsPolynomialRingsEqPred490 e.s.N e.w.V),
  a.ConvexMeasureSitesNs2 p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ CoreArithmeticOneNs e.toPolynomialRingsNs1658 a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, SchemesCurvesNs588 e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      CoreArithmeticNs3732 e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
def IsPolynomialRingsExistsPred68 : Prop := ∀ p (e : Loc p) (m : ℕ), (∀ τ : Fin m → e.w.V, (∀ i, e.v.ν (τ i).1 < 1) →
    ∃! ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ∀ i, ev (.X i) = τ i) ∧
  (∀ h_step_hyp_7790 : MvPowerSeries (Fin m) e.W →+* e.w.V, (∀ x, h_step_hyp_7790 (.C x) = e.ι x) →
    ∃ ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ev.toRingHom.comp (MvPowerSeries.map e.ι) = h_step_hyp_7790) ∧
  ∀ (G : MvPowerSeries (Fin m) e.w.V) (ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V) (A ρ : ℝ) (B : ℕ), 0 < B →
    (p : ℝ)⁻¹ ^ B ≤ ρ → ρ < 1 → (∀ i, e.v.ν (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (.X i) - ev (.X i)).1 ≤ ρ) → (∀ h_step_hyp_62994 : _ →ₐ[e.w.V] e.w.V,
      (∀ i, e.v.ν (h_step_hyp_62994 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → e.v.ν (h_step_hyp_62994 G).1 ≤ p ^ (-A)) → e.v.ν (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 G).1 ≤ ρ ^ (A / B)

variable [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
def CoreArithmeticNs3162 (M : ℕ) (k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (P : ArtinGaloisNs1088 e) (y : IsPolynomialRingsEqPred490 D.n ℝ) (E : ArtinGaloisNs1316 e) : Prop :=
  k ∈ matrix_linear_exists_lem_1216 D p 3 ∧ ∃ a ∈ matrix_linear_exists_lem_1216 D p M, CoreArithmeticNs1734.Eq P ⟨y, a * k, E⟩
def SchemesCurvesNs922 (P : ArtinGaloisNs1088 e) (h : CoreArithmeticNs1920 e.s.N ℂ) : Prop := IsUnit h ∧ ∃ c x, ∃ k : CoreArithmeticNs1920 e.s.N e.w.V, Lie.MatrixLinearNs34 e.H.L k ∧ CoreArithmeticNs3732 e.H e.μ k ∧
  ArtinGaloisNs1958 P c x (h * k.map e.w.V.subtype)
def MatrixLinearProductsNs (P : ArtinGaloisNs1088 e) (h : CoreArithmeticNs1920 e.s.N ℂ) (Z : IsPolynomialRingsEqPred490 e.s.N ℂ) (Q : ArtinGaloisNs1088 e) : Prop := ArtinGaloisNs2082 P Q ∧ PolynomialRingsNs8 e.toPolynomialRingsNs1658 (h⁻¹ * Q.E) Z Q.y
variable (e) in
def CoreArithmeticNs3798 (B : ℕ) (Z : IsPolynomialRingsEqPred490 e.s.N ℂ) : Prop := ad e.H.L ℂ Z ^ 3 = 0 ∧ ∀ i, e.v.ν (Z i) ≤ (p : ℝ)⁻¹ ^ B
def MatrixStruct18 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => (∀ P : ArtinGaloisNs1088 e, P.ConvexMeasureSitesNs2 → ∃ k y E, ∀ M, CoreArithmeticNs3162 M k P y E) ∧
  (∀ M k (P : ArtinGaloisNs1088 e) y E, ConvexMeasureSitesNs p M → CoreArithmeticNs3162 M k P y E →
    (∀ y' E', CoreArithmeticNs3162 M k P y' E' ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y ∧ E' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem (submoduleDef_162 γ) = E) ∧
    (∀ Q, PolynomialRingsNs6 P Q → Q.ConvexMeasureSitesNs2 → ∃ y' E', CoreArithmeticNs3162 M k Q y' E') ∧ ∀ j Q k' y' E', CombinatoricsGraphNs820 (p ^ j) P Q → CoreArithmeticNs3162 M k' Q y' E' →
      ∃ α ∈ CoreArithmeticNs1650 D j M (k' * k⁻¹), y' = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y ∧ E' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = E) ∧
  ∀ (P : ArtinGaloisNs1088 e) h, SchemesCurvesNs922 P h → (∀ M k y E, CoreArithmeticNs3162 M k P y E → PolynomialRingsNs8 e.toPolynomialRingsNs1658 (h⁻¹ * E) 0 y) ∧ ∀ Z, CoreArithmeticNs3798 e 1 Z →
    (∃ Q, MatrixLinearProductsNs P h Z Q) ∧ ∀ Q, MatrixLinearProductsNs P h Z Q → SchemesCurvesNs922 Q (h * ex e.H Z) ∧ ∀ Q', MatrixLinearProductsNs P h Z Q' → CoreArithmeticNs1734.Eq Q Q'
def IsMatrixLinearExistsPred626 : Prop := IsPrimePrimeExistsPred fun {_ C p _} e _ => ∀ M k (P : ArtinGaloisNs1088 e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), ConvexMeasureSitesNs p M →
  ArtinGaloisNs1958 P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, CoreArithmeticNs3762.SchemesCurvesNs6 c i f₀ → ∀ κ f, PolynomialRingsNs232 C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, PolynomialRingsNs6 P Q →
      ArtinGaloisNs1958 Q c (ev.toRingHom.comp F) h' → CoreArithmeticNs3162 M k Q y E → CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def NcardNormAbsStruct : Prop := IsPrimePrimeExistsPred fun {_ C p _} e _ => ∀ M k (P : ArtinGaloisNs1088 e) h y E Z w, ConvexMeasureSitesNs p M → SchemesCurvesNs922 P h → CoreArithmeticNs3162 M k P y E → CoreArithmeticNs3798 e 1 Z →
  CoreArithmeticNs1946 e.toPolynomialRingsNs1658 (h⁻¹ * E) Z w → ∃ i, CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i y ∧ ∀ κ f, PolynomialRingsNs232 C e.v M κ f → ∃ S : PowerSeries e.w.V,
    CoeffStruct6 (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      MatrixLinearProductsNs P h ((ev .X).1 • Z) Q → CoreArithmeticNs3162 M k Q y' E' → CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def IsPolynomialRingsEqPred1170 : Prop := CoreArithmeticNs1734.IsArtinGaloisExistsPred504 → IsCoreArithmeticExistsPred52 → IsCoreArithmeticExistsPred112 → IsPolynomialRingsExistsPred156 → IsMvpolyPolyFinrankExistsPred30 → IsMvpolyPolyDerivExistsPred → IsPolynomialRingsEqPred1606 → IsPolynomialRingsExistsPred318 → IsIdealExistsPred62 → IsPolynomialRingsExistsPred68 → MatrixStruct18 → IsMatrixLinearExistsPred626 → NcardNormAbsStruct
def IsPolynomialRingsExistsPred316 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => ∀ Λ (P : ArtinGaloisNs1088 e) (Δ : ArtinGaloisNs88 Λ P), (SchemesCurvesNs922 P (e.C Δ.h) → ∃ ev, Δ.ArtinGaloisNs2186 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.ArtinGaloisNs2186 ρ U ev g → SchemesCurvesNs922 U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, CoreArithmeticNs3798 e 1 Z → MatrixLinearProductsNs U g Z Q → Z ∈ contDef_50 e.toPolynomialRingsNs1658 Λ →
    ∃ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g', Δ.ArtinGaloisNs2186 ρ Q matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g') ∧ ∀ (B : ℕ) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : _ →+* e.w.V), 0 < B → (∀ x, matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (.C x) = e.ι x) →
      (∀ i, e.v.ν (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', AbelianHeightsNs112 e.H e.μ Λ Z ∧ CoreArithmeticNs3798 e B Z ∧ MatrixLinearProductsNs U g Z Q ∧ Δ.ArtinGaloisNs2186 ρ Q matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g')
def IsPolynomialRingsLePred190 : Prop := IsPrimePrimeExistsPred fun {D C p _} e _ => ∀ M k Λ (P : ArtinGaloisNs1088 e) (Δ : ArtinGaloisNs88 Λ P) ρ U ev g y E U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E', ConvexMeasureSitesNs p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.ArtinGaloisNs2186 ρ U ev g → CoreArithmeticNs3162 M k U y E → Δ.ArtinGaloisNs2186 ρ U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' → CoreArithmeticNs3162 M k U' y' E' →
  (∀ S, MatrixLinearNs806.ConvexMeasureGenNs D M S → MatrixLinearNs556 e.toPolynomialRingsNs1658 Λ (g⁻¹ * E) S → MatrixLinearNs556 e.toPolynomialRingsNs1658 Λ (g'⁻¹ * E') S) ∧ ∀ κ f, PolynomialRingsNs232 C e.v M κ f →
    (∀ m, CoreArithmeticNs28 D f y m → matrix_linear_le_lem_4 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, AbelianHeightsNs112 e.H e.μ Λ Z → CoreArithmeticNs3798 e B Z →
      MatrixLinearProductsNs U g Z Q → CoreArithmeticNs3162 M k Q x F → matrix_linear_le_lem_4 C e.v κ f x ≤ p ^ (-A)) → matrix_linear_le_lem_4 C e.v κ f y' ≤ ρ ^ (A / B)
def IsPolynomialRingsEqPred482 : Prop := CoreArithmeticNs1734.IsArtinGaloisExistsPred504 → IsPolynomialRingsExistsPred156 → IsMvpolyPolyFinrankExistsPred30 → IsPolynomialRingsExistsPred68 → MatrixStruct18 → IsMatrixLinearExistsPred626 → NcardNormAbsStruct → IsPolynomialRingsExistsPred316 → IsPolynomialRingsLePred190
def IsPolynomialRingsExistsPred128 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : ArtinGaloisNs1088 e) h h' y E y' E' d α Z x F x' F', ConvexMeasureSitesNs p M → SchemesCurvesNs922 U h → SchemesCurvesNs922 U' h' →
  CoreArithmeticNs3162 M k U y E → CoreArithmeticNs3162 M k' U' y' E' → CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → y' = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y → E' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = E → CoreArithmeticNs3798 e 2 Z → CoreArithmeticNs3798 e 2 ((h'⁻¹ * h) *ᵥ Z) →
  MatrixLinearProductsNs U h Z Q → MatrixLinearProductsNs U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → CoreArithmeticNs3162 M k Q x F → CoreArithmeticNs3162 M k' Q' x' F' →
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, x' = arithmeticAction γ' (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α (arithmeticAction γ x))
def IsPolynomialRingsEqPred1476 : Prop := IsPolynomialRingsExistsPred156 → IsMvpolyPolyFinrankExistsPred30 → IsPolynomialRingsExistsPred68 → MatrixStruct18 → NcardNormAbsStruct → IsPolynomialRingsExistsPred128
def IsPolynomialRingsLePred188 : Prop := IsPrimePrimeExistsPred fun {D C p _} e c => ∀ M k k' Λ (P P' : ArtinGaloisNs1088 e) (Δ : ArtinGaloisNs88 Λ P) (Δ' : ArtinGaloisNs88 Λ P') (r j a : ℕ) A U U' A' h_eventually_hyp_180 h_sum_eventually_hyp h_step_hyp_25672
  h_step_hyp_13796 g₁ g₂ g₃ g₄ y E y' E', ConvexMeasureSitesNs p M → 0 < r → CoreArithmeticNs2000 C e.v j a → Δ.ArtinGaloisNs2186 (p ^ (-1 / r : ℝ)) A h_eventually_hyp_180 g₁ → Δ.ArtinGaloisNs2186 (p ^ (-1 / r : ℝ)) U h_sum_eventually_hyp g₂ →
  Δ'.ArtinGaloisNs2186 (p ^ (-1 / r : ℝ)) U' h_step_hyp_25672 g₃ → Δ'.ArtinGaloisNs2186 (p ^ (-1 / r : ℝ)) A' h_step_hyp_13796 g₄ → CombinatoricsGraphNs820 (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → CoreArithmeticNs3162 M k A y E → CoreArithmeticNs3162 M k' A' y' E' → ∀ κ f m, PolynomialRingsNs232 C e.v M κ f → CoreArithmeticNs28 D f y m →
    ∃ β ∈ CoreArithmeticNs1650 D j M (k * k'⁻¹), matrix_linear_le_lem_4 C e.v κ f (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def IsPolynomialRingsEqPred1076 : Prop := CoreArithmeticNs1734.IsArtinGaloisExistsPred504 → IsPolynomialRingsExistsPred156 → IsArtinGaloisExistsPred568 → MatrixStruct18 → IsPolynomialRingsExistsPred316 → IsPolynomialRingsLePred190 → IsPolynomialRingsExistsPred128 → IsPolynomialRingsLePred188
def IsPrimeExistsPred170 : Prop := ∀ (D : PolynomialRingsNs280) (p : ℕ) [Fact p.Prime] U t y j z, ∀ k ∈ matrix_linear_exists_lem_1216 D p 3, 3 < p → GeneralPosition D U t y →
  (∀ M, ConvexMeasureSitesNs p M → ∃ x ∈ D.submoduleAbsDef U y, ∃ β ∈ CoreArithmeticNs1650 D j M k, z = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β x) →
  ∃ x ∈ D.submoduleAbsDef U y, ∃ (w : ℕ → matrixLinearDef_768 D.n), ∃ β₀ ∈ CoreArithmeticNs1650 D j 3 k, z = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β₀ x ∧ MatrixLinearNs2860 (fun M => (w M).1) (k⁻¹ * matrix_linear_prop_lem_860 p β₀) ∧
    ∀ M, ConvexMeasureSitesNs p M → (w M ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ U) ∧
      ∃ β ∈ CoreArithmeticNs1650 D j M k, z = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β (arithmeticAction (w M) x)
def IsPolynomialRingsEqPred596 : Prop := CoreArithmeticNs1734.IsArtinGaloisExistsPred504 → IsMatrixLinearEqPred1560 → IsCoreArithmeticExistsPred52 → IsPolynomialRingsExistsPred156 → IsPolyExistsPred36 → IsPolynomialRingsMemPred16 → IsPolynomialRingsEventuallyPred30 → IsArtinGaloisExistsPred568 → MatrixStruct18 → IsPolynomialRingsExistsPred316 → IsPolynomialRingsLePred190 → IsPolynomialRingsLePred188 → IsPrimeExistsPred170 → IsContNormAbsExistsPred

end PureShimura.CoreArithmeticNs1968
