import Proofs.ArtinGalois.ArtinGaloisNs1064LinearRecurrenceNat
import Proofs.ArtinGalois.CoreArithmeticNs3762CombinatoricsGraphNs772

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)

section
variable (p : ℕ) {n l m : ℕ} (H : ArtinGaloisNs1828 n l) (μ : Fin l → ℤ) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {A R : Type} [CommRing A] [CommRing R]
def IsArtinGaloisNeZeroPred6 (g : CoreArithmeticNs1920 n A) : Prop := MatrixLinearNs34 H.L g ∧ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def CoreArithmeticNs3732 (g : CoreArithmeticNs1920 n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → g i j = 0
def coeffDef_30 (A : Type) [CommRing A] : CoreArithmeticNs1920 n A := diagonal fun i => (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat
def coreArithmeticDef_382 (G : CoreArithmeticNs1920 n A) : Prop := ∃ g, IsArtinGaloisNeZeroPred6 H Λ g ∧ G = coeffDef_30 p H μ A * g
def ConvexMeasureCellNs6 (φ : A →+* A) (G G' c : CoreArithmeticNs1920 n A) : Prop := G' * c = c.map φ * G
def artin_galois_exists_of_poly_lem (G : CoreArithmeticNs1920 n A) : A := (G.submatrix (fun i : {i // H.wt i ⬝ᵥ μ = 1} => i.1) fun i => i.1).det
def AbelianHeightsNs112 (X : IsPolynomialRingsEqPred490 n A) : Prop := ∀ i, X i ≠ 0 → H.wt i ⬝ᵥ μ = -1 ∧ H.wt i ∈ Λ
def ex (X : IsPolynomialRingsEqPred490 n A) : CoreArithmeticNs1920 n A := 1 + ad H.L A X + Ring.inverse (2 : A) • ad H.L A X ^ 2
def TensorLiouvilleNs16 (I : Ideal A) (x x' : R →+* A) : Prop := ∀ f, x' f - x f ∈ I
def MatrixLinearNs1720 (A : Type) [CommRing A] : Prop := IsRegular (p : A) ∧ IsAdicComplete (Ideal.span {(p : A)}) A
def Lift (φ : A →+* A) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : A)}
def MatrixLinearNs1610 (I : Ideal A) (π : A) : Prop := IsRegular (p : A) ∧ IsRegular π ∧ IsAdicComplete I A ∧ (p : A) ∈ I ∧ π ∈ I ∧
  ∃ q : ℕ → A, (∀ j, (j + 1).factorial • q j = π ^ j) ∧ (∀ j, q (j + 1) ∈ I) ∧ ∀ k, ∀ᶠ j in Filter.atTop, q j ∈ I ^ k
structure CoreArithmeticNs812 (n m : ℕ) (R : Type) [CommRing R] where
  t : Fin m → R
  d : Fin m → Derivation ℤ R R
  A : Fin m → IsPolynomialRingsEqPred490 n R
  φ : R →+* R
  G : CoreArithmeticNs1920 n R
variable (a : CoreArithmeticNs812 n m R)
structure CoreArithmeticNs812.ConvexMeasureSitesNs2 : Prop where
  pad : MatrixLinearNs1720 p R ∧ Lift p a.φ
  measurableDef_2 : ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (τ : Fin m → B),
    (∀ i, τ i - x (a.t i) ∈ I) → ∃! x', TensorLiouvilleNs16 I x x' ∧ ∀ i, x' (a.t i) = τ i
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  polynomial_rings_eq_of_inj_lem_26 : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
  sumDef_80 : ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (Matrix.of fun i j => a.A i (e j).1).det
  flat : ∀ i, a.G.map (a.d i) + a.G * ad H.L R (a.A i) =
    ad H.L R (∑ j, a.d i (a.φ (a.t j)) • fun c => a.φ (a.A j c)) * a.G
  wn : coreArithmeticDef_382 p H μ Λ a.G
def mvpoly_poly_ideal_eq_zero_lem_10 : List (Fin m) → CoreArithmeticNs1920 n R
  | [] => 1
  | i :: s => (mvpoly_poly_ideal_eq_zero_lem_10 s).map (a.d i) + mvpoly_poly_ideal_eq_zero_lem_10 s * ad H.L R (a.A i)
def SchemesCurvesNs588 (I : Ideal A) (x x' : R →+* A) (Y : CoreArithmeticNs1920 n A) : Prop := TensorLiouvilleNs16 I x x' ∧ ∃ q : (Fin m → ℕ) → A,
  (∀ J, (∏ i, (J i).factorial) • q J = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i) ∧ ∀ k, ∀ᶠ N in Filter.atTop,
    MatrixLinearNs1452.IsIdealMemPred4 (I ^ k) Y (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      q J • (mvpoly_poly_ideal_eq_zero_lem_10 H a ((List.finRange m).flatMap fun i => List.replicate (J i) i)).map x)
def CoreArithmeticNs2796 (φ : A →+* A) (x : R →+* A) (G : CoreArithmeticNs1920 n A) : Prop :=
  ∃ Y, SchemesCurvesNs588 H a (Ideal.span {(p : A)}) (x.comp a.φ) (φ.comp x) Y ∧ G = Y * a.G.map x
end
def MatrixLinearStruct116 (Q : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop) : Prop :=
  MatrixLinearNs1452.CoreArithmeticNs186 fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c

instance (q : Nat.Primes) : Fact q.1.Prime := ⟨q.2⟩
abbrev PolynomialRingsNs402 (p : ℕ) := ∀ q : {q : Nat.Primes // q.1 ≠ p}, ℚ_[q.1.1]
structure PolynomialRingsNs1658 where
  s : CoreArithmeticNs3762.WittSubspaceNs8
  l : ℕ
  H : ArtinGaloisNs1828 s.N l
  μ : Fin l → ℤ
  hH : MatrixLinearNs1452.Std H ∧ H.L = s.L ∧ ∀ a, H.wt a ⬝ᵥ μ + 1 = (s.w a : ℕ)
structure Loc (p : ℕ) extends PolynomialRingsNs1658 where
  v : ArtinGaloisNs2550 p
  cp : ArtinGaloisNs1064.LinearRecurrenceNatNs8 v
  w : CoreArithmeticNs3762.CoreArithmeticNs226 p
  matrixDetDef_36 : ∀ x, x ∈ w.V ↔ v.ν x ≤ 1
  K : Subfield ℂ
  σ : K ≃+* K
  hK : (∀ x, (σ x : ℂ) = v.σ x) ∧ ∀ x, x ∈ K ↔ ∀ ε : ℝ, 0 < ε →
    ∃ b ∈ Subfield.closure {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}, v.ν (x - b) < ε
  ϖ : Kˣ
  hϖ : ϖ.1 = p
section
variable {p : ℕ} (e : Loc p)
def Loc.W : ValuationSubring e.K := e.w.V.comap e.K.subtype
def Loc.ι : e.W →+* e.w.V := (e.K.subtype.comp e.W.subtype).codRestrict e.w.V fun a => a.2
def Loc.artinGaloisDef_1360 : e.W →+* e.W := (e.σ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
  (e.matrixDetDef_36 _).2 (((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1).trans_le ((e.matrixDetDef_36 _).1 a.2))
def Loc.artinGaloisDef_1172 (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l) (μ' : Fin e.l → ℤ) (b h : CoreArithmeticNs1920 e.s.N e.K) : Prop := h ∈ MatrixLinearNs1452.G e.H Λ ⊤ ∧
  ArtinGaloisNs1064.ConvexMeasureNs1968 e.H Λ e.W.toSubring e.ϖ μ' (h⁻¹ * b * h.map e.σ)
def Loc.mvpolyPolyMvpolyDef_246 (b : CoreArithmeticNs1920 e.s.N e.K) : ℕ → CoreArithmeticNs1920 e.s.N e.K → CoreArithmeticNs1920 e.s.N e.K
  | 0, h => h
  | N + 1, h => b * (Loc.mvpolyPolyMvpolyDef_246 b N h).map e.σ
def Loc.MatrixLinearNs466 (N : ℕ) (g : CoreArithmeticNs1920 e.s.N e.K) : Prop := ∀ i j, (p : e.K) ^ N * g i j ∈ e.W
def Loc.CoreArithmeticNs2776 (h h' : CoreArithmeticNs1920 e.s.N e.K) : Prop := ∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, h' = h * k
end
structure CoreArithmeticNs3436 (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) extends PolynomialRingsNs1658 where
  r : ℕ
  N₀ : ℕ
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (CoreArithmeticNs3762.MatrixDetStruct4 C s K₁ N₀)
  𝔱 : MatrixLinearNs1520 D.n
  matrix_linear_mem_of_mvpoly_poly_lem_134 : CoreArithmeticNs3762.ContainsSpecialLinear D D.y₀ 𝔱
  tac_step_26 : r.Prime ∧ 0 < N₀ ∧ 3 * r ∣ N₀ ∧ CoreArithmeticNs3762.CoreArithmeticNs912 C s 𝒢
  l₀ : ℕ
  H₀ : ArtinGaloisNs1828 D.n l₀
  P₀ : CoreArithmeticNs1920 D.n ℂ
  artin_galois_exists_lem_806 : MatrixLinearNs1452.Std H₀ ∧ IsUnit P₀ ∧ (∀ i j, IsAlgebraic ℚ (P₀ i j)) ∧ (∀ x, P₀ * ad H₀.L ℂ x = ad D.L ℂ (P₀ *ᵥ x) * P₀) ∧
    ∀ x, MatrixLinearNs1452.SchemesCurvesNs156 H₀ x → P₀ *ᵥ x ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ)))
structure ConvexMeasureNs1330 (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (p : ℕ) [Fact p.Prime] extends Loc p, CoreArithmeticNs3436 D C where
  δ : CoreArithmeticNs1920 D.n ℚ
  𝒜 : ∀ M, Set (CoreArithmeticNs3762.ComplexAnalyticNs64 w C s M)
  Φ : ∀ {M} (a : CoreArithmeticNs3762.ComplexAnalyticNs64 w C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R
  fix : ¬ p ∣ N₀ ∧ (∀ a ∈ K₁, v.σ a = a) ∧ ∀ i j, v.σ (P₀ i j) = P₀ i j
  prod_mem_of_submodule_lem_12 : CoreArithmeticNs3762.CoprimeValStruct w C r 3 D.y₀ 𝔱 δ
  val_fld_2590 : CoreArithmeticNs3762.ArtinGaloisStruct174 w C s H 𝒜 Φ 𝒢 r 3 D.y₀ 𝔱 δ
  IsMvpolyPolyCardExistsPred10 : ∀ d α y, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → CoreArithmeticNs3762.IsArtinGaloisExistsPred334 w C y → CoreArithmeticNs3762.IsArtinGaloisExistsPred334 w C (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y)
  cm : ∀ y ∈ D.X, D.sd y = 0 → CoreArithmeticNs3762.IsArtinGaloisExistsPred334 w C y
  matrix_linear_le_lem_238 : ¬ r ∣ 3
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p)
abbrev ArtinGaloisNs1316 := Matrix (Fin e.s.N) (Fin D.n) ℂ
def ConvexMeasureNs1330.complex_analytic_eq_lem_4 {M : ℕ} (a : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s M) (φ : a.R →+* a.R) : CoreArithmeticNs812 e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, e.Φ a φ⟩
def matrix_linear_prop_lem_860 {n : ℕ} (p : ℕ) (α : CoreArithmeticNs1920 n ℚ) : CoreArithmeticNs1920 n (PolynomialRingsNs402 p) := α.map fun x _ => (x : ℚ_[_])
def IsNormLePred52 {n : ℕ} (M : ℕ) (a b : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) : Prop := ∀ i j q, ‖(a - b) i j q‖ ≤ ‖(M : ℚ_[q.1.1])‖
def MatrixLinearNs2860 {n : ℕ} (u : ℕ → CoreArithmeticNs1920 n ℤ) (a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) : Prop := ∀ M, 0 < M → M.Coprime p → IsNormLePred52 M (matrix_linear_prop_lem_860 p (CoreArithmeticNs3762.matrixMatrixDef_106 (u M))) a
variable (D p) in
def MatrixLinearNs806 : Set (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) := {a | ∃ d α k, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α ∧ a = matrix_linear_prop_lem_860 p α * k ∧
  ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsNormLePred52 M (matrix_linear_prop_lem_860 p (submoduleDef_162 γ)) k}
variable (D p) in
def matrix_linear_exists_lem_1216 (M : ℕ) : Set (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) := {k | k ∈ MatrixLinearNs806 D p ∧ IsNormLePred52 M k 1 ∧ IsNormLePred52 1 k⁻¹ 0}
def ConvexMeasureNs1330.IsAbsExistsPred234 : Set (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) := {a | ∃ d α, ∃ k ∈ matrix_linear_exists_lem_1216 D p 3, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α ∧ a = matrix_linear_prop_lem_860 p α * k ∧
  ∀ c ∈ e.𝒜 3, ∀ x y E, c.ArtinGaloisNs2186 x y E → ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = g * E}
structure ArtinGaloisNs1088 where
  y : IsPolynomialRingsEqPred490 D.n ℝ
  a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)
  E : ArtinGaloisNs1316 e
variable {e}
def ArtinGaloisNs1088.ConvexMeasureSitesNs2 (P : ArtinGaloisNs1088 e) : Prop := CoreArithmeticNs3762.IsArtinGaloisExistsPred334 e.w C P.y ∧ P.a ∈ MatrixLinearNs806 D p
def ArtinGaloisNs1088.core_arithmetic_eq_lem_134 (P : ArtinGaloisNs1088 e) (η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : ArtinGaloisNs1088 e := ⟨P.y, P.a * η, P.E⟩
def ArtinGaloisNs1088.matrix_linear_exists_lem (g : CoreArithmeticNs1920 e.s.N e.K) (P : ArtinGaloisNs1088 e) : ArtinGaloisNs1088 e := ⟨P.y, P.a, g.map e.K.subtype * P.E⟩
def CombinatoricsGraphNs820 (d : ℕ) (P Q : ArtinGaloisNs1088 e) : Prop := ∃ α, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α ∧ Q.y = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α P.y ∧ Q.a = matrix_linear_prop_lem_860 p α * P.a ∧ Q.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = P.E
def Eq (P Q : ArtinGaloisNs1088 e) : Prop := ∃ d, d.Coprime p ∧ CombinatoricsGraphNs820 d P Q
def ArtinGaloisNs1958 (P : ArtinGaloisNs1088 e) (c : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s 3) (x : c.R →+* e.w.V) (h : CoreArithmeticNs1920 e.s.N ℂ) : Prop := c ∈ e.𝒜 3 ∧ P.ConvexMeasureSitesNs2 ∧
  ∃ Q, Eq P Q ∧ Q.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ ∃ E₀, c.ArtinGaloisNs2186 x Q.y E₀ ∧ Q.E = h * E₀
def PolynomialRingsNs6 (P Q : ArtinGaloisNs1088 e) : Prop := ∃ P' Q', Eq P P' ∧ Eq Q Q' ∧ P'.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
  CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 (arithmeticAction γ P'.y) Q'.y ∧ IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * P'.a) Q'.a
def ArtinGaloisNs2082 (P Q : ArtinGaloisNs1088 e) : Prop := PolynomialRingsNs6 P Q ∧ ∃ c x x' h φ, ∃ (π : e.w.V) (Y : CoreArithmeticNs1920 e.s.N e.w.V), ArtinGaloisNs1958 P c x (h * Y.map e.w.V.subtype) ∧
  ArtinGaloisNs1958 Q c x' h ∧ e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹ ∧ SchemesCurvesNs588 e.H (e.complex_analytic_eq_lem_4 c φ) (Ideal.span {π}) x x' Y
def MatrixLinearNs2044 (P : ArtinGaloisNs1088 e) (h b : CoreArithmeticNs1920 e.s.N e.K) : Prop := h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ ∃ (c : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s 3) (x : c.R →+* e.W),
  ArtinGaloisNs1958 P c (e.ι.comp x) (h.map e.K.subtype) ∧ ∃ φ G, CoreArithmeticNs3762.Lift c φ ∧ CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 c φ) e.artinGaloisDef_1360 x G ∧
    b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
structure ArtinGaloisNs88 (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l) (P : ArtinGaloisNs1088 e) where
  m : ℕ
  a : CoreArithmeticNs812 e.s.N m (MvPowerSeries (Fin m) e.W)
  ok : a.ConvexMeasureSitesNs2 p e.H e.μ Λ ∧ (∀ i, a.t i = .X i ∧ a.φ (.X i) = .X i ^ p) ∧ ∀ x, a.φ (.C x) = .C (e.artinGaloisDef_1360 x)
  c : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s 3
  F : c.R →+* MvPowerSeries (Fin m) e.W
  k : CoreArithmeticNs1920 e.s.N (MvPowerSeries (Fin m) e.W)
  iso : MatrixLinearNs34 e.H.L k ∧ CoreArithmeticNs3732 e.H e.μ k ∧ ∃ φ G, CoreArithmeticNs3762.Lift c φ ∧ CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 c φ) a.φ F G ∧ ConvexMeasureCellNs6 a.φ G a.G k
  h : CoreArithmeticNs1920 e.s.N e.K
  combinatoricsGraphDef_256 : h ∈ MatrixLinearNs1452.G e.H Λ ⊤ ∧ ∃ P₀, ArtinGaloisNs2082 P P₀ ∧ ArtinGaloisNs1958 P₀ c (e.ι.comp (MvPowerSeries.constantCoeff.comp F))
    (h.map e.K.subtype * k.map fun f => ((MvPowerSeries.constantCoeff f : e.W) : e.K).1)
def ArtinGaloisNs88.ArtinGaloisNs2186 {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l} {P : ArtinGaloisNs1088 e} (Δ : ArtinGaloisNs88 Λ P) (ρ : ℝ) (U : ArtinGaloisNs1088 e) (ev : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V)
    (g : CoreArithmeticNs1920 e.s.N ℂ) : Prop := PolynomialRingsNs6 P U ∧ (∀ x, ev (.C x) = e.ι x) ∧ (∀ i, e.v.ν (ev (.X i)).1 ≤ ρ) ∧ ρ < 1 ∧
  g ∈ MatrixLinearNs1452.G e.H Λ ⊤ ∧ ArtinGaloisNs1958 U Δ.c (ev.comp Δ.F) (g * Δ.k.map fun f => (ev f).1)
def CoreArithmeticNs3204 (τ : ℂ ≃+* ℂ) (P Q : ArtinGaloisNs1088 e) : Prop := ∃ c x x' h, ArtinGaloisNs1958 P c x h ∧ ArtinGaloisNs1958 Q c x' (h.map τ) ∧ (∀ f, (x' f : ℂ) = τ (x f)) ∧
  ∃ y' u u' E, C.SchemesCurvesNs244 τ P.y y' u ∧ MatrixLinearNs2860 u u' ∧ Eq ⟨y', u' * P.a, E⟩ Q
variable (e)
structure IsCoreArithmeticEqPred2136 (c : ℕ) (Y : ℕ → ArtinGaloisNs1088 e → CoreArithmeticNs1920 e.s.N e.K → ArtinGaloisNs1088 e → Prop) : Prop where
  ex : ∀ N P h b h', MatrixLinearNs2044 P h b → e.artinGaloisDef_1172 ⊤ e.μ b h' → e.MatrixLinearNs466 N (h⁻¹ * h') → ∃ Q, Y N P h' Q
  mk' : ∀ N P h b h' Q, MatrixLinearNs2044 P h b → Y N P h' Q → ∃ h'', MatrixLinearNs2044 Q h'' b ∧ e.CoreArithmeticNs2776 (e.mvpolyPolyMvpolyDef_246 b N h') h''
  uniq : ∀ N P P' h' h'' Q Q', Y N P h' Q → Y N P' h'' Q' → ArtinGaloisNs2082 P P' → e.CoreArithmeticNs2776 h' h'' → ArtinGaloisNs2082 Q Q'
  hk : ∀ N P h' Q, ∀ η ∈ e.IsAbsExistsPred234, Y N P h' Q → Y N (P.core_arithmetic_eq_lem_134 η) h' (Q.core_arithmetic_eq_lem_134 η)
  fr : ∀ N P h' Q, ∀ g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤, Y N P h' Q → Y N (P.matrix_linear_exists_lem g) (g * h') (Q.matrix_linear_exists_lem g)
  val_lt_lem_128 : ∀ N P h' Q P' Q', Y N P h' Q → CoreArithmeticNs3204 e.v.σ P P' → CoreArithmeticNs3204 e.v.σ Q Q' → Y N P' (h'.map e.σ) Q'
  ArtinGaloisNs2444 : ∀ N P h b h' Q Λ (Δ : ArtinGaloisNs88 Λ P) (Δ' : ArtinGaloisNs88 Λ Q), MatrixLinearNs2044 P h b → Y N P h' Q → e.artinGaloisDef_1172 Λ e.μ b Δ.h → e.artinGaloisDef_1172 Λ e.μ b h' →
    ∃ U U' ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g, Δ.ArtinGaloisNs2186 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧ Δ'.ArtinGaloisNs2186 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g ∧
      CombinatoricsGraphNs820 (p ^ (2 * N)) U U' ∧ ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def IsPrimePrimeExistsPred (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (g : CoreArithmeticNs3436 D C), Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ c, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : ConvexMeasureNs1330 D C p), e.toCoreArithmeticNs3436 = g → c < p → Q e c
def IsArtinGaloisExistsPred140 : Prop := IsPrimePrimeExistsPred fun e c => ∃ Y, IsCoreArithmeticEqPred2136 e c Y

end PureShimura.CoreArithmeticNs1734
