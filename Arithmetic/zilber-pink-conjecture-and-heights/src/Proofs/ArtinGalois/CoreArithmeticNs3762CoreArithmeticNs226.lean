import Proofs.CoreArithmetic.HMatrixLinearNs130
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.ComplexAnalytic.CombinatoricsGraphNs1064DerivEqZero
import Proofs.ArtinGalois.TopCoreArithmeticNs2402

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix MvPolynomial

structure CoreArithmeticNs226 (p : ℕ) where
  V : ValuationSubring ℂ
  lt : V.valuation p < 1
variable {p : ℕ} (v : CoreArithmeticNs226 p) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
def CoreArithmeticNs226.IsValLtPred4 (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x ^ p) < 1
def CoreArithmeticNs226.ArtinGaloisNs1728 (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x) < 1
abbrev matrixMatrixDef_106 {n : ℕ} (A : CoreArithmeticNs1920 n ℤ) : CoreArithmeticNs1920 n ℚ := A.map Int.cast
abbrev coeff_deg_sum_mem_lem {n : ℕ} (A : CoreArithmeticNs1920 n ℚ) : CoreArithmeticNs1920 n ℂ := A.map Rat.cast
def mvpoly_poly_eq_lem_4 {D' : PolynomialRingsNs280} (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D'.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def ArtinGaloisNs3002 (D D' : PolynomialRingsNs280) (d : ℕ) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := 0 < d ∧ D.Hom D' α ∧ ∃ β, D'.Hom D β ∧
  β * α = 1 ∧ α * β = 1 ∧ ∀ i j, (d * α i j).den = 1 ∧ (d * β j i).den = 1
def Eqv {n : ℕ} (l M : ℕ) (α β : CoreArithmeticNs1920 n ℚ) : Prop := ∃ (k : ℕ) (A : CoreArithmeticNs1920 n ℤ), (l : ℚ) ^ k • (α - β) = (M : ℚ) • matrixMatrixDef_106 A
def MatrixLinearNs2764 (D : PolynomialRingsNs280) (j : ℕ) (α β : CoreArithmeticNs1920 D.n ℚ) : Prop := ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, (∀ i, x i ∈ v.V) → (∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0) →
  ∀ i, ∃ w ∈ v.V, (coeff_deg_sum_mem_lem (α - β) *ᵥ x) i = p ^ j * w
def convex_measure_le_lem_54 (D : PolynomialRingsNs280) (M j : ℕ) : Set (matrixLinearDef_768 D.n) := {γ | γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ MatrixLinearNs2764 v D j (matrixMatrixDef_106 γ.1) 1}
def CoreArithmeticNs812 (i : Fin (C.r 3)) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ C.θ 3 y i ≠ 0 ∧ (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧
  ∃ T ∈ C.𝒯 3, ∀ j ∈ T, v.V.valuation (C.θ 3 y j / C.θ 3 y i) = 1
def IsArtinGaloisExistsPred334 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ i, CoreArithmeticNs812 v C i y
def AbelianHeightsNs314 (M : ℕ) (i : Fin (C.r 3)) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := (∀ y, CoreArithmeticNs812 v C i y → f y ∈ v.V) ∧
  ∀ y₀ ∈ D.X, C.θ 3 y₀ i ≠ 0 → ∃ (k : ℕ) (P Q : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous k ∧ Q.IsHomogeneous k ∧
    eval (C.θ M y₀) Q ≠ 0 ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → f y * eval (C.θ M y) Q = eval (C.θ M y) P
def IsMultiplicativeSpectrumPoint (M j : ℕ) (y y' : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ i, CoreArithmeticNs812 v C i y ∧ CoreArithmeticNs812 v C i y' ∧ ∀ f, AbelianHeightsNs314 v C (M * p ^ j) i f →
  (∀ γ ∈ convex_measure_le_lem_54 v D M j, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → f (arithmeticAction γ x) = f x) → v.V.valuation (f y - f y') < 1
def CoreArithmeticNs1252 (h : MvPolynomial (Fin (C.r 3)) v.V) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  ∃ i, CoreArithmeticNs812 v C i y ∧ v.V.valuation (aeval (fun j => C.θ 3 y j / C.θ 3 y i) h) = 1
def ArtinGaloisNs2378 (M j : ℕ) : Prop := ∀ y y', IsMultiplicativeSpectrumPoint v C 3 0 y y' → (∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsMultiplicativeSpectrumPoint v C M j (arithmeticAction γ y) y') ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsMultiplicativeSpectrumPoint v C M j (arithmeticAction γ y) y → γ ∈ convex_measure_le_lem_54 v D M j
def ZetaLSeriesNs44 {D' : PolynomialRingsNs280} (C' : D'.LinearRecurrenceNs6) (M j d : ℕ) : Prop :=
  ∀ α y y', ArtinGaloisNs3002 D D' d α → IsMultiplicativeSpectrumPoint v C (M * d ^ 2) j y y' → IsMultiplicativeSpectrumPoint v C' M j (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 α y')
def ArtinGaloisNs1938 (M j : ℕ) : Prop := ∀ (k : IntermediateField ℚ ℂ) σ y u, (∀ i i', C.θ 3 y i / C.θ 3 y i' ∈ k) →
  (∀ x ∈ v.V, IsAlgebraic k x → v.V.valuation (σ x - x) < 1) → IsArtinGaloisExistsPred334 v C y → C.SchemesCurvesNs244 σ y y u →
  MatrixLinearNs774 M (u M) 1 ∧ MatrixLinearNs2764 v D j (matrixMatrixDef_106 (u (p ^ j))) 1
def IsSumEqZeroPred4 (n p : ℕ) : Set ℕ := {M | 0 < M ∧ ∀ l, l.Prime → l ∣ M → ¬ p ∣ l * Nat.card (GL (Fin n) (ZMod l))}
def IsPrimeExistsPred136 (S : WittSubspaceNs1120) : Prop := ∀ D D' : PolynomialRingsNs280, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ → ∀ v : CoreArithmeticNs226 p,
  (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs2378 v (S.C D) (3 * M) 0 ∧ ∀ d ∈ IsSumEqZeroPred4 D.n p, ZetaLSeriesNs44 v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, ArtinGaloisNs3002 D D' d α → IsArtinGaloisExistsPred334 v (S.C D) y → IsArtinGaloisExistsPred334 v (S.C D') (mvpoly_poly_eq_lem_4 α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → IsArtinGaloisExistsPred334 v (S.C D) y

def IsFinrankEqZeroPred (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 U : MatrixLinearNs1520 D.n) : Prop := D.CoreArithmeticNs236 U c ∧ (∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) ∧
  Module.finrank ℚ U = 3 * Module.finrank ℚ ↥(U ⊓ 𝔱) ∧ ∀ x ∈ U, IsNilpotent (ad D.L ℚ x) → x = 0
def ContainsSpecialLinear (D : PolynomialRingsNs280) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) : Prop := D.ConvexMeasureNs1540 𝔱 c ∧ (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧
  D.pp c ≤ ⨆ U, ⨆ _ : IsFinrankEqZeroPred c 𝔱 U, matrixLinearDef_666 U
def IsFinrankExistsPred134 : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ 𝔱, ContainsSpecialLinear D D.y₀ 𝔱
def IsPolynomialRingsFrequentlyPred : Prop := ∀ (L : Type) [Field L] [NumberField L] (ι : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L),
  (∀ (τ : L →+* ℂ) a, τ (ι a : L) = starRingEnd ℂ (τ a)) → (∃ a, ι a ≠ a) → ∀ m : ℕ, 0 < m →
  ∃ (N₀ : ℕ) (f : Polynomial ℤ), 0 < N₀ ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (f.map (Int.castRingHom (ZMod p))).Splits →
    ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal → (p : NumberField.RingOfIntegers L) ∈ P →
      ∃ a, a * ι a = p ^ 2 ∧ (m : NumberField.RingOfIntegers L) ∣ a - p ∧
        Ideal.span {a} * P.map ι = Ideal.span {(p : NumberField.RingOfIntegers L)} * P
def WittSubspaceNs24 (𝔱 : MatrixLinearNs1520 D.n) (m : ℕ) (h : IsPolynomialRingsEqPred490 D.n ℂ) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop := (∃ j, ArtinGaloisNs3002 D D (p ^ j) δ) ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧
  Eqv p m δ 1 ∧ ∀ (x : IsPolynomialRingsEqPred490 D.n ℂ) (k : ℤ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = (k : ℂ) • x → coeff_deg_sum_mem_lem δ *ᵥ x = l • x →
    v.V.valuation l = v.V.valuation p ^ k
def ConvexMeasureNs58 (r m : ℕ) (c : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) : Prop := ∀ (k : ℕ) (h h' : MvPolynomial (Fin (C.r 3)) v.V),
  h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y ∈ D.submoduleAbsDef U c, CoreArithmeticNs1252 v C h y) → (∃ y ∈ D.submoduleAbsDef U c, CoreArithmeticNs1252 v C h' y) →
  ∃ j α, ArtinGaloisNs3002 D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
    (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ CoreArithmeticNs1252 v C (h * h') (mvpoly_poly_eq_lem_4 α c)
def MatrixLinearNs718 (α : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ σ y' u, v.IsValLtPred4 σ → C.SchemesCurvesNs244 σ y y' u → ∀ M j : ℕ, M.Coprime p →
  ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsMultiplicativeSpectrumPoint v C (3 * M) j (arithmeticAction γ (mvpoly_poly_eq_lem_4 α y)) y' ∧ Eqv p (3 * M) (matrixMatrixDef_106 γ.1 * α) (matrixMatrixDef_106 (u (3 * M))) ∧
    MatrixLinearNs2764 v D j (matrixMatrixDef_106 γ.1 * α) (matrixMatrixDef_106 (u (p ^ j)))
structure MatrixLinearNs30 (r m : ℕ) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop where
  core_arithmetic_eq_lem_18274 : WittSubspaceNs24 v 𝔱 m (Complex.I • mvpoly_poly_eq_lem_10 c) δ
  convex_measure_eq_lem_4730 : ∀ h ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ))),
    (∀ (x : IsPolynomialRingsEqPred490 D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', WittSubspaceNs24 v 𝔱 m h δ'
  fix : ∀ σ, v.IsValLtPred4 σ ∨ v.ArtinGaloisNs1728 σ → σ (C.ζ 3) = C.ζ 3 ∧ ∃ u, C.SchemesCurvesNs244 σ c c u
  dense : ConvexMeasureNs58 v C r m c ⊤ ∧ ∀ U, IsFinrankEqZeroPred c 𝔱 U → ConvexMeasureNs58 v C r m c U ∧ ∀ y ∈ D.submoduleAbsDef U c, IsArtinGaloisExistsPred334 v C y
  tower : ∀ M j : ℕ, M.Coprime p → ArtinGaloisNs2378 v C (3 * M) j ∧ ArtinGaloisNs1938 v C M j ∧ ∀ d : ℕ, d.Coprime p → ZetaLSeriesNs44 v C C (3 * M) j d
  polynomial_rings_prop_of_mvpoly_poly_lem_702 : MatrixLinearNs718 v C δ c ∧ ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ CoreArithmeticNs1252 v C h c ∧
    ∀ y, CoreArithmeticNs1252 v C h y → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs718 v C (δ * matrixMatrixDef_106 γ.1) y
  matrix_linear_prop_of_submodule_lem_4 : ∀ σ u (π : ℂ), v.ArtinGaloisNs1728 σ → C.SchemesCurvesNs244 σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
    ((coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.mvpoly_poly_coeff_ne_zero_lem c)) i j) < 1

structure WittSubspaceNs8 where
  N : ℕ
  L : MatrixMatrixSumStruct N
  w : Fin N → Fin 3
  matrixLinearDef_1292 : ∀ a b c, L.c a c b ≠ 0 → (w c : ℕ) + 1 = w a + w b
  m : ℕ
  low : Fin m ≃ {a // w a = 0}
variable [Fact p.Prime] (s : WittSubspaceNs8)
def IsMatrixEqPred52 {R : Type} [CommRing R] (k : R) (G : CoreArithmeticNs1920 s.N R) : Prop := ∀ x, k • (G * ad s.L R x) = ad s.L R (G *ᵥ x) * G
def Frame (y : IsPolynomialRingsEqPred490 D.n ℝ) (E : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := E.rank = s.N ∧
  (∀ x, E * ad D.L ℂ x = ad s.L ℂ (E *ᵥ x) * E) ∧ (∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.artinGaloisDef_152 y' *ᵥ x = 0) ∧
    (E * D.mvpoly_poly_coeff_ne_zero_lem y).rank = s.m ∧ ∀ a, (s.w a ≠ 2 → E a ᵥ* D.mvpoly_poly_coeff_ne_zero_lem y = 0) ∧ (s.w a = 0 → E a ᵥ* D.pm y = E a)
structure ComplexAnalyticNs64 (M : ℕ) where
  R : Type
  [ring : CommRing R]
  tendsto_eq_lem_400 : IsAdicComplete (Ideal.span {(p : R)}) R
  matrix_linear_eq_zero_of_norm_lem_2 : IsRegular (p : R)
  t : Fin s.m → R
  measurableDef_2 : ∃ f : MvPolynomial (Fin s.m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → IsPolynomialRingsEqPred490 s.N R
  polynomial_rings_eq_of_inj_lem_26 : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  sumDef_80 : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  ArtinGaloisNs2186 : (R →+* v.V) → IsPolynomialRingsEqPred490 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  ex : ∀ x x' y E, ArtinGaloisNs2186 x y E → (∀ c, (∀ i, d i c = 0) → x' c = x c) → ∃ y' E', ArtinGaloisNs2186 x' y' E'
  fr : ∀ x y E, ArtinGaloisNs2186 x y E → IsArtinGaloisExistsPred334 v C y ∧ Frame s y E ∧ ∀ y' E', ArtinGaloisNs2186 x y' E' ↔
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  matrix_linear_eq_lem_10600 : ∀ x y E, ArtinGaloisNs2186 x y E → ∀ y', IsMultiplicativeSpectrumPoint v C M 0 y y' ↔
    ∃! x', (∃ E', ArtinGaloisNs2186 x' y' E') ∧ ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
attribute [instance] ComplexAnalyticNs64.ring
variable {v C s} {M M' : ℕ} (a : ComplexAnalyticNs64 v C s M) (b : ComplexAnalyticNs64 v C s M')
def Flat (η : b.R →+* a.R) (G : CoreArithmeticNs1920 s.N a.R) : Prop := ∀ i,
  G.map (a.d i) + G * ad s.L a.R (a.A i) = ad s.L a.R (∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) * G
def ArtinGaloisNs1958 (k : ℕ) (η : b.R →+* a.R) (G : CoreArithmeticNs1920 s.N a.R) (α : CoreArithmeticNs1920 D.n ℚ) (x : a.R →+* v.V) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  ∃ E E', a.ArtinGaloisNs2186 x y E ∧ b.ArtinGaloisNs2186 (x.comp η) (mvpoly_poly_eq_lem_4 α y) E' ∧ (k : ℂ) • (E' * coeff_deg_sum_mem_lem α) = G.map (fun f => (x f : ℂ)) * E
def Lift (φ : a.R →+* a.R) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : a.R)}
def MatrixLinearNs1182 (φ : a.R →+* a.R) (G : CoreArithmeticNs1920 s.N a.R) : Prop := Flat a a φ G ∧ IsMatrixEqPred52 s (p : a.R) G ∧
  ∃ g : GL (Fin s.N) a.R, G = diagonal (fun c => (p : a.R) ^ (2 - s.w c : ℕ)) * g.1
def CoreArithmeticNs3732 {R : Type} [CommRing R] (G : CoreArithmeticNs1920 s.N R) : Prop := ∀ c c', s.w c < s.w c' → G c c' = 0
def Over (η : b.R →+* a.R) (c : GL (Fin s.N) a.R) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := Flat a b η c.1 ∧ CoreArithmeticNs3732 c.1 ∧ IsMatrixEqPred52 s 1 c.1 ∧
  ∀ x y E, a.ArtinGaloisNs2186 x y E → ArtinGaloisNs1958 a b 1 η c.1 α x y
def mvpoly_poly_ideal_eq_zero_lem_10 : List (Fin s.m) → CoreArithmeticNs1920 s.N a.R
  | [] => 1
  | i :: l => (mvpoly_poly_ideal_eq_zero_lem_10 l).map (a.d i) + mvpoly_poly_ideal_eq_zero_lem_10 l * ad s.L a.R (a.A i)
def abs_sum_exists_of_deg_lem (I : Fin s.m → ℕ) : List (Fin s.m) := (List.finRange s.m).flatMap fun i => List.replicate (I i) i
def SchemesCurvesNs6 (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x y E, a.ArtinGaloisNs2186 x y E → CoreArithmeticNs812 v C i y ∧ ∀ j, (x (f j) : ℂ) = C.θ 3 y j / C.θ 3 y i
def ComplexAnalyticNs90 (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop := ∃ R₀ : Subring a.R, (∀ j, f j ∈ R₀) ∧
  (∀ j, a.t j ∈ R₀ ∧ ∀ c, a.A j c ∈ R₀) ∧ (∀ h, ∃ h₀ ∈ R₀, (p : a.R) ∣ h - h₀) ∧ ∀ x y E w, a.ArtinGaloisNs2186 x y E → D.ArtinGaloisNs2220 w → w 0 = y →
    ∃ (ξ : ℂ → a.R → ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), (∀ h, ξ 0 h = x h) ∧ F 0 = E ∧ ∀ᶠ z in nhds (0 : ℂ),
      Frame s (w z) (F z) ∧ (∀ j, ξ z (f j) = C.θ 3 (w z) j / C.θ 3 (w z) i) ∧
      (∀ h ∈ R₀, (∀ j, a.d j h ∈ R₀) ∧ HasDerivAt (ξ · h) (∑ j, deriv (ξ · (a.t j)) z * ξ z (a.d j h)) z ∧
        ∀ h' ∈ R₀, ξ z (h + h') = ξ z h + ξ z h' ∧ ξ z (h * h') = ξ z h * ξ z h') ∧ ∀ c k, HasDerivAt (F · c k)
          ((ad s.L ℂ (∑ j, deriv (ξ · (a.t j)) z • fun c' => ξ z (a.A j c')) * F z) c k) z
variable (v C s)
structure ArtinGaloisStruct580 (δ : CoreArithmeticNs1920 D.n ℚ) (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M))
    (Φ : ∀ {M} (a : ComplexAnalyticNs64 v C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.ArtinGaloisNs2186 x y E
  cover : ∀ M y, M.Coprime p → IsArtinGaloisExistsPred334 v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.ArtinGaloisNs2186 x y E
  matrix_linear_exists_of_coprime_lem_4 : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → ArtinGaloisNs3002 D D d α → y ∈ D.X → b.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.ArtinGaloisNs2186 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → ArtinGaloisNs3002 D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.ArtinGaloisNs2186 x y E) ∧ ∀ φ, Lift a φ → MatrixLinearNs1182 a φ (Φ a φ)
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → CoreArithmeticNs3732 (Φ a φ) → ∀ x y E, a.ArtinGaloisNs2186 x y E →
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs718 v C (δ * matrixMatrixDef_106 γ.1) y ∧ ArtinGaloisNs1958 a a p φ (Φ a φ) (δ * matrixMatrixDef_106 γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.ArtinGaloisNs2186 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.ArtinGaloisNs2186 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ CoreArithmeticNs3732 (Φ b φ')
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ h_step_hyp_62838 u₀, v.IsValLtPred4 σ ∨ v.ArtinGaloisNs1728 σ → (∀ x, (σ' x : ℂ) = σ x) → C.SchemesCurvesNs244 σ y₀ h_step_hyp_62838 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.ArtinGaloisNs2186 x y E → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) (u₀ M) → ∃ E', b.ArtinGaloisNs2186 ((σ'.comp x).comp ι.toRingHom) y' E'
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, SchemesCurvesNs6 a i f ∧ ComplexAnalyticNs90 a i f ∧ ∀ g, AbelianHeightsNs314 v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.ArtinGaloisNs2186 x y E → g y = (∑ l, c l * x (h l) : v.V)
  abs_ne_zero_of_mvpoly_poly_lem_22 : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, SchemesCurvesNs6 a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' val_fld_48, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp val_fld_48 η = ξ ∧ RingHom.comp val_fld_48 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  matrix_linear_prop_of_lin_indep_submodule_lem : ∃ k : ℕ, ∀ M j α, ArtinGaloisNs3002 D D (p ^ j) α → ∀ a ∈ 𝒜 M, ∀ i f, SchemesCurvesNs6 a i f →
    ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B) (ArtinGaloisNs2186 : (B →+* v.V) → IsPolynomialRingsEqPred490 D.n ℝ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧
      (∀ x y E, a.ArtinGaloisNs2186 x y E → ∃ x', RingHom.comp x' ι = x ∧ ArtinGaloisNs2186 x' y) ∧
      (∀ x' y, ArtinGaloisNs2186 x' y → ∀ l, (x' (g l) : ℂ) * (D.detDef_26 (coeff_deg_sum_mem_lem α) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (mvpoly_poly_eq_lem_4 α y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  sum_mem_of_ideal_lem_10 : ∀ M, ∀ a ∈ 𝒜 M, ∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : CoreArithmeticNs1920 s.N a.R,
    p ^ (c + (∑ i, I i) / e) • mvpoly_poly_ideal_eq_zero_lem_10 a (abs_sum_exists_of_deg_lem I) = (∏ i, (I i).factorial) • Q
  sumDef_528 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : CoreArithmeticNs1920 s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (mvpoly_poly_ideal_eq_zero_lem_10 a (abs_sum_exists_of_deg_lem I)).map φ) * Φ a φ =
        p ^ k • Q
def ArtinGaloisStruct8 (S : WittSubspaceNs1120) : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : WittSubspaceNs8) (r N₀ : ℕ) (f : Polynomial ℤ), r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : CoreArithmeticNs226 p, (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, MatrixLinearNs30 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, ArtinGaloisStruct580 v (S.C D) s δ 𝒜 Φ))
def IsPolyValExistsPred2 (S : WittSubspaceNs1120) : Prop := ∀ D D' α z c 𝔱, Top.SchemesCurvesNs922 D D' α z → ContainsSpecialLinear D' c 𝔱 → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ →
  ∀ v : CoreArithmeticNs226 p, ∀ M ∈ IsSumEqZeroPred4 D'.n p, ArtinGaloisNs1938 v (S.C D) M 0
def IsArtinGaloisEqPred138 : Prop := MvpolyPolyCoeffStruct26 ∧ WittSubspaceNs26 ∧ ArtinGaloisStruct436 ∧ IsFinrankExistsPred106 ∧ IsZetaLseriesExistsPred2 ∧ IsMatrixLinearEqPred1402 ∧ InjStruct50 ∧ H.IsIdealTotDegLtPred ∧ H.MatrixLinearNs2598 ∧
  MatrixLinearNs806.ArtinGaloisNs40 ∧ MatrixLinearNs806.TensorLiouvilleNs122 ∧ MatrixLinearNs806.IsFinrankExistsPred54 ∧ MatrixLinearNs806.IsMatrixLinearExistsPred224 ∧ MatrixLinearNs806.IsMvpolyPolyExistsPred266 ∧ MatrixLinearNs806.IsMatrixLinearIffPred136 ∧ MatrixLinearNs806.IsMatrixLinearMemPred18 ∧ CombinatoricsGraphNs1064.MvpolyPolyIdealStruct188
def IsArtinGaloisEqPred756 : Prop := IsArtinGaloisEqPred138 → ∀ S, IsPrimeExistsPred136 S
def IsMatrixLinearEqPred1992 : Prop := IsArtinGaloisEqPred138 → ∀ S, IsPrimeExistsPred136 S → IsPolynomialRingsFrequentlyPred
def core_arithmetic_eq_lem_10838 : Prop := IsArtinGaloisEqPred138 → IsPolynomialRingsFrequentlyPred → ∀ S, IsPrimeExistsPred136 S → ArtinGaloisStruct8 S
def IsArtinGaloisEqPred552 : Prop := IsArtinGaloisEqPred138 → ∀ S, IsPrimeExistsPred136 S → ArtinGaloisStruct8 S → IsPolyValExistsPred2 S

end PureShimura.CoreArithmeticNs3762
