import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearRing

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
structure WittSubspaceNs282 (p ε : ℕ) (K F : Type) [Field K] [Field F] where
  ι : K →+* F
  W : ValuationSubring K
  O : ValuationSubring F
  ϖ : Kˣ
  v : Fˣ
  ζ : Fˣ
  σ : K ≃+* K
  s : F ≃+* F
  τ : F ≃+* F
  int : ∀ a, ι a ∈ O ↔ a ∈ W
  val_exists_of_mvpoly_poly_lem : MatrixLinearNs1452.IsIdealExistsPred W ϖ ∧ MatrixLinearNs1452.IsIdealExistsPred O v ∧ ϖ.1 = p ∧ v.1 ^ ε = p ∧ p.Prime ∧ 0 < ε
  tendsto_eq_lem_400 : IsAdicComplete (maximalIdeal W) W ∧ IsAdicComplete (maximalIdeal O) O ∧ IsAlgClosed (ResidueField W) ∧
    IsAlgClosed (ResidueField O)
  galois_mem_lem_4 : (∀ a, s (ι a) = ι (σ a)) ∧ s v = v ∧ τ v = ζ * v ∧ τ ζ = ζ ∧ τ ^ ε = 1 ∧ ζ ^ ε = 1 ∧ (∀ x, τ x = x ↔ ∃ a, ι a = x) ∧
    ∀ i : ℕ, (ζ.1 ^ i - 1) / v ∈ O → ε ∣ i
  iso : ∀ x, (s x ∈ O ↔ x ∈ O) ∧ (τ x ∈ O ↔ x ∈ O) ∧ (x ∈ O → (s x - x ^ p) / v ∈ O ∧ (τ x - x) / v ∈ O ∧
    ∃ P : Polynomial W, P.eval₂ (ι.comp W.subtype) v = x)
variable {p : ℕ} (e : Loc p)
def Loc.MatrixLinearNs62 (τ : ℂ ≃+* ℂ) : Prop := ∀ a, e.v.ν (τ a) = e.v.ν a
structure Loc.ConvexMeasureNs74 {ε : ℕ} {F : Subfield ℂ} (T : WittSubspaceNs282 p ε e.K F) : Prop where
  base : (∀ a, (T.ι a : ℂ) = a) ∧ T.W = e.W ∧ T.ϖ = e.ϖ ∧ T.σ = e.σ ∧ ∀ x : F, x ∈ T.O ↔ e.v.ν x ≤ 1
  ext : ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ∃ τ, e.MatrixLinearNs62 τ ∧ ∀ x : F, (g x : ℂ) = τ x
  root : ∀ d, d ∣ ε → ∀ (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q), (∀ τ, τ ∈ Γ ↔ e.MatrixLinearNs62 τ ∧ ∀ a ∈ e.K, τ a = a) →
    Nat.card Q ∣ d → ∀ x, IsAlgebraic e.K x → (∀ τ, φ τ = 1 → τ.1 x = x) → x ∈ F ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν (T.v.1 : F) ^ ((ε / d : ℕ) * r))
def CoreArithmeticNs4000 : Prop := ∀ p (e : Loc p) (F : IntermediateField e.K ℂ) (x y : ℂ), Algebra.IsAlgebraic e.K F → IsAlgebraic F x →
  Polynomial.aeval y (minpoly F x) = 0 → ∃ τ, e.MatrixLinearNs62 τ ∧ (∀ a ∈ F, τ a = a) ∧ τ x = y
def IsArtinGaloisExistsPred310 : Prop := ∀ p (e : Loc p) ε, 0 < ε → ε < p → ∃ (F : Subfield ℂ) (T : WittSubspaceNs282 p ε e.K F), e.ConvexMeasureNs74 T
def IsArtinGaloisEqPred202 : Prop := IsNcardAbsExistsPred22 → CoreArithmeticNs4000 → IsArtinGaloisExistsPred310
def IsTotDegExistsPred4 : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring K) →
  ∀ g : CoreArithmeticNs1920 _ K, g.map ι ∈ MatrixLinearNs1452.G H Λ ⊤ → g ∈ MatrixLinearNs1452.G H Λ ⊤
def MatrixLinearNs2598 : Prop := ∀ s : PolynomialRingsNs1658, ∃ ε c, 0 < ε ∧ ∀ p (e : Loc p), e.toPolynomialRingsNs1658 = s → c < p → ∀ (F : Subfield ℂ) (T : WittSubspaceNs282 p ε e.K F), e.ConvexMeasureNs74 T →
  ∀ Λ ϱ (B : ℕ), e.WittSubspaceNs24 Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ MatrixLinearNs1452.T e.H ⊤, ∃ h_step_hyp_29182 ∈ MatrixLinearNs1452.G e.H Λ (⊤ : Subring F),
    h_step_hyp_29182.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * h_step_hyp_29182 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), h_step_hyp_29182⁻¹ * h_step_hyp_29182.map g ∈ MatrixLinearNs1452.N e.H Λ T.O.toSubring
def IsMatrixLinearEqPred548 : Prop := IsTotDegExistsPred4 → MatrixLinearNs2598
def IsMatrixLinearLePred112 : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  MatrixLinearNs1452.IsIdealExistsPred O v → MatrixLinearNs1452.ConvexMeasureSitesNs2 c O.toSubring → ∀ k ∈ MatrixLinearNs1452.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : IsPolynomialRingsEqPred490 _ F, AbelianHeightsNs112 H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ CoreArithmeticNs3732 H μ (k * ex H Z)
def PolynomialRingsNs244 {n : ℕ} {F : Type} [Field F] (O : ValuationSubring F) (v : Fˣ) (k : CoreArithmeticNs1920 n F) : Prop := ∀ i j, (k - 1) i j / v ∈ O
def IsPolynomialRingsLePred174 : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : WittSubspaceNs282 p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ArtinGaloisNs1064.ConvexMeasureNs1968 H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ MatrixLinearNs1452.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ MatrixLinearNs1452.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ MatrixLinearNs1452.N H Λ T.O.toSubring) →
  ∃ h ∈ MatrixLinearNs1452.G H Λ (⊤ : Subring K), (∃ k ∈ MatrixLinearNs1452.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.tensorPower μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ MatrixLinearNs1452.G H Λ (⊤ : Subring K), PolynomialRingsNs244 T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ MatrixLinearNs1452.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ MatrixLinearNs1452.G H Λ T.W.toSubring ∧
    ∃ w ∈ MatrixLinearNs1452.N H Λ (⊤ : Subring F), ∃ k ∈ MatrixLinearNs1452.G H Λ T.O.toSubring, PolynomialRingsNs244 T.O T.v k ∧ CoreArithmeticNs3732 H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def IsPolynomialRingsEqPred248 : Prop := MatrixLinearNs1452.IsIdealIffPred6 → MatrixLinearNs1452.IsIdealExistsPred12 → IsPolynomialRingsLePred174
def IsArtinGaloisEqPred1474 : Prop := IsArtinGaloisExistsPred310 → IsTotDegExistsPred4 → MatrixLinearNs2598 → IsMatrixLinearLePred112 → IsPolynomialRingsLePred174 → IsAbelianHeightsLtPred4

end PureShimura.CoreArithmeticNs1734
