import Proofs.PolynomialRings.CoreArithmeticNs1968CoeffStruct6
import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968
open Matrix PureShimura.CoreArithmeticNs1734 Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs)
open W (CombinatoricsGraphNs186)

def MatrixLinearNs1736 (s : PolynomialRingsNs1658) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l) (a : IsPolynomialRingsEqPred490 s.s.N ℂ) : Prop := ∀ Z, AbelianHeightsNs112 s.H s.μ Λ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-Z) *ᵥ a) i ≠ 0 → s.H.wt i ∈ Λ
def IsArtinGaloisExistsPred88 : Prop := IsMatrixLinearPropPred20 fun D s E y => ∀ U t, GeneralPosition D U t y → ∃ q ∈ MatrixLinearNs1452.G s.H ⊤ ⊤, CoreArithmeticNs3732 s.H s.μ q ∧ ∃ Λ, IsPolynomialRingsEqPred386 s U t y Λ (q * E)
def IsArtinGaloisIffPred64 : Prop := ∀ (D : PolynomialRingsNs280) s U t y Λ (E : MatrixLinearNs718 s D), IsPolynomialRingsEqPred386 s U t y Λ E → ∀ a, a ∈ contDef_50 s Λ ↔
  ad s.H.L ℂ (E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ∧ MatrixLinearNs1736 s Λ a
def IsMvpolyPolyExistsPred252 : Prop := ∀ (s : PolynomialRingsNs1658) Λ q (T : Set (IsPolynomialRingsEqPred490 s.s.N ℂ)), Lie.MatrixLinearNs34 s.H.L q → (∀ Z ∈ T, AbelianHeightsNs112 s.H s.μ Λ Z ∧ ∃ Z', AbelianHeightsNs112 s.H s.μ Λ Z' ∧
    CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z') * q * ex s.H Z)) → (∀ P : MvPolynomial _ ℂ, (∀ Z ∈ T, MvPolynomial.eval Z P = 0) →
    ∀ Z, AbelianHeightsNs112 s.H s.μ Λ Z → MvPolynomial.eval Z P = 0) → ∀ a, q *ᵥ a ∈ contDef_50 s Λ → MatrixLinearNs1736 s Λ a

def IsPrimeCoprimeIffPred : Prop := ∀ (D : PolynomialRingsNs280) (p : ℕ), p.Prime → ∀ y ∈ D.X, ∀ t : IsPolynomialRingsEqPred490 D.n ℤ, MatrixLinearNs806.CoreArithmeticNs3214 D y (submoduleDef_248 t) → ∃ θ N, Nat.Coprime N p ∧ CoreArithmeticNs3762.ArtinGaloisNs3002 D D N θ ∧
  θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 t)} ∧ ∀ m : ℕ, 0 < m → ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0
def IsArtinGaloisIffPred20 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ (P : ArtinGaloisNs1088 e) b γ η j (t : IsPolynomialRingsEqPred490 D.n ℤ), ComplexAnalyticNs18 P b γ → MatrixLinearNs2128 P γ η j → MatrixLinearNs806.CoreArithmeticNs3214 D P.y (submoduleDef_248 t) →
  η *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def ArtinGaloisStruct616 : Prop := ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ι ι' κ : Type) [Fintype ι] [Fintype ι'] [Fintype κ]
  (G : (ι → 𝕜) × (ι' → 𝕜) → κ → 𝕜) G' (φ : ℕ → (ι → 𝕜) → ι' → 𝕜) (ε : ℕ → NNReal) (r : ℝ), 0 < r → HasStrictFDerivAt (𝕜 := 𝕜) G G' 0 →
  Function.Injective G' → Tendsto ε atTop (𝓝 0) → (∀ n, LipschitzOnWith (ε n) (φ n) (Metric.ball 0 r) ∧ ‖φ n 0‖ ≤ ε n) →
  (∀ I : Option ι → κ, ∃ R : MvPolynomial (Option ι) 𝕜, R ≠ 0 ∧ ∀ n, ∀ z ∈ Metric.ball 0 r,
    MvPolynomial.eval (G (z, φ n z) ∘ I) R = 0) → ∃ n n', n ≠ n' ∧ ∃ z ∈ Metric.ball 0 r, φ n =ᶠ[𝓝 z] φ n'
def IsMatrixLinearExistsPred190 : Prop := IsPrimePrimeExistsPred fun {_ C p _} e _ => ∀ (P : ArtinGaloisNs1088 e) h, SchemesCurvesNs922 P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    MatrixLinearProductsNs P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → CoreArithmeticNs3162 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i y a = (ev (G a)).1
def IsMatrixLinearIffPred124 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ U t Λ (P : ArtinGaloisNs1088 e) b γ η j, GeneralPosition D U t P.y → IsMvpolyPolyMatrixExistsPred106 U t Λ P → ComplexAnalyticNs18 P b γ → MatrixLinearNs2128 P γ η j →
  η *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) → (∀ a ∈ U, η *ᵥ coreArithmeticDef_2748 p a ∈ Submodule.span (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ contDef_50 e.toPolynomialRingsNs1658 Λ → MatrixLinearNs1736 e.toPolynomialRingsNs1658 Λ a
def IsArtinGaloisEqPred896 : Prop := IsMatrixLinearExistsPred648 → MvpolyPolyAnalyticStruct4 → IsCoreArithmeticExistsPred52 → CoreArithmeticNs1694 → IsPolynomialRingsExistsPred156 → IsPolynomialRingsEventuallyPred30 → IsMvpolyPolyFinrankExistsPred30 → IsPolynomialRingsExistsPred68 → MatrixStruct18 → NcardNormAbsStruct → IsMatrixLinearExistsPred190 → ArtinGaloisStruct616 → IsMvpolyPolyExistsPred252 → IsMatrixLinearIffPred124
def IsAbelianHeightsExistsPred2 : Prop := IsMatrixLinearPropPred30 fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ) → e.WittSubspaceNs24 ⊤ ϱ →
  e.LinearRecurrenceNs20 ϱ b → e.LinearRecurrenceNs20 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ contDef_50 e.toPolynomialRingsNs1658 Λ → a ∈ contDef_50 e.toPolynomialRingsNs1658 Λ) →
  (∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ) ∧ ∃ h_step_hyp_29182, e.WittSubspaceNs24 Λ h_step_hyp_29182 ∧ ∀ g, e.LinearRecurrenceNs20 ϱ g → e.LinearRecurrenceNs20 h_step_hyp_29182 g
def IsArtinGaloisEqPred976 : Prop := MatrixLinearNs1452.MvpolyPolyStruct108 → MatrixStruct18 → IsArtinGaloisIffPred64 → IsArtinGaloisIffPred20 → IsMatrixLinearIffPred124 → IsAbelianHeightsExistsPred2 → IsSubmoduleExistsPred108

def ArtinGaloisNs2100 (B : ℝ) (x : ℂ) : Prop := ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 B d ∧ CombinatoricsGraphNs186 B (d * x)
def IsMatrixDetCardExistsPred : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → Lie.ConvexMeasureNs18 D.L → CoreArithmeticNs3740.ArtinGaloisNs72 D
def IsArtinGaloisEventuallyPred2 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (s : PolynomialRingsNs1658) K N (g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N) x y E (σ : ℂ ≃+* ℂ) u M S Z w w', Top.IsMvpolyPolyMvpolyExistsPred18 D → 0 < M →
  3 ∣ M → g.ArtinGaloisNs2186 x y E → (∀ r, σ (x r) = x r) → σ (C.ζ 3) = C.ζ 3 → C.SchemesCurvesNs244 σ y y u → MatrixLinearNs806.ConvexMeasureGenNs D M S →
  CoreArithmeticNs1946 s E Z w → CoreArithmeticNs1946 s E (σ ∘ Z) w' →
  (∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S) → ∀ᶠ z in 𝓝 (0 : ℂ), w' z ∈ MatrixLinearNs2372.F.IsAbsExistsPred156 (C.IsMatrixLinearExistsPred124 σ u M) S
def IsArtinGaloisMemPred44 (S : WittSubspaceNs1120) : Prop := ∀ D (g : CoreArithmeticNs3436 D (S.C D)), Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ a ∈ g.𝒢, ∀ x y E U t (σ : ℂ ≃+* ℂ), a.ArtinGaloisNs2186 x y E → GeneralPosition D U t y →
  (∀ r, σ (x r) = x r) → ∀ z ∈ E.mulVec '' convexMeasureDef_320 D U t y, σ ∘ z ∈ E.mulVec '' convexMeasureDef_320 D U t y
def IsMatrixLinearExistsPred574 : Prop := ∀ d J : ℕ, ∃ c : ℕ, ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, CombinatoricsGraphNs186 X (P.coeff μ)) → (∀ i, ArtinGaloisNs2100 X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → ArtinGaloisNs2100 (X ^ c) (φ.coeff ν)
structure LinearRecurrenceNs106 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (s : PolynomialRingsNs1658) {K N} (g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N) (x : g.R →+* ℂ) {d : ℕ}
    (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin d) ℂ)) : Prop where
  pt : (∀ r, (ψ r).constantCoeff = x r) ∧ ∀ a, ψ (g.o a) = .C (x (g.o a))
  low : AbelianHeightsNs112 s.H s.μ ⊤ W ∧ ∀ i, (W i).constantCoeff = 0
  has_deriv_eq_lem_8 : ∃ Y : CoreArithmeticNs1920 s.s.N (MvPowerSeries (Fin d) ℂ), Y.map MvPowerSeries.constantCoeff = 1 ∧ CoreArithmeticNs3732 s.H s.μ (Y * ex s.H W) ∧
    ∀ δ : Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ),
      Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
def IsInjCoeffExistsPred : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (s : PolynomialRingsNs1658) K N (g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N) x y E Λ (q c : CoreArithmeticNs1920 s.s.N ℂ) n δ, g.ArtinGaloisNs2186 x y E → Lie.MatrixLinearNs34 s.H.L q →
  CoreArithmeticNs3732 s.H s.μ q → CoreArithmeticNs3762.ArtinGaloisNs3002 D D n δ → CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ y = y → E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ = c * E → ∃ (I : Fin (matrixDef_2 s Λ) → _) (ψ ψ' : _)
    (W W' Z : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin (matrixDef_2 s Λ)) ℂ)),
    LinearRecurrenceNs106 s g x ψ W ∧ LinearRecurrenceNs106 s g x ψ' W' ∧ (∀ i, ψ (g.f (I i)) = .C (x (g.f (I i))) + .X i) ∧ AbelianHeightsNs112 s.H s.μ Λ Z ∧
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec ∧
    CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ CoreArithmeticNs3732 s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
    ∀ R : MvPolynomial (Fin (C.r 3) ⊕ Fin (C.r 3)) ℂ, MatrixLinearNs556 s Λ (q * E) {z | MvPolynomial.eval (Sum.elim (MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) g.i z)
      (MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) g.i (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ z))) R = 0} → MvPolynomial.aeval (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)) R = 0
def IsPolynomialRingsLePred8 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (s : PolynomialRingsNs1658) K N (g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ,
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → LinearRecurrenceNs106 (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → ArtinGaloisNs2100 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → ArtinGaloisNs2100 (X ^ c) ((W i).coeff ν)
def IsInjCoeffExistsPred2 : Prop := ∀ s : PolynomialRingsNs1658, (∀ a : IsPolynomialRingsEqPred490 s.s.N ℂ, (∀ Z, AbelianHeightsNs112 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  ∃ c : ℕ, ∀ (X : ℝ) Λ (q : CoreArithmeticNs1920 s.s.N ℂ) (W Z : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin (matrixDef_2 s Λ)) ℂ)), 2 ≤ X → Lie.MatrixLinearNs34 s.H.L q → AbelianHeightsNs112 s.H s.μ ⊤ W →
    AbelianHeightsNs112 s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 X ((W i).coeff ν)) →
    (∃ L : CoreArithmeticNs1920 s.s.N ℂ, (∀ i j, ArtinGaloisNs2100 (X ^ c) (L i j)) ∧ ∀ a, MatrixLinearNs1736 s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 X ((Z i).coeff ν)) → ∀ i j, ArtinGaloisNs2100 (X ^ c) (q i j))
def FinrankCardStruct (S : WittSubspaceNs1120) : Prop := ∀ D (g : CoreArithmeticNs3436 D (S.C D)), Top.IsMvpolyPolyMvpolyExistsPred18 D → CoreArithmeticNs3740.ArtinGaloisNs72 D → ∃ c : ℕ, ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.ArtinGaloisNs2186 x y E →
  (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → GeneralPosition D U t y → D.SchemesCurvesNs30 U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → CoreArithmeticNs1920 g.s.N ℂ,
    (∀ l i j, ArtinGaloisNs2100 ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' convexMeasureDef_320 D U t y ↔ ∀ l, L l *ᵥ z = 0
def IsArtinGaloisEqPred2254 : Prop := ∀ S, PolynomialRingsNs606.IsCardExistsPred134 S → PolynomialRingsNs606.artinGaloisDef_446 → IsAbsExistsPred252 → IsPolynomialRingsExistsPred156 → IsPolynomialRingsEventuallyPred30 → IsArtinGaloisExistsPred88 → IsArtinGaloisIffPred64 → IsMatrixLinearExistsPred574 → IsInjCoeffExistsPred → IsPolynomialRingsLePred8 → IsInjCoeffExistsPred2 → FinrankCardStruct S
def FinrankStruct40 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ∃ c : ℕ, ∀ (x : κ → ℂ) (k : H.AlgClosureLoc10) (X : ℝ),
  FiniteDimensional ℚ k → 2 ≤ X → (∀ i, x i ∈ k ∧ ArtinGaloisNs2100 X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.AlgClosureLoc10), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ ArtinGaloisNs2100 ((Module.finrank ℚ k + X) ^ c) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def IsArtinGaloisExistsPred68 : Prop := ∀ s : PolynomialRingsNs1658, ∃ c r : ℕ, ∀ (k : H.AlgClosureLoc10) (X : ℝ) (L : Fin 2 → CoreArithmeticNs1920 s.s.N ℂ) Λ, ∀ q ∈ MatrixLinearNs1452.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, ArtinGaloisNs2100 X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  CoreArithmeticNs3732 s.H s.μ q → (∀ z, q *ᵥ z ∈ contDef_50 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.AlgClosureLoc10) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ ArtinGaloisNs2100 ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ MatrixLinearNs1452.G s.H ⊤ (Subring.closure (Set.range b)), CoreArithmeticNs3732 s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ contDef_50 s Λ ↔ ∀ l, L l *ᵥ z = 0
def IsDiscrFinrankLogExistsPred18 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (k : H.AlgClosureLoc10) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ ArtinGaloisNs2100 X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : ArtinGaloisNs2550 p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def IsArtinGaloisEqPred14 : Prop := ∀ S, Top.MvpolyPolyIdealStruct148 → MatrixLinearNs1452.MvpolyPolyStruct108 → IsNcardAbsExistsPred22 → IsCoreArithmeticExistsPred112 → IsFinrankExistsPred178 → CoreArithmeticNs1734.IsArtinGaloisExistsPred504 → IsCoreArithmeticExistsPred52 → IsCoreArithmeticExistsPred470 → IsMatrixDetCardExistsPred → IsArtinGaloisExistsPred88 → IsArtinGaloisMemPred44 S → FinrankCardStruct S → IsArtinGaloisExistsPred68 → IsDiscrFinrankLogExistsPred18 → IsArtinGaloisEqPred1066 S
def IsArtinGaloisEqPred2156 : Prop := ∀ S, CoreArithmeticNs3740.IsLogCardExistsPred10 S → H.MatrixLinearNs2598 → IsZetaLseriesExistsPred2 → IsMatrixDetCardExistsPred → IsMvpolyPolyFinrankExistsPred30 → MatrixLinearNs796 S

end PureShimura.CoreArithmeticNs1968
