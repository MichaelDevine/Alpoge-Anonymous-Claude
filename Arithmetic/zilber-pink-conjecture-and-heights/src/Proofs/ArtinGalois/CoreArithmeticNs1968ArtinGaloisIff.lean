import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs606PolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs1968CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968
open Matrix PureShimura.CoreArithmeticNs1734 Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs)
open W (CombinatoricsGraphNs186)
def IsArtinGaloisIffPred6 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 16)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ (P : ArtinGaloisNs1088 e) b γ η j (t : IsPolynomialRingsEqPred490 D.n ℤ), ComplexAnalyticNs18 P b γ → MatrixLinearNs2128 P γ η j → MatrixLinearNs806.CoreArithmeticNs3214 D P.y (submoduleDef_248 t) →
  η *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def IsInjCoeffSumExistsPred : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ C p _} e _ => ∀ (P : ArtinGaloisNs1088 e) h, SchemesCurvesNs922 P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    MatrixLinearProductsNs P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → CoreArithmeticNs3162 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i y a = (ev (G a)).1
def IsSubmoduleExistsPred68 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 17)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ U t Λ (P : ArtinGaloisNs1088 e) b γ η j, GeneralPosition D U t P.y → IsMvpolyPolyMatrixExistsPred106 U t Λ P → ComplexAnalyticNs18 P b γ → MatrixLinearNs2128 P γ η j →
  η *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) → (∀ a ∈ U, η *ᵥ coreArithmeticDef_2748 p a ∈ Submodule.span (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ contDef_50 e.toPolynomialRingsNs1658 Λ → MatrixLinearNs1736 e.toPolynomialRingsNs1658 Λ a
def IsArtinGaloisEqPred1826 : Prop := IsPrimeCoprimeAbsExistsPred2 → IsArtinGaloisIffPred130 → IsCoreArithmeticExistsPred36 → IsIdealExistsPred10 → IsPolynomialRingsExistsPred156 → IsPolynomialRingsEventuallyPred30 → IsMvpolyPolyFinrankExistsPred30 → IsPolynomialRingsExistsPred68 → IsCoreArithmeticIffPred40 → IsCoreArithmeticExistsPred262 → IsInjCoeffSumExistsPred → ArtinGaloisStruct616 → IsMvpolyPolyExistsPred252 → IsSubmoduleExistsPred68
def IsArtinGaloisExistsPred126 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ) → e.WittSubspaceNs24 ⊤ ϱ →
  e.LinearRecurrenceNs20 ϱ b → e.LinearRecurrenceNs20 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ contDef_50 e.toPolynomialRingsNs1658 Λ → a ∈ contDef_50 e.toPolynomialRingsNs1658 Λ) →
  (∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ) ∧ ∃ h_step_hyp_29182, e.WittSubspaceNs24 Λ h_step_hyp_29182 ∧ ∀ g, e.LinearRecurrenceNs20 ϱ g → e.LinearRecurrenceNs20 h_step_hyp_29182 g
def IsArtinGaloisEqPred654 : Prop := MatrixLinearNs1452.IsAbsExistsPred212 → IsCoreArithmeticIffPred40 → IsArtinGaloisIffPred64 → IsArtinGaloisIffPred6 → IsSubmoduleExistsPred68 → IsArtinGaloisExistsPred126 → IsSubmoduleExistsPred56
def IsMvpolyPolyCoeffNeZeroPred2 : Prop := ∀ d J : ℕ, PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 d).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 J)) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, CombinatoricsGraphNs186 X (P.coeff μ)) → (∀ i, ArtinGaloisNs2100 X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → ArtinGaloisNs2100 (X ^ c) (φ.coeff ν)
def IsArtinGaloisLePred34 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (s : PolynomialRingsNs1658) K N (g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 C).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 s).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 d).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 J))))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) =>
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → LinearRecurrenceNs106 (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → ArtinGaloisNs2100 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → ArtinGaloisNs2100 (X ^ c) ((W i).coeff ν)
def IsInjCoeffEqZeroPred : Prop := ∀ s : PolynomialRingsNs1658, (∀ a : IsPolynomialRingsEqPred490 s.s.N ℂ, (∀ Z, AbelianHeightsNs112 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 s) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (X : ℝ) Λ (q : CoreArithmeticNs1920 s.s.N ℂ) (W Z : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin (matrixDef_2 s Λ)) ℂ)), 2 ≤ X → Lie.MatrixLinearNs34 s.H.L q → AbelianHeightsNs112 s.H s.μ ⊤ W →
    AbelianHeightsNs112 s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 X ((W i).coeff ν)) →
    (∃ L : CoreArithmeticNs1920 s.s.N ℂ, (∀ i j, ArtinGaloisNs2100 (X ^ c) (L i j)) ∧ ∀ a, MatrixLinearNs1736 s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 X ((Z i).coeff ν)) → ∀ i j, ArtinGaloisNs2100 (X ^ c) (q i j))
def IsFinrankAbsIffPred (S : WittSubspaceNs1120) : Prop := ∀ D (g : CoreArithmeticNs3436 D (S.C D)), Top.IsMvpolyPolyMvpolyExistsPred18 D → CoreArithmeticNs3740.ArtinGaloisNs72 D → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 g))) (PureShimuraBounds.Y.convex_measure_le_lem_54 3) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.ArtinGaloisNs2186 x y E →
  (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → GeneralPosition D U t y → D.SchemesCurvesNs30 U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → CoreArithmeticNs1920 g.s.N ℂ,
    (∀ l i j, ArtinGaloisNs2100 ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' convexMeasureDef_320 D U t y ↔ ∀ l, L l *ᵥ z = 0
def IsArtinGaloisEqPred1290 : Prop := ∀ S, PolynomialRingsNs606.IsMvpolyPolyCoeffLePred12 S → PolynomialRingsNs606.IsPolynomialRingsExistsPred404 → IsAbsExistsPred148 → IsPolynomialRingsExistsPred156 → IsPolynomialRingsEventuallyPred30 → IsArtinGaloisExistsPred88 → IsArtinGaloisIffPred64 → IsMvpolyPolyCoeffNeZeroPred2 → IsInjCoeffExistsPred → IsArtinGaloisLePred34 → IsInjCoeffEqZeroPred → IsFinrankAbsIffPred S
def IsFinrankIffPred2 : Prop := ∀ s : PolynomialRingsNs1658, PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 s) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 s) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (r : ℕ) => ∀ (k : H.AlgClosureLoc10) (X : ℝ) (L : Fin 2 → CoreArithmeticNs1920 s.s.N ℂ) Λ, ∀ q ∈ MatrixLinearNs1452.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, ArtinGaloisNs2100 X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  CoreArithmeticNs3732 s.H s.μ q → (∀ z, q *ᵥ z ∈ contDef_50 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.AlgClosureLoc10) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ ArtinGaloisNs2100 ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ MatrixLinearNs1452.G s.H ⊤ (Subring.closure (Set.range b)), CoreArithmeticNs3732 s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ contDef_50 s Λ ↔ ∀ l, L l *ᵥ z = 0
def IsDiscrFinrankLogExistsPred36 : Prop := ∀ n : ℕ, PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 n) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (k : H.AlgClosureLoc10) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ ArtinGaloisNs2100 X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : ArtinGaloisNs2550 p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def IsArtinGaloisEqPred264 : Prop := ∀ S, PureShimuraBounds.CoreArithmeticNs3352.IsCoreArithmeticEqPred1290 → MatrixLinearNs1452.IsAbsExistsPred212 → IsNcardAbsExistsPred22 → IsCoreArithmeticExistsPred110 → IsIdealExistsPred2 → CoreArithmeticNs1734.IsCoreArithmeticExistsPred260 → IsCoreArithmeticExistsPred36 → IsCoreArithmeticExistsPred286 → IsMatrixDetCardExistsPred → IsArtinGaloisExistsPred88 → IsArtinGaloisMemPred44 S → IsFinrankAbsIffPred S → IsFinrankIffPred2 → IsDiscrFinrankLogExistsPred36 → IsDiscrFinrankLogExistsPred4 S
end PureShimura.CoreArithmeticNs1968
