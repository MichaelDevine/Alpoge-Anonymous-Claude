import Proofs.PolynomialRings.VPolynomialRingsNs2010
import Proofs.WittSubspace.KMvpolyPoly42

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H
open MvPolynomial W V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)

section
variable {κ : Type} [Fintype κ]
abbrev complexAnalyticDef_58 (v : κ → ℂ) : MvPolynomial κ MvpolyPolyStruct30 →+* ℂ := eval₂Hom MvpolyPolyStruct30.subtype v
abbrev sum_eq_lem_1098 (σ : ℂ ≃+* ℂ) (v : κ → ℂ) : MvPolynomial κ MvpolyPolyStruct30 →+* ℂ := eval₂Hom (σ.toRingHom.comp MvpolyPolyStruct30.subtype) v
def MatrixLinearNs466 (B : ℝ) (Q : ℕ) (f : MvPolynomial κ MvpolyPolyStruct30) : Prop := f.totalDegree ≤ Q ∧ ∀ σ v, ‖sum_eq_lem_1098 σ v f‖ ≤ Real.exp B * (1 + ‖v‖) ^ Q
def CombinatoricsGraphNs884 (B : ℝ) (k : ℕ) (a : ℂ) (x : κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ MvpolyPolyStruct30), P.Monic ∧ P.eval₂ (complexAnalyticDef_58 x) a = 0 ∧
  ∀ σ v t, P.eval₂ (sum_eq_lem_1098 σ v) t = 0 → ‖t‖ ≤ Real.exp B * (1 + ‖v‖) ^ k
end
def IsMvpolyPolyFinrankIffPred2 : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Q k k' : ℕ) (B : ℝ)
  (a a' p h : MvPolynomial κ MvpolyPolyStruct30) (b b' : Λ → MvPolynomial κ MvpolyPolyStruct30), Fintype.card κ ≤ n → Fintype.card Λ ≤ Q → k ≤ Q → 0 < k → 0 ≤ B →
  AlgebraicIndependent AlgebraicNumbers (ω ∘ j) → (∀ o, ArtinGaloisNs2632 Q (ω ∘ j) (ω o) ∧ CombinatoricsGraphNs884 B Q (ω o) (ω ∘ j)) → MatrixLinearNs466 B Q a → MatrixLinearNs466 B Q a' → complexAnalyticDef_58 ω a' ≠ 0 →
  complexAnalyticDef_58 ω p ≠ 0 → (∀ l, MatrixLinearNs466 B Q (b l) ∧ MatrixLinearNs466 B Q (b' l) ∧ complexAnalyticDef_58 ω (b' l) ≠ 0) →
  (∀ i, ∃ l l', complexAnalyticDef_58 ω (b l') ≠ 0 ∧ (complexAnalyticDef_58 ω (b l') / complexAnalyticDef_58 ω (b' l') - complexAnalyticDef_58 ω (b l) / complexAnalyticDef_58 ω (b' l)) * ω (j i) = complexAnalyticDef_58 ω (b l') / complexAnalyticDef_58 ω (b' l')) →
  (∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ PolynomialRingsNs2010 ω, complexAnalyticDef_58 v a' ≠ 0 → complexAnalyticDef_58 v p ≠ 0 → ∀ ρ : ℝ, 1 ≤ ρ →
    (∀ l, complexAnalyticDef_58 v (b' l) ≠ 0 ∧ ‖complexAnalyticDef_58 v (b l) / complexAnalyticDef_58 v (b' l)‖ ≤ ρ) →
      ‖complexAnalyticDef_58 v a / complexAnalyticDef_58 v a'‖ ^ N * ‖complexAnalyticDef_58 v p‖ ≤ K * ρ ^ (k * N + k') * ‖complexAnalyticDef_58 v h‖) →
  ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((Q + B + 2) ^ c) d ∧ Le ((Q + B + 2) ^ c) k (d * (complexAnalyticDef_58 ω a / complexAnalyticDef_58 ω a'))
    fun o : Option Λ => o.elim 1 fun l => complexAnalyticDef_58 ω (b l) / complexAnalyticDef_58 ω (b' l)
def artinGaloisDef_1592 {e : ℕ} (s : Fin (e + 1) → ℂ) (j : Fin e) : ℂ := s j.succ / s 0
def IsPolynomialRingsNeZeroPred46 : Prop := IsPolynomialRingsEqPred1054 fun c D _ M w z Δ => ∀ A (M' k : ℕ) a y, IsNcardAbsEqZeroPred z A → 0 < M' → M ∣ M' → D.ArtinGaloisNs1316 M' (w * k) a →
  MatrixLinearNs838 D.X (fun x (o : Option _) => o.elim (a x) (coreArithmeticDef_2880 z A x)) y → coreArithmeticDef_2880 z A y 0 ≠ 0 ∧ AlgebraicIndependent AlgebraicNumbers (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y)) ∧
    (IsIntegral (mvpolyPolyDef_32 (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y))) (a y / coreArithmeticDef_2880 z A y 0 ^ k) → ArtinGaloisNs2632 ((Δ + M' + k + 2) ^ c) (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y)) (a y / coreArithmeticDef_2880 z A y 0 ^ k) ∧
      Int (Set.univ : Set Unit) AlgebraicNumbers k (fun _ => a y / coreArithmeticDef_2880 z A y 0 ^ k) fun _ => (Fin.cons 1 (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y)) : Fin (deriv_eq_zero_lem D + 1) → ℂ))
def IsMvpolyPolyEqPred132 : Prop := IsMvpolyPolyValIffPred2 → IsPolynomialRingsNeZeroPred46

section
variable {e : ℕ} (q : Fin e → MvPolynomial (Fin e) MvpolyPolyStruct30) (x : Fin e → ℂ)
def IsPolynomialRingsEqZeroPred (f : Fin e → ℂ) : Prop := ∀ j, complexAnalyticDef_58 (x + Pi.single j (f j)) (q j) = 0
def MatrixLinearNs1324 (B : ℝ) (w : ℕ) (a : ℂ) : Prop := (∀ O : ValuationSubring ℂ, ∃ f, IsPolynomialRingsEqZeroPred q x f ∧ a * (∏ j, f j) ^ w ∈ O) ∧
  ∀ φ : ℂ ≃+* ℂ, ∃ f, IsPolynomialRingsEqZeroPred q x f ∧ ‖φ (a * (∏ j, f j) ^ w)‖ ≤ Real.exp B
end
def IsNormSumProdLtPred : Prop := ∀ (D : PolynomialRingsNs280) (M w : ℕ) β (s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ) a (𝒰 : Set _) (N : ℕ), 0 < M → 3 ∣ M → ComplexAnalyticNs18 D β →
  (∀ j, D.ArtinGaloisNs1316 M w (s · j)) → D.ArtinGaloisNs1316 M w a → IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) 𝒰 →
  (∀ y ∈ D.X, ∀ l : ℂ, l • s y ∈ 𝒰 → deriv_dvd_lem D β s y ≠ 0) → ∃ K ≥ 0, ∀ y ∈ D.X, ∀ ψ : (Fin (deriv_eq_zero_lem D) → ℂ) → Fin (deriv_eq_zero_lem D) → ℂ, s y 0 ≠ 0 →
    ψ 0 = artinGaloisDef_1592 (s y) → DifferentiableOn ℂ ψ (Metric.ball 0 1) → (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) →
      ‖a y‖ ^ (N * (deriv_eq_zero_lem D + 1)) * ‖s y 0 ^ (deriv_eq_zero_lem D + 1) * (fderiv ℂ ψ 0).det‖ ^ (w * (N + 1) * (deriv_eq_zero_lem D + 1) + 1) ≤
        K * ‖deriv_dvd_lem D β s y‖ ^ (w * (N + 1) * (deriv_eq_zero_lem D + 1))
def IsPolynomialRingsEqPred1484 : Prop := IsMvpolyPolyValIffPred2 → CoreArithmeticNs3740.IsCompactEventuallyPred → IsDiffOnDiffDetExistsPred → IsNormSumProdLtPred

end PureShimura.PolynomialRingsNs1568.H
