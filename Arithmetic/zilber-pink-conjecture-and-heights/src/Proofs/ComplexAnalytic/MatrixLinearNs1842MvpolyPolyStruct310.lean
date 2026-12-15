import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)

section
variable {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure MvpolyPolyStruct310 (S : Set (WittSubspaceNs134 G d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) (f : complexAnalyticDef_90 G → complexAnalyticDef_90 G') (π : Γ →* IsMultiplicativeSpectrumPoint G') (R : ℝ) : Prop where
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ f Set.univ
  mem : ∀ p ∈ S, ‖p.1‖ ≤ R → f p.2.1 ∈ ArtinGaloisNs2080 G'
  zmod_eq_lem_226 : ∀ γ : Γ, ∀ p ∈ S, f (complexAnalyticDef_36 γ.1 p.2.1) = complexAnalyticDef_36 (π γ) (f p.2.1)
structure MvpolyPolyStruct392 (h : MvPolynomial (Option d) ℂ) (S : Set (WittSubspaceNs134 G (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) (X s : ℝ)
    (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → TensorLiouvilleUltraNs G e) (convex_measure_exists_lem_240 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ MatrixLinearNs4, eval (convex_measure_eq_lem_4730 s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  matrix_linear_le_of_matrix_lem_2 : ∀ i, MatrixLinearNs118 S s y (β i)
  all : ∀ β', MatrixLinearNs118 S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ MatrixLinearNs4, β' u = IsAbsEqPred26 γ (β i u)
  monoAbsDef : ∀ u ∈ MatrixLinearNs4, ∀ q, (convex_measure_eq_lem_4730 s y u, q) ∈ S → ∃ β', MatrixLinearNs118 S s y β' ∧ β' u = q
  convex_measure_exists_lem_240 : ∀ i, 0 < convex_measure_exists_lem_240 i ∧ (convex_measure_exists_lem_240 i : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β i (u + convex_measure_exists_lem_240 i) = IsAbsEqPred26 (T i).1 (β i u)
end
def IsMvpolyPolyExpExistsPred6 : Prop := ∃ c : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (WittSubspaceNs134 G (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) (f : complexAnalyticDef_90 G → complexAnalyticDef_90 G') (π : Γ →* IsMultiplicativeSpectrumPoint G'), 2 ≤ X → PolynomialRingsNs10 X h →
  MvPolynomial.X none ∣ h → AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ → IsConnected S → IsCardExistsPred20 X S Γ → MvpolyPolyStruct310 S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β convex_measure_exists_lem_240 T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → TensorLiouvilleUltraNs G e) (a : MatrixLinearNs2678 G') (k : ℕ),
    MvpolyPolyStruct392 (mvpolyPolyMvpolyDef_446 h) S Γ X s y n β convex_measure_exists_lem_240 T ∧ (∀ u ∈ MatrixLinearNs4, ‖convex_measure_eq_lem_4730 s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.IsAnalyticLtPred ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → IsExpAbsExistsPred (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, CoreArithmeticNs908 MatrixLinearNs42 k a (a.map (complexAnalyticDef_36 (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : complexAnalyticDef_90 G' → complexAnalyticDef_90 G''), AnalyticOnNhd ℂ F (ArtinGaloisNs2080 G') → Set.MapsTo F (ArtinGaloisNs2080 G') (ArtinGaloisNs2080 G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end OptimalSubvarieties.MatrixLinearNs1842
