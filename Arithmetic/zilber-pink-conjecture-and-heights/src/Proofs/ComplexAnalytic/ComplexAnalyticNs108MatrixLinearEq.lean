import Proofs.ComplexAnalytic.ComplexAnalyticNs108AbelianHeightsNs314
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
abbrev matrix_linear_eq_lem_80 := unitInterval

def IsMvpolyPolyContMemPred : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → TensorLiouvilleUltraNs g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def IsCoreArithmeticExistsPred514 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → TensorLiouvilleUltraNs g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def IsPolynomialRingsEqPred164 : Prop := MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred2 → IsCoreArithmeticExistsPred514
def CombinatoricsGraphNs332 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)),
  ConvexMeasureNs1758 h S → (∀ (f : C(matrix_linear_eq_lem_80, d → ℂ)) q, (∀ t, eval (f t) h ≠ 0) → (f 0, q) ∈ S →
      ∃ c : C(matrix_linear_eq_lem_80, Φ), c 0 = q ∧ ∀ t, (f t, c t) ∈ S) ∧
    ∀ (H : C(matrix_linear_eq_lem_80 × matrix_linear_eq_lem_80, d → ℂ)) (a c : C(matrix_linear_eq_lem_80, Φ)), (∀ x, eval (H x) h ≠ 0) → (∀ s, H (s, 1) = H (0, 1)) →
      a 0 = c 0 → (∀ s, (H (s, 0), a s) ∈ S) → (∀ t, (H (0, t), c t) ∈ S) →
      ∃ c' : C(matrix_linear_eq_lem_80, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H (1, t), c' t) ∈ S
def IsDerivBijExistsPred2 : Prop := ∀ (P : Set ℂ) (ρ : ℝ), P.Finite → IsMvpolyPolyNormEqZeroPred P ρ → ∃ r : ℂ → ℂ, ContinuousOn r Pᶜ ∧ r 0 = 0 ∧
  ∀ t, t ∉ P → r t ∈ IsConvexMeasureLePred100 P ρ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s : ℝ) * t + s * r t ∉ P
def PolynomialRingsStruct36 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b o o' : d → ℂ) (ρ : ℝ) (q q' : Φ), ConvexMeasureNs1758 h S → (polynomial_rings_eq_lem_776 h b o).Finite → IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 h b o) ρ →
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ IsConvexMeasureLePred100 (polynomial_rings_eq_lem_776 h b o) ρ, t ∉ polynomial_rings_eq_lem_776 h b ((1 - s) • o + s • o')) →
  JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q') → JoinedIn (matrix_linear_eventually_lem_124 S b o' (IsConvexMeasureLePred100 (polynomial_rings_eq_lem_776 h b o) ρ)) (0, q) (0, q')
def IsComplexAnalyticEqPred108 : Prop := CombinatoricsGraphNs332 → IsDerivBijExistsPred2 → PolynomialRingsStruct36
def IsMatrixLinearEqPred1560 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b : d → ℂ), eval b h ≠ 0 →
  (∀ o, (polynomial_rings_eq_lem_776 h b o).Finite ∧ (polynomial_rings_eq_lem_776 h b o).ncard ≤ h.totalDegree) ∧ ∃ D : MvPolynomial d ℂ, D ≠ 0 ∧
    D.totalDegree ≤ 4 * (h.totalDegree + 1) ^ 2 ∧ ∀ o, eval o D ≠ 0 → ConvexMeasureNs2124 h b o
def IsPolyDiffExistsPred : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b o₁ : d → ℂ), eval b h ≠ 0 →
  (∀ o, (polynomial_rings_eq_lem_776 h b o).Finite) → ConvexMeasureNs2124 h b o₁ → ∃ ρ : ℝ, ∃ ε > 0, ∀ o ∈ ball o₁ ε, IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 h b o) ρ ∧
    ∀ o' ∈ ball o₁ ε, ∀ t ∈ IsConvexMeasureLePred100 (polynomial_rings_eq_lem_776 h b o) ρ, t ∉ polynomial_rings_eq_lem_776 h b o'
def MvpolyPolyStruct50 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h D : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b : d → ℂ) (q q' : Φ), ConvexMeasureNs1758 h S → eval b h ≠ 0 → (∀ o, eval o D ≠ 0 → ConvexMeasureNs2124 h b o) →
  ∀ o o', eval o D ≠ 0 → eval o' D ≠ 0 →
    JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q') → JoinedIn (matrix_linear_eventually_lem_124 S b o' Set.univ) (0, q) (0, q')
def IsComplexAnalyticEqPred142 : Prop := MatrixLinearNs1428.MvpolyPolyAbsStruct10 → IsMatrixLinearEqPred1560 → IsPolyDiffExistsPred → PolynomialRingsStruct36 → MvpolyPolyStruct50
def MvpolyPolyAbsStruct36 : Prop := ∀ (d : Type) [Fintype d] (D : MvPolynomial d ℂ) (b w : d → ℂ) (r : ℝ), D ≠ 0 →
  IsPreconnected (ball w r ∩ {x | eval (x - b) D ≠ 0}) ∧ Dense {x : d → ℂ | eval (x - b) D ≠ 0}
def MvpolyPolyContStruct6 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b w : d → ℂ) (r : ℝ) (σ : (d → ℂ) → Φ), ConvexMeasureNs1758 h S → eval b h ≠ 0 → 0 < r → ContinuousOn σ (ball w r) →
  (∀ x ∈ ball w r, (x, σ x) ∈ S) → ∃ q, ∀ᶠ x in 𝓝 w, JoinedIn (matrix_linear_eventually_lem_124 S b (x - b) Set.univ) (1, σ x) (0, q)
def IsComplexAnalyticEqPred282 : Prop := CombinatoricsGraphNs332 → IsMatrixLinearEqPred1560 → MvpolyPolyContStruct6
def IsMvpolyPolyNeZeroPred28 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (b o : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → IsPreconnected S → (∀ o, eval o D ≠ 0 → ConvexMeasureNs2124 h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q')
def IsComplexAnalyticEqPred56 : Prop := MatrixLinearNs1428.CoreArithmeticNs2978 → MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4 → MvpolyPolyStruct50 → MvpolyPolyAbsStruct36 → MvpolyPolyContStruct6 → IsMvpolyPolyNeZeroPred28

def AnalyticZeroFree : Prop := ∀ (X Y : Type) (r : X → X → Prop) (r' : Y → Y → Prop) (k m : ℕ) (a b c : X),
  (k ≤ m → r b b → CoreArithmeticNs908 r k a b → CoreArithmeticNs908 r m a b) ∧ (CoreArithmeticNs908 r k a b → CoreArithmeticNs908 r m b c → CoreArithmeticNs908 r (k + m) a c) ∧
  ((∀ x y, r x y → r y x) → CoreArithmeticNs908 r k a b → CoreArithmeticNs908 r k b a) ∧ (r a b ↔ CoreArithmeticNs908 r 1 a b) ∧
  (∀ f : X → Y, (∀ x y, r x y → r' (f x) (f y)) → CoreArithmeticNs908 r k a b → CoreArithmeticNs908 r' k (f a) (f b)) ∧
  (CoreArithmeticNs908 (CoreArithmeticNs908 r k) m a b → CoreArithmeticNs908 r (m * k) a b)
def IsLogNcardNormLePred : Prop := ∀ (P : Set ℂ) (a u : ℂ) (η L x : ℝ) (k : ℕ), P.Finite → P.Nonempty → ‖u‖ = 1 → 0 < η →
  (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im| ∧ ‖p - a‖ ≤ L) → 0 ≤ x → x ≤ L →
  100 * P.ncard * Real.log (2 + L / η) ≤ k → CoreArithmeticNs908 (CoreArithmeticNs586 P) k a (a + x * u)
def MeasurableExpNormStruct : Prop := ∃ C : ℕ, ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → IsMvpolyPolyNormEqZeroPred P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ IsConvexMeasureLePred100 P ρ → C * Y ^ 2 ≤ k → CoreArithmeticNs908 (CoreArithmeticNs586 P) k t 0
def IsComplexAnalyticEqPred66 : Prop := AnalyticZeroFree → IsLogNcardNormLePred → MeasurableExpNormStruct
def IsMatrixLinearExistsPred296 : Prop := ∀ (G X : Type) [Group G] [MulAction G X] (r : X → X → Prop) (F CoreArithmeticNs1748 : Set X) (T : Finset X) (k : ℕ)
  (f₀ : X), (∀ x, r x x) → (∀ x y, r x y → r y x) → (∀ (γ : G) x y, r x y → r (γ • x) (γ • y)) →
  (∀ γ : G, ∀ f ∈ F, γ • f ∈ F) → (∀ x ∈ CoreArithmeticNs1748, ∃ f ∈ F, CoreArithmeticNs908 r k x f) →
  (∀ f ∈ F, ∀ f' ∈ F, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ CoreArithmeticNs1748 ∧ y ∈ CoreArithmeticNs1748) f f') →
  (∀ f ∈ F, ∃ γ : G, γ • f ∈ T) → f₀ ∈ F →
  Submonoid.closure {γ : G | CoreArithmeticNs908 r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)} = ⊤ ∧
    ∀ f ∈ F, ∃ γ : G, CoreArithmeticNs908 r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f)
def IsPolynomialRingsEqPred986 : Prop := AnalyticZeroFree → IsMatrixLinearExistsPred296
def IsMvpolyPolyExistsPred26 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (b o : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → (polynomial_rings_eq_lem_776 h b o).Finite → (polynomial_rings_eq_lem_776 h b o).Nonempty →
  ∃ σ : ℂ × TensorLiouvilleUltraNs g e → ℂ → TensorLiouvilleUltraNs g e, let P := polynomial_rings_eq_lem_776 h b o
    let el : ℂ × TensorLiouvilleUltraNs g e → MatrixLinearNs2678 g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × TensorLiouvilleUltraNs g e → ℂ × TensorLiouvilleUltraNs g e → Prop := fun p q => CoreArithmeticNs586 P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ MatrixLinearNs42 (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, IsAbsEqPred26 γ p.2) (q.1, IsAbsEqPred26 γ q.2)) ∧
      ∀ γ ∈ Γ, MatrixLinearNs42 (el (p.1, IsAbsEqPred26 γ p.2)) ((el p).map (complexAnalyticDef_36 γ))) ∧
    ∀ A p q, JoinedIn (matrix_linear_eventually_lem_124 S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_linear_eventually_lem_124 S b o A ∧ y ∈ matrix_linear_eventually_lem_124 S b o A) p q
def IsComplexAnalyticEqPred154 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → IsMvpolyPolyContMemPred → IsCoreArithmeticExistsPred514 → IsMvpolyPolyExistsPred26
def IsMvpolyPolyExpExistsPred8 : Prop := ∃ C : ℕ, ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (b o : d → ℂ) (ρ Y : ℝ), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → (polynomial_rings_eq_lem_776 h b o).Finite →
  (polynomial_rings_eq_lem_776 h b o).Nonempty → IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 h b o) ρ → 1 ≤ Y → ((polynomial_rings_eq_lem_776 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  IsCardExistsPred20 Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : MatrixLinearNs2678 g) (k : ℕ), a.IsAnalyticLtPred ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | CoreArithmeticNs908 MatrixLinearNs42 k a (a.map (complexAnalyticDef_36 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', CoreArithmeticNs908 MatrixLinearNs42 k a a' ∧ a'.β a'.c = complexAnalyticDef_36 γ q.1
def IsComplexAnalyticEqPred296 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4 → AnalyticZeroFree → PolynomialRingsStruct36 → MeasurableExpNormStruct → IsMatrixLinearExistsPred296 → IsMvpolyPolyExistsPred26 → IsMvpolyPolyExpExistsPred8
end MatrixLinearNs2372.ComplexAnalyticNs108
