import Proofs.ComplexAnalytic.ComplexAnalyticNs108MatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def complexAnalyticDef (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℝ) : ℝ := x ⬝ᵥ matrixMatrixDef_250 τ *ᵥ x

def IsDiffOnDiffNormLePred6 : Prop := ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (ball c R) → Set.MapsTo f (ball c R) MatrixLinearNs4 →
  ∀ t ∈ ball c R, (f c).im * (R - ‖t - c‖) ≤ (f t).im * (R + ‖t - c‖) ∧ (f t).im * (R - ‖t - c‖) ≤ (f c).im * (R + ‖t - c‖)
def IsNormMemPred2 : Prop := ∀ (g : ℕ) (a : MatrixLinearNs2678 g), a.IsAnalyticLtPred → ∀ t ∈ ball a.c a.R,
  Eqv ((a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖)) (sym (a.β a.c)) (sym (a.β t))
def IsComplexAnalyticEqPred116 : Prop := MatrixLinearNs1428.ConvexMeasureNs1344 → MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → IsDiffOnDiffNormLePred6 → IsNormMemPred2
def IsComplexAnalyticExistsPred14 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ absDef_314 g, (∀ (γ : IsMultiplicativeSpectrumPoint g) x, complexAnalyticDef (arithmeticAction γ.1 τ) (complexAnalyticDef_30 ℝ γ *ᵥ x) = complexAnalyticDef τ x) ∧
  (∀ B, 1 ≤ B → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ absDef_314 g,
    (∀ (B μ : ℝ) (A : AbelianHeightsNs14 g ℝ), 0 ≤ μ → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 B (artinGaloisDef_132 τ') → (∀ x, complexAnalyticDef τ' (A *ᵥ x) ≤ μ ^ 2 * complexAnalyticDef τ x) →
      AbelianHeightsNs314 (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : IsMultiplicativeSpectrumPoint g, Eqv κ (arithmeticAction γ.1 τ) (arithmeticAction γ.1 τ')) ∧
      (∀ B, AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (κ * B) (artinGaloisDef_132 τ')) ∧
      ∀ (B : ℝ) (γ : IsMultiplicativeSpectrumPoint g), τ' = arithmeticAction γ.1 τ → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (C * B * κ) γ.1 ∧ AbelianHeightsNs314 (C * B * κ) (γ⁻¹).1
def IsComplexAnalyticEqPred212 : Prop := coefficientNorm → ArtinGaloisNs94 → IsComplexAnalyticExistsPred14
def IsAnalyticNormMemPred : Prop := ∀ (g : ℕ) (β : ℂ → complexAnalyticDef_90 g), AnalyticOnNhd ℂ β MatrixLinearNs4 → Set.MapsTo β MatrixLinearNs4 (ArtinGaloisNs2080 g) → ∀ u₀ ∈ MatrixLinearNs4, ∀ u ∈ MatrixLinearNs4,
  Eqv (‖u - (starRingEnd ℂ) u₀‖ ^ 2 / (u.im * u₀.im)) (sym (β u₀)) (sym (β u))
def IsComplexAnalyticEqPred138 : Prop := IsNormMemPred2 → IsComplexAnalyticExistsPred14 → IsAnalyticNormMemPred
def PolynomialRingsMapsNs : Prop := ∀ (g k : ℕ) (a : MatrixLinearNs2678 g), a.IsAnalyticLtPred → (∀ b, CoreArithmeticNs908 MatrixLinearNs42 k a b → b.IsAnalyticLtPred ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) ∧
    ∀ (g' : ℕ) (f : complexAnalyticDef_90 g → complexAnalyticDef_90 g'), AnalyticOnNhd ℂ f (ArtinGaloisNs2080 g) → Set.MapsTo f (ArtinGaloisNs2080 g) (ArtinGaloisNs2080 g') →
      (a.map f).IsAnalyticLtPred ∧ CoreArithmeticNs908 MatrixLinearNs42 k (a.map f) (b.map f)) ∧
  (∀ b : MatrixLinearNs2678 g, b.c = a.c → b.R = a.R → Set.EqOn a.β b.β (ball a.c a.R) → MatrixLinearNs42 a b) ∧
  ∀ (G : Type) [Group G] (ρ : G →* IsMultiplicativeSpectrumPoint g) (A : Set G) (m : ℕ) (γ : G),
    (∀ δ ∈ A, CoreArithmeticNs908 MatrixLinearNs42 k a (a.map (complexAnalyticDef_36 (ρ δ)))) → ConvexMeasureNs104 A m γ → CoreArithmeticNs908 MatrixLinearNs42 (m * (k + 1) + 1) a (a.map (complexAnalyticDef_36 (ρ γ)))
def IsComplexAnalyticEqPred120 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → AnalyticZeroFree → IsNormMemPred2 → IsComplexAnalyticExistsPred14 → PolynomialRingsMapsNs
def MatrixStruct62 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ), CoreArithmeticNs1746 4 (T - 1) →
  (∀ n : ℕ, AbelianHeightsNs314 (C * (n + 1)) (T ^ n)) → (T - 1) * (T - 1) = 0
def IsAnalyticExistsPred8 : Prop := ∀ (g m : ℕ) (β : ℂ → complexAnalyticDef_90 g), AnalyticOnNhd ℂ β MatrixLinearNs4 → Set.MapsTo β MatrixLinearNs4 (ArtinGaloisNs2080 g) → 0 < m →
  (∀ u ∈ MatrixLinearNs4, β (u + m) = β u) → ∃ b, MatrixLinearNs2860 β b ∧ Eqv (4 * m) (sym (β I)) (sym b)
def IsComplexAnalyticEqPred306 : Prop := IsNormMemPred2 → IsComplexAnalyticExistsPred14 → IsAnalyticExistsPred8
def IsAnalyticExistsPred10 : Prop := ∀ (g m : ℕ) (β : ℂ → complexAnalyticDef_90 g) (T : IsMultiplicativeSpectrumPoint g), AnalyticOnNhd ℂ β MatrixLinearNs4 → Set.MapsTo β MatrixLinearNs4 (ArtinGaloisNs2080 g) → 0 < m →
  TensorLiouvilleNs68 4 T.1 1 → (∀ u ∈ MatrixLinearNs4, β (u + m) = complexAnalyticDef_36 T (β u)) → (T.1 - 1) * (T.1 - 1) = 0 ∧ PolynomialRingsNs660 (T.1 - 1) ∧
    (T = 1 → ∃ b, MatrixLinearNs2860 β b) ∧ (CombinatoricsGraphNs544 β → T = 1) ∧ Eqv (m ^ 2 + 4) (sym (β I)) (arithmeticAction T.1 (sym (β I))) ∧
    ∀ b, MatrixLinearNs2860 β b → Eqv (4 * m) (sym (β I)) (sym b)
def IsComplexAnalyticEqPred128 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → IsComplexAnalyticExistsPred14 → IsAnalyticNormMemPred → MatrixStruct62 → IsAnalyticExistsPred8 → IsAnalyticExistsPred10
def IsMvpolyPolyExistsPred142 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ)
  (S : Set (WittSubspaceNs134 g (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (X r : ℝ) (y : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → IsCardExistsPred20 X S Γ →
  (∀ u ∈ MatrixLinearNs4, eval (convex_measure_eq_lem_4730 r y u) h ≠ 0) → (∀ u ∈ MatrixLinearNs4, ∀ q, (convex_measure_eq_lem_4730 r y u, q) ∈ S → ∃ β, MatrixLinearNs118 S r y β ∧ β u = q) ∧
    ∀ β, MatrixLinearNs118 S r y β → (∀ β', MatrixLinearNs118 S r y β' → ∀ γ ∈ Γ, β' I = IsAbsEqPred26 γ (β I) → ∀ u ∈ MatrixLinearNs4, β' u = IsAbsEqPred26 γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β (u + m) = IsAbsEqPred26 T (β u)
def IsComplexAnalyticEqPred74 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred2 → IsMvpolyPolyContMemPred → IsMvpolyPolyExistsPred142
def IsMvpolyPolyExistsPred150 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (b : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → eval b h ≠ 0 → ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ q', (b, q') ∈ S ∧ Eqv 3 (sym q'.1) (sym q.1)
def IsComplexAnalyticEqPred26 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → IsNormMemPred2 → IsComplexAnalyticExistsPred14 → IsMvpolyPolyExistsPred150
def IsPolyCoeffNatDegNeZeroPred8 : Prop := ∀ (f : Polynomial ℤ) (n : ℕ) (H : ℝ), f ≠ 0 → f.natDegree ≤ n → (∀ i, |(f.coeff i : ℝ)| ≤ H) →
  ∀ α : ℂ, Polynomial.aeval α f = 0 → ‖α‖ ≤ 1 + H ∧
    ∀ β : ℂ, Polynomial.aeval β f = 0 → α ≠ β → 1 ≤ ‖α - β‖ * (4 * H) ^ (2 * n ^ 2)
def CoreArithmeticNs1856 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℤ) (X Z : ℝ) (q : ℕ) (a o : d → ℤ), PolynomialRingsNs10 X h → 0 < q →
  (q : ℝ) ≤ Real.exp Z → (∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ |(o i : ℝ)| ≤ Real.exp Z) → ∃ f : Polynomial ℤ,
    (f.natDegree : ℝ) ≤ X ∧ (∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (X * (2 * Z + 2))) ∧ ∀ t : ℂ, Polynomial.aeval t f =
      (q : ℂ) ^ h.totalDegree * eval ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) (mvpolyPolyMvpolyDef_446 h)
def MvpolyPolyExpStruct8 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → PolynomialRingsNs10 X h → h ≠ 0 →
  ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
    ‖z‖ ≤ Real.exp (-X ^ 3) → eval (fun i => Option.elim i z y) (mvpolyPolyMvpolyDef_446 h) ≠ 0
def ComplexAnalyticStruct : Prop := ∀ (d : Type) [Fintype d] (a : d → ℂ) (ε : ℝ), 0 < ε → ∃ y ∈ ball a ε, AlgebraicIndependent ℚ y
def MatrixLinearNs1156 : Prop := ∃ c : ℕ, ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → PolynomialRingsNs10 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := convex_measure_eq_lem_4730 r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ MatrixLinearNs4, eval (convex_measure_eq_lem_4730 r y u) (mvpolyPolyMvpolyDef_446 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → ConvexMeasureNs2124 (mvpolyPolyMvpolyDef_446 h) b o') ∧ eval o D ≠ 0 ∧ (polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) b o).Finite ∧
    (polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) b o).Nonempty ∧ ((polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) b o).ncard : ℝ) ≤ X ∧ IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → IsExpAbsExistsPred (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def IsComplexAnalyticEqPred118 : Prop := IsMatrixLinearEqPred1560 → IsPolyCoeffNatDegNeZeroPred8 → CoreArithmeticNs1856 → MvpolyPolyExpStruct8 → MatrixLinearNs1156

def IsComplexAnalyticExistsPred70 : Prop := ∀ g, (∀ (R : Type) [CommRing R], ∃ φ : (Bool → AbelianHeightsNs14 g R) →ₐ[R] AbelianHeightsNs14 (g + g) R, (∀ a, φ a = complexAnalyticDef_54 a) ∧
    (∀ a : Bool → AbelianHeightsNs14 g R, (complexAnalyticDef_54 a)ᵀ = complexAnalyticDef_54 fun j => (a j)ᵀ) ∧ complexAnalyticDef_54 (fun _ => J (Fin g) R) = J (Fin (g + g)) R ∧
    ∀ (a : Bool → AbelianHeightsNs14 g R) i j p q, complexAnalyticDef_54 a (Sum.map (IsCoreArithmeticEqPred10 i) (IsCoreArithmeticEqPred10 i) p) (Sum.map (IsCoreArithmeticEqPred10 j) (IsCoreArithmeticEqPred10 j) q) =
      if i = j then a j p q else 0) ∧
  (∀ x : PolynomialRingsNs1822 (g + g), ∃ j p, x = Sum.map (IsCoreArithmeticEqPred10 j) (IsCoreArithmeticEqPred10 j) p) ∧
  ∃ φ : (Bool → IsMultiplicativeSpectrumPoint g) →* IsMultiplicativeSpectrumPoint (g + g), ∀ γ, (φ γ).1 = complexAnalyticDef_54 fun j => (γ j).1
def IsComplexAnalyticExistsPred12 : Prop := ∀ g, (∀ j, ∃ π : complexAnalyticDef_90 (g + g) →L[ℂ] complexAnalyticDef_90 g, ∀ v, π v = complexAnalyticDef_116 j v) ∧
  (∃ ι : (Bool → complexAnalyticDef_90 g) →L[ℂ] complexAnalyticDef_90 (g + g), ∀ v, ι v = complexAnalyticDef_56 v) ∧ (∀ j, Set.MapsTo (complexAnalyticDef_116 j) (ArtinGaloisNs2080 (g + g)) (ArtinGaloisNs2080 g)) ∧
  ∀ v : Bool → complexAnalyticDef_90 g, (∀ j, complexAnalyticDef_116 j (complexAnalyticDef_56 v) = v j) ∧ ((∀ j, v j ∈ ArtinGaloisNs2080 g) → complexAnalyticDef_56 v ∈ ArtinGaloisNs2080 (g + g) ∧
    IsAbsExistsPred380 (complexAnalyticDef_56 v) = complexAnalyticDef_54 (fun j => IsAbsExistsPred380 (v j)) ∧
    (∀ (γ : IsMultiplicativeSpectrumPoint (g + g)) (δ : Bool → IsMultiplicativeSpectrumPoint g), γ.1 = complexAnalyticDef_54 (fun j => (δ j).1) →
      complexAnalyticDef_36 γ (complexAnalyticDef_56 v) = complexAnalyticDef_56 fun j => complexAnalyticDef_36 (δ j) (v j)) ∧
    ∀ κ (v' : Bool → complexAnalyticDef_90 g), (∀ j, v' j ∈ ArtinGaloisNs2080 g) → Eqv κ (sym (complexAnalyticDef_56 v)) (sym (complexAnalyticDef_56 v')) → ∀ j, Eqv κ (sym (v j)) (sym (v' j)))
def IsComplexAnalyticEqPred312 : Prop := coefficientNorm → MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → IsComplexAnalyticExistsPred70 → IsComplexAnalyticExistsPred12
def IsMvpolyPolyAbsExistsPred10 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Bool → Set (WittSubspaceNs134 g d e))
  (Γ : Bool → Subgroup (IsMultiplicativeSpectrumPoint g)), (∀ j, AnalyticMvpolyPolyStruct h (S j) (Γ j) ∧ IsComplexAnalyticMemPred16 (S j)) →
  (∀ x : (d → ℂ) × (e → ℂ), eval x.1 h ≠ 0 → ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ {y | ∃ j v, (y.1, (v, y.2)) ∈ S j})) →
  ∃ (Γ' : Subgroup (IsMultiplicativeSpectrumPoint (g + g))) (ρ : Bool → Γ' →* IsMultiplicativeSpectrumPoint g),
    AnalyticMvpolyPolyStruct h {p | ∃ v, p.2.1 = complexAnalyticDef_56 v ∧ ∀ j, (p.1, (v j, p.2.2)) ∈ S j} Γ' ∧
    (∀ γ : Γ', γ.1.1 = complexAnalyticDef_54 fun j => (ρ j γ).1) ∧ (∀ j γ, ρ j γ ∈ Γ j) ∧
    ∀ δ : Bool → IsMultiplicativeSpectrumPoint g, (∀ j, δ j ∈ Γ j) → ∃ γ, ∀ j, ρ j γ = δ j
def IsComplexAnalyticEqPred332 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → IsComplexAnalyticExistsPred70 → IsComplexAnalyticExistsPred12 → IsMvpolyPolyAbsExistsPred10
def SurjCardStruct : Prop := ∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q) (B : Finset Q) (K c : ℕ) (lam : G → Prop),
  Function.Surjective π → ArtinGaloisClosureNs K c lam → (∀ γ, π γ ∈ B → lam γ) → B.card * K ≤ c * Fintype.card Q
def IsComplexAnalyticExistsPred28 : Prop := ∀ (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] (R : MatrixLinearNs1428.MvpolyPolyStruct122 g p), ∃ R' : MatrixLinearNs1428.MvpolyPolyStruct122 g (p × p),
  (∀ γ, R'.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R.ρ γ)) ∧
    ∀ a, R'.matrix_fld_24 a = kroneckerMap (· * ·) (R.matrix_fld_24 a) 1 + kroneckerMap (· * ·) 1 (R.matrix_fld_24 a)
def IsComplexAnalyticEqPred276 : Prop := MatrixLinearNs1428.PolynomialRingsNs994 → MatrixLinearNs1428.CoreArithmeticNs2978 → IsComplexAnalyticExistsPred28
def IsMvpolyPolyMemPred8 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → IsConnected S → ∀ Λ : Set (PlacedSiteTensor g ℤ),
  (∀ γ ∈ Γ, ∀ y ∈ Λ, complexAnalyticDef_70 γ * y * complexAnalyticDef_70 γ⁻¹ ∈ Λ) →
    ∀ p ∈ S, ∀ q ∈ S, Stab (complexAnalyticDef_62 (IsAbsExistsPred380 p.2.1 - IsAbsExistsPred380 q.2.1) (IsAbsExistsPred380 p.2.1 - IsAbsExistsPred380 q.2.1)) Λ
def IsComplexAnalyticEqPred248 : Prop := MatrixLinearNs1428.IsComplexAnalyticExistsPred48 → IsComplexAnalyticExistsPred28 → MatrixLinearNs1428.MatrixLinearNs2844 → IsMvpolyPolyMemPred8
def IsMvpolyPolyExistsPred266 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → IsConnected S → ∃ Z : AbelianHeightsNs14 g ℝ, (∀ γ ∈ Γ, complexAnalyticDef_136 ℝ γ Z = Z) ∧
    ∀ p ∈ S, MatrixLinearNs1428.IsSumExistsPred16 Γ (IsAbsExistsPred380 p.2.1 - Z)
def IsComplexAnalyticEqPred246 : Prop := MatrixLinearNs1428.CoreArithmeticNs2978 → MatrixLinearNs1428.IsMatrixLinearNeZeroPred52 → MatrixLinearNs1428.IsComplexAnalyticIffPred10 → MatrixLinearNs992 → IsMvpolyPolyExistsPred266
def complexAnalyticDef_130 {d e : Type} (S : Set (WittSubspaceNs134 (g + g) d e)) : Set (Bool → ArtinGaloisNs1088 g) := (fun p j => sym (complexAnalyticDef_116 j p.2.1)) '' S
def IsMvpolyPolyMemPred : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 (g + g) d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g))) (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → IsConnected S → WittSubspaceNs122 S Γ ρ →
  (∀ γ ∈ Γ, TensorLiouvilleNs68 4 γ.1 1) → ConvexMeasureNs1988 ρ (complexAnalyticDef_130 S)
def IsComplexAnalyticEqPred22 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → IsComplexAnalyticExistsPred70 → IsComplexAnalyticExistsPred12 → IsMvpolyPolyMemPred8 → IsMvpolyPolyExistsPred266 → IsMvpolyPolyMemPred

structure ArtinGaloisNs636 {G : Type} [Group G] (c₀ : ℕ) (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) (𝒯 : Set (Bool → ArtinGaloisNs1088 g)) (A : Set G) (a : MatrixLinearNs2678 g)
    (τ₀ : Bool → ArtinGaloisNs1088 g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  lin_indep_exists_lem : ConvexMeasureNs1988 ρ 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.IsAnalyticLtPred ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ τ₀ ∈ 𝒯 ∧ τ₀ false = sym (a.β 0)
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, CoreArithmeticNs908 MatrixLinearNs42 k a (a.map (complexAnalyticDef_36 (ρ false γ)))
  eq : ∀ γ ∈ A, ∀ j, Eqv (Real.exp Y) (τ₀ j) (arithmeticAction (ρ j γ).1 (τ₀ j))
  norm_le_lem_740 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ τ ∈ 𝒯, τ false = sym (a.β (m / Q)) ∧
    ∃ (𝔥 : Lie g) (N : ℕ), IsComplexAnalyticMemPred8 𝔥 (τ false) ∧ SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def IsMvpolyPolyExistsPred34 : Prop := ∀ (g c₀ : ℕ), ∃ c : ℕ, ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 (g + g) (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g)))
  (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g), 2 ≤ X → PolynomialRingsNs10 X h → MvPolynomial.X none ∣ h → AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ → IsComplexAnalyticMemPred16 S → IsConnected S →
  WittSubspaceNs122 S Γ ρ → (∀ γ ∈ Γ, TensorLiouvilleNs68 4 γ.1 1) → IsCardExistsPred20 X S Γ → IsMvpolyPolyExpExistsPred16 c₀ X S →
  ∃ r y n β convex_measure_exists_lem_240 T A a τ₀, MvpolyPolyStruct194 (mvpolyPolyMvpolyDef_446 h) S Γ ρ X r y n β convex_measure_exists_lem_240 T ∧ ArtinGaloisNs636 c₀ ρ (complexAnalyticDef_130 S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : IsMultiplicativeSpectrumPoint g, AbelianHeightsNs314 (Real.exp (X ^ c)) (artinGaloisDef_132 (arithmeticAction α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (arithmeticAction (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, MatrixLinearNs2860 (fun u => complexAnalyticDef_116 j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)
def IsComplexAnalyticEqPred32 : Prop := MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → MatrixLinearNs1428.MatrixZmodStruct → AnalyticZeroFree → IsMvpolyPolyNeZeroPred28 → IsMvpolyPolyExpExistsPred8 → IsComplexAnalyticExistsPred14 → PolynomialRingsMapsNs → IsAnalyticExistsPred10 → IsMvpolyPolyExistsPred142 → IsMvpolyPolyExistsPred150 → ComplexAnalyticStruct → MatrixLinearNs1156 →
  IsComplexAnalyticExistsPred12 → IsMvpolyPolyMemPred → IsMvpolyPolyExistsPred34
end MatrixLinearNs2372.ComplexAnalyticNs108
