import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def AbelianHeightsNs314 {m n R : Type} [Norm R] (B : ℝ) (A : Matrix m n R) : Prop := ∀ i j, ‖A i j‖ ≤ B
def Eqv (κ : ℝ) (τ τ' : ArtinGaloisNs1088 g) : Prop := ∀ x : artinGaloisDef_1040 g → ℝ,
  x ⬝ᵥ matrixMatrixDef_250 τ' *ᵥ x ≤ κ * (x ⬝ᵥ matrixMatrixDef_250 τ *ᵥ x) ∧ x ⬝ᵥ matrixMatrixDef_250 τ *ᵥ x ≤ κ * (x ⬝ᵥ matrixMatrixDef_250 τ' *ᵥ x)

structure MatrixLinearNs2678 (g : ℕ) where
  c : ℂ
  R : ℝ
  β : ℂ → complexAnalyticDef_90 g
def MatrixLinearNs2678.IsAnalyticLtPred (a : MatrixLinearNs2678 g) : Prop :=
  0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) (ArtinGaloisNs2080 g)
def MatrixLinearNs2678.map {g' : ℕ} (f : complexAnalyticDef_90 g → complexAnalyticDef_90 g') (a : MatrixLinearNs2678 g) : MatrixLinearNs2678 g' := ⟨a.c, a.R, f ∘ a.β⟩
def MatrixLinearNs42 (a b : MatrixLinearNs2678 g) : Prop := a.IsAnalyticLtPred ∧ b.IsAnalyticLtPred ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def CoreArithmeticNs908 {X : Type} (r : X → X → Prop) (k : ℕ) (a b : X) : Prop :=
  ∃ x : ℕ → X, x 0 = a ∧ x k = b ∧ ∀ i < k, r (x i) (x (i + 1))
def CoreArithmeticNs586 (P : Set ℂ) (s t : ℂ) : Prop := s ∉ P ∧ t ∉ P ∧ ‖s - t‖ ≤ min (infDist s P) (infDist t P) / 10
def IsConvexMeasureLePred100 (P : Set ℂ) (ρ : ℝ) : Set ℂ := {t | ‖t‖ ≤ 2 / ρ ∧ ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖}
def IsMvpolyPolyNormEqZeroPred (P : Set ℂ) (ρ : ℝ) : Prop := 0 < ρ ∧ ρ ≤ 1 ∧ (∀ p ∈ P, ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1 / ρ) ∧
  ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ρ ≤ ‖p - p'‖
section
variable {d Φ : Type}
def polynomial_rings_eq_lem_776 (h : MvPolynomial d ℂ) (b o : d → ℂ) : Set ℂ := {t | MvPolynomial.eval (b + t • o) h = 0}
def matrix_linear_eventually_lem_124 (S : Set ((d → ℂ) × Φ)) (b o : d → ℂ) (A : Set ℂ) : Set (ℂ × Φ) :=
  {x | x.1 ∈ A ∧ (b + x.1 • o, x.2) ∈ S}
def ConvexMeasureNs2124 (h : MvPolynomial d ℂ) (b o : d → ℂ) : Prop := ∀ o', (polynomial_rings_eq_lem_776 h b o').ncard ≤ (polynomial_rings_eq_lem_776 h b o).ncard
def ConvexMeasureNs1758 [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)) : Prop :=
  (∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0) ∧
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def PolynomialRingsNs10 (X : ℝ) (h : MvPolynomial d ℤ) : Prop :=
  (h.totalDegree : ℝ) ≤ X ∧ ∑ m ∈ h.support, |(h.coeff m : ℝ)| ≤ Real.exp X
def mvpolyPolyMvpolyDef_446 (h : MvPolynomial d ℤ) : MvPolynomial d ℂ := MvPolynomial.map (Int.castRingHom ℂ) h
def IsExpAbsExistsPred (Z : ℝ) (w : d → ℂ) : Prop := ∃ (q : ℕ) (a : d → ℤ), 0 < q ∧ (q : ℝ) ≤ Real.exp Z ∧
  ∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ w i = (a i : ℂ) / q
def convex_measure_eq_lem_4730 (r : ℝ) (y : d → ℂ) (u : ℂ) : Option d → ℂ := fun i => i.elim (r * ex u) y
end
abbrev IsComplexAnalyticMemPred16 {d e : Type} (S : Set (WittSubspaceNs134 g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ ArtinGaloisNs2080 g
def IsCardExistsPred20 {d e : Type} (X : ℝ) (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) : Prop :=
  ∀ w, ∃ T : Finset (TensorLiouvilleUltraNs g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧
    ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, IsAbsEqPred26 γ q ∈ T
def MatrixLinearNs118 {d e : Type} [Fintype e] (S : Set (WittSubspaceNs134 g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → TensorLiouvilleUltraNs g e) : Prop :=
  AnalyticOnNhd ℂ β MatrixLinearNs4 ∧ ∀ u ∈ MatrixLinearNs4, (convex_measure_eq_lem_4730 r y u, β u) ∈ S
def MatrixLinearNs2860 (β : ℂ → complexAnalyticDef_90 g) (b : complexAnalyticDef_90 g) : Prop := b ∈ ArtinGaloisNs2080 g ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def CombinatoricsGraphNs544 (β : ℂ → complexAnalyticDef_90 g) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : IsMultiplicativeSpectrumPoint g, AbelianHeightsNs314 B (IsAbsExistsPred380 (complexAnalyticDef_36 γ (β (y * I))))

def e2 (g : ℕ) : PolynomialRingsNs1822 (g + g) ≃ PolynomialRingsNs1822 g ⊕ PolynomialRingsNs1822 g :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
def complexAnalyticDef_54 {R : Type} [Zero R] (a : Bool → AbelianHeightsNs14 g R) : AbelianHeightsNs14 (g + g) R :=
  (fromBlocks (a false) 0 0 (a true)).submatrix (e2 g) (e2 g)
def complexAnalyticDef_56 (v : Bool → complexAnalyticDef_90 g) : complexAnalyticDef_90 (g + g) :=
  mvpolyPolySuppDef_10 ((fromBlocks (sym (v false)) 0 0 (sym (v true))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
def IsCoreArithmeticEqPred10 (j : Bool) (i : Fin g) : Fin (g + g) := finSumFinEquiv (cond j (Sum.inr i) (Sum.inl i))
def complexAnalyticDef_116 (j : Bool) (v : complexAnalyticDef_90 (g + g)) : complexAnalyticDef_90 g := mvpolyPolySuppDef_10 ((sym v).submatrix (IsCoreArithmeticEqPred10 j) (IsCoreArithmeticEqPred10 j))
def WittSubspaceNs122 {d e : Type} (S : Set (WittSubspaceNs134 (g + g) d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g))) (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g) : Prop :=
  (∀ p ∈ S, ∃ v, p.2.1 = complexAnalyticDef_56 v) ∧ ∀ γ : Γ, γ.1.1 = complexAnalyticDef_54 fun j => (ρ j γ).1

def complexAnalyticDef_70 (γ : IsMultiplicativeSpectrumPoint g) : PlacedSiteTensor g ℤ := kroneckerMap (· * ·) γ.1 (γ⁻¹).1ᵀ
def complexAnalyticDef_68 {R : Type} [CommRing R] (a : AbelianHeightsNs14 g R) : PlacedSiteTensor g R :=
  kroneckerMap (· * ·) a 1 - kroneckerMap (· * ·) 1 aᵀ
def submoduleDef_244 (y : PlacedSiteTensor g ℤ) : PlacedSiteTensor g ℝ := y.map (Int.cast : ℤ → ℝ)
def submoduleDef_294 (Λ : Set (PlacedSiteTensor g ℤ)) : Submodule ℝ (PlacedSiteTensor g ℝ) := Submodule.span ℝ (submoduleDef_244 '' Λ)
def complexAnalyticDef_62 {R : Type} [CommRing R] (a b : AbelianHeightsNs14 g R) : Module.End R (PlacedSiteTensor g R) :=
  LinearMap.mulLeft R (complexAnalyticDef_68 a) - LinearMap.mulRight R (complexAnalyticDef_68 b)
def Stab (D : Module.End ℝ (PlacedSiteTensor g ℝ)) (Λ : Set (PlacedSiteTensor g ℤ)) : Prop := ∀ y ∈ submoduleDef_294 Λ, D y ∈ submoduleDef_294 Λ
def CoreArithmeticNs1746 {m n : Type} (l : ℕ) (y : Matrix m n ℤ) : Prop := ∀ a b, (l : ℤ) ∣ y a b

structure ConvexMeasureNs1988 {G : Type} [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) (𝒯 : Set (Bool → ArtinGaloisNs1088 g)) : Prop where
  mem : ∀ τ ∈ 𝒯, ∀ j, τ j ∈ absDef_314 g
  artin_galois_exists_of_submodule_lem : ∀ γ, ∀ τ ∈ 𝒯, (fun j => arithmeticAction (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, TensorLiouvilleNs68 4 (ρ j γ).1 1
  key : ∀ i j (Λ : Set (PlacedSiteTensor g ℤ)), (∀ γ, ∀ y ∈ Λ, complexAnalyticDef_70 (ρ j γ) * y * complexAnalyticDef_70 (ρ i γ)⁻¹ ∈ Λ) →
    ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (complexAnalyticDef_62 (artinGaloisDef_132 (τ j) - artinGaloisDef_132 (τ' j)) (artinGaloisDef_132 (τ i) - artinGaloisDef_132 (τ' i))) Λ
  split : ∀ j, ∃ Z : AbelianHeightsNs14 g ℝ, (∀ γ, complexAnalyticDef_136 ℝ (ρ j γ) Z = Z) ∧ ∀ U : Submodule ℝ (AbelianHeightsNs14 g ℝ),
    (∀ γ, ∀ x ∈ U, complexAnalyticDef_136 ℝ (ρ j γ) x ∈ U) → ∀ τ ∈ 𝒯, PolynomialRingsNs74 (artinGaloisDef_132 (τ j) - Z) U
def complexAnalyticDef_72 {G : Type} [Group G] (α : IsMultiplicativeSpectrumPoint g) (ρ : G →* IsMultiplicativeSpectrumPoint g) : G →* IsMultiplicativeSpectrumPoint g := (MulAut.conj α).toMonoidHom.comp ρ
def ConvexMeasureNs104 {G : Type} [Group G] (A : Set G) (k : ℕ) (γ : G) : Prop :=
  ∃ L : List G, L.length ≤ k ∧ (∀ a ∈ L, a ∈ A) ∧ L.prod = γ
def ArtinGaloisClosureNs {G : Type} [Group G] (K c : ℕ) (lam : G → Prop) : Prop :=
  ∃ w : Fin K → G, ∀ γ, {j | lam (γ * w j)}.ncard ≤ c
def IsComplexAnalyticMemPred8 (𝔥 : Lie g) (τ : ArtinGaloisNs1088 g) : Prop := ConvexMeasureNs1540 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ submoduleDef_14 τ
def ConvexMeasurePermNs (τ : ArtinGaloisNs1088 g) (Y : ℝ) : Prop :=
  ∃ (𝔫 : Lie g) (N : ℕ), 𝔫 ≠ ⊥ ∧ CoreArithmeticNs236 𝔫 τ ∧ 𝔫 ≤ submoduleDef_14 τ ∧ SchemesCurvesNs30 (𝔫 : Set (AbelianHeightsNs14 g ℚ)) N ∧ (N : ℝ) ≤ Y
def IsMvpolyPolyExpExistsPred16 {d e : Type} (c₀ : ℕ) (X : ℝ) (S : Set (WittSubspaceNs134 (g + g) d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, IsExpAbsExistsPred Z p.1 →
  (∃ (𝔥 : Lie g) (N : ℕ), IsComplexAnalyticMemPred8 𝔥 (sym (complexAnalyticDef_116 false p.2.1)) ∧ SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
  ∃ α : IsMultiplicativeSpectrumPoint g, AbelianHeightsNs314 (Real.exp ((X + Z) ^ c₀)) (IsAbsExistsPred380 (complexAnalyticDef_36 α (complexAnalyticDef_116 false p.2.1)))

structure MvpolyPolyStruct194 {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (WittSubspaceNs134 (g + g) (Option d) e))
    (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g))) (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g) (X r : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → TensorLiouvilleUltraNs (g + g) e) (convex_measure_exists_lem_240 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (convex_measure_eq_lem_4730 r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  matrix_linear_le_of_matrix_lem_2 : ∀ i, MatrixLinearNs118 S r y (β i)
  all : ∀ β', MatrixLinearNs118 S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ MatrixLinearNs4, β' u = IsAbsEqPred26 γ (β i u)
  monoAbsDef : ∀ u ∈ MatrixLinearNs4, ∀ q, (convex_measure_eq_lem_4730 r y u, q) ∈ S → ∃ β', MatrixLinearNs118 S r y β' ∧ β' u = q
  convex_measure_exists_lem_240 : ∀ i, 0 < convex_measure_exists_lem_240 i ∧ (convex_measure_exists_lem_240 i : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β i (u + convex_measure_exists_lem_240 i) = IsAbsEqPred26 (T i).1 (β i u)
  threeSiteGhzOrWittVar : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ PolynomialRingsNs660 ((ρ j (T i)).1 - 1)
  lim : ∀ i j, ρ j (T i) = 1 → ∃ b, MatrixLinearNs2860 (fun u => complexAnalyticDef_116 j (β i u).1) b
  mvpoly_poly_eq_lem_1530 : ∀ i j, CombinatoricsGraphNs544 (fun u => complexAnalyticDef_116 j (β i u).1) → ρ j (T i) = 1

def IsMvpolyPolyIdealExistsPred162 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 (g + g) (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g)))
  (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g), 2 ≤ X → PolynomialRingsNs10 X h → MvPolynomial.X none ∣ h → AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ → IsComplexAnalyticMemPred16 S → IsConnected S →
  WittSubspaceNs122 S Γ ρ → (∀ γ ∈ Γ, TensorLiouvilleNs68 4 γ.1 1) → IsCardExistsPred20 X S Γ → IsMvpolyPolyExpExistsPred16 c₀ X S →
  ∃ r y n β convex_measure_exists_lem_240 T, MvpolyPolyStruct194 (mvpolyPolyMvpolyDef_446 h) S Γ ρ X r y n β convex_measure_exists_lem_240 T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : PlacedSiteTensor g ℤ) (K : ℕ) (κ : Fin n → IsMultiplicativeSpectrumPoint g),
      IsComplexAnalyticMemPred8 𝔥 (sym (complexAnalyticDef_116 false s.2.1)) → MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      ConvexMeasurePermNs (sym (complexAnalyticDef_116 false s.2.1)) (X ^ c) ∨ ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∀ i,
          ((∃ b, MatrixLinearNs2860 (fun u => complexAnalyticDef_116 false (β i u).1) b ∧ MatrixLinearNs2860 (fun u => complexAnalyticDef_116 true (β i u).1) (complexAnalyticDef_36 (κ i) b)) →
            complexAnalyticDef_116 true s.2.1 ≠ complexAnalyticDef_36 (κ i) (complexAnalyticDef_116 false s.2.1) → ∀ v' : PlacedSiteTensor g ℤ, ArtinGaloisClosureNs K c fun γ : Γ =>
              CoreArithmeticNs1746 l (complexAnalyticDef_70 (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * complexAnalyticDef_70 (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → ArtinGaloisClosureNs K c fun γ : Γ =>
            CoreArithmeticNs1746 l (complexAnalyticDef_68 ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * complexAnalyticDef_68 ((ρ false (γ * T i * γ⁻¹)).1 - 1)))
end MatrixLinearNs2372.ComplexAnalyticNs108
