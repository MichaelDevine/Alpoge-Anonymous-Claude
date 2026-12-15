import Proofs.ArtinGalois.HMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology Metric
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 IC ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 IsExpAbsExistsPred convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsArtinGaloisPropPred116 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 ArtinGaloisNs1728)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 ComplexAnalyticNs30 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
variable (D : PolynomialRingsNs280)
def Eqv (κ : ℝ) (y y' : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ x, x ⬝ᵥ D.exp_norm_exists_lem_6 y' *ᵥ x ≤ κ * (x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x) ∧ x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x ≤ κ * (x ⬝ᵥ D.exp_norm_exists_lem_6 y' *ᵥ x)
def IsComplexAnalyticMemPred8 (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := D.ConvexMeasureNs1540 U y ∧ ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.submoduleDef_14 y
def ConvexMeasurePermNs (y : IsPolynomialRingsEqPred490 D.n ℝ) (Y : ℝ) : Prop := ∃ (U : MatrixLinearNs1520 D.n) (X : ℕ), U ≠ ⊥ ∧ D.CoreArithmeticNs236 U y ∧ U ≤ D.submoduleDef_14 y ∧ D.SchemesCurvesNs30 U X ∧ (X : ℝ) ≤ Y
def MatrixLinearNs2860 (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (b : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := b ∈ D.X ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def CombinatoricsGraphNs544 (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ‖arithmeticAction γ (β (y * I))‖ ≤ B
structure CoreArithmeticInjNs2 (g : CoreArithmeticNs1034) where
  pt : Bool → complexAnalyticDef_90 g → IsPolynomialRingsEqPred490 D.n ℝ
  ρ : Bool → IsMultiplicativeSpectrumPoint g →* D.core_arithmetic_eq_of_matrix_lem_476 3
  mem : ∀ j, ∀ v ∈ g.X, pt j v ∈ D.X ∧ ∀ γ, pt j (complexAnalyticDef_36 γ v) = arithmeticAction (ρ j γ).1 (pt j v)
  matrix_linear_eq_lem_6810 : ∀ j, AnalyticOnNhd ℂ (fun v => D.co D.y₀ (pt j v)) g.X
variable {D} {g : CoreArithmeticNs1034}
def IsCardExistsPred20 {d e : Type} (X : ℝ) (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) : Prop :=
  ∀ w, ∃ T : Finset (TensorLiouvilleUltraNs g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧ ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, IsAbsEqPred26 γ q ∈ T
def MatrixLinearNs118 {d e : Type} [Fintype e] (S : Set (WittSubspaceNs134 g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → TensorLiouvilleUltraNs g e) : Prop :=
  AnalyticOnNhd ℂ β MatrixLinearNs4 ∧ ∀ u ∈ MatrixLinearNs4, (convex_measure_eq_lem_4730 r y u, β u) ∈ S
def IsMvpolyPolyExpExistsPred16 {d e : Type} (R : CoreArithmeticInjNs2 D g) (c₀ : ℕ) (X : ℝ) (S : Set (WittSubspaceNs134 g d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, IsExpAbsExistsPred Z p.1 →
  (∃ N, D.CoreArithmeticNs2664 (R.pt false p.2.1) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ‖arithmeticAction γ (R.pt false p.2.1)‖ ≤ Real.exp ((X + Z) ^ c₀)
structure MvpolyPolyStruct194 {d e : Type} [Fintype e] (R : CoreArithmeticInjNs2 D g) (h : MvPolynomial (Option d) ℂ) (S : Set (WittSubspaceNs134 g (Option d) e))
    (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (X r : ℝ) (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → TensorLiouvilleUltraNs g e) (convex_measure_exists_lem_240 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ MatrixLinearNs4, eval (convex_measure_eq_lem_4730 r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  matrix_linear_le_of_matrix_lem_2 : ∀ i, MatrixLinearNs118 S r y (β i)
  all : ∀ β', MatrixLinearNs118 S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ MatrixLinearNs4, β' u = IsAbsEqPred26 γ (β i u)
  monoAbsDef : ∀ u ∈ MatrixLinearNs4, ∀ q, (convex_measure_eq_lem_4730 r y u, q) ∈ S → ∃ β', MatrixLinearNs118 S r y β' ∧ β' u = q
  convex_measure_exists_lem_240 : ∀ i, 0 < convex_measure_exists_lem_240 i ∧ (convex_measure_exists_lem_240 i : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β i (u + convex_measure_exists_lem_240 i) = IsAbsEqPred26 (T i).1 (β i u)
  threeSiteGhzOrWittVar : ∀ i j, IsNilpotent ((R.ρ j (T i)).1.1 - 1)
  lim : ∀ i j, R.ρ j (T i) = 1 → ∃ b, MatrixLinearNs2860 D (fun u => R.pt j (β i u).1) b
  mvpoly_poly_eq_lem_1530 : ∀ i j, CombinatoricsGraphNs544 D (fun u => R.pt j (β i u).1) → R.ρ j (T i) = 1
def lam (R : CoreArithmeticInjNs2 D g) (l : ℕ) (v v' : CoreArithmeticNs1920 D.n (ZMod l)) (κ : D.core_arithmetic_eq_of_matrix_lem_476 3) (T γ : IsMultiplicativeSpectrumPoint g) : Bool → Prop
  | true => matrix_linear_exists_lem_470 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1 * v = v' * matrix_linear_exists_lem_470 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1
  | false => Commute (matrix_linear_exists_lem_470 l (R.ρ false (γ * T * γ⁻¹)).1.1) v
def IsMvpolyPolyIdealExistsPred162 : Prop := ∀ (D : PolynomialRingsNs280) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 g (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), 2 ≤ X → PolynomialRingsNs10 X h →
  MvPolynomial.X none ∣ h → AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, MatrixLinearNs774 4 (R.ρ j γ).1.1 1) → IsCardExistsPred20 X S Γ →
  IsMvpolyPolyExpExistsPred16 R c₀ X S → ∃ r y n β convex_measure_exists_lem_240 T, MvpolyPolyStruct194 R (mvpolyPolyMvpolyDef_446 h) S Γ X r y n β convex_measure_exists_lem_240 T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.core_arithmetic_eq_of_matrix_lem_476 3), IsComplexAnalyticMemPred8 D U (R.pt false s.2.1) → D.MatrixLinearNs80 U N v → (N : ℝ) ≤ Real.exp X →
      ConvexMeasurePermNs D (R.pt false s.2.1) (X ^ c) ∨ ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∀ i v',
          ((∃ b, MatrixLinearNs2860 D (fun u => R.pt false (β i u).1) b ∧ MatrixLinearNs2860 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) →
            R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) → ArtinGaloisClosureNs K c fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l v) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → ArtinGaloisClosureNs K c fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l v) v' (κ i) (T i) γ false)

variable (C : D.LinearRecurrenceNs6) {m n : ℕ}
structure CoreArithmeticNs30 (m : ℕ) where
  (z ζ : Fin m)
  χ : Bool → Fin m
  u : Bool → Fin (C.r 3) → Fin m
  ρ : Fin (C.r 3) → Fin m
  μ : Finset (Fin (C.r 3)) → Fin m
  c₀ : Fin (C.r 3)
  t : Bool
variable {C} (I : CoreArithmeticNs30 C m)
def Is {F : Type} [CommRing F] (X : ℕ) (ξ : Fin m → F) : Prop :=
  (∃ T ∈ C.𝒯 3, ∃ A ≤ X, (I.t → A = 0) ∧ ∀ j, ξ (I.χ j) * ∏ c ∈ T, ξ (I.u j c) = ξ I.z ^ A) ∧
  (I.t → (∃ c, ξ I.z = ξ (I.u false c) - ξ (I.u true c)) ∧ ∀ c, ξ (I.u false c) - ξ (I.u true c) = ξ I.z * ξ (I.ρ c)) ∧
  (¬ I.t → ∀ T ∈ C.𝒯 3, ∏ c ∈ T, ξ (I.u false c) = ξ I.z * ξ (I.μ T))
def ArtinGaloisNs1958 (ζ : ℂ) (x : Bool → IsPolynomialRingsEqPred490 D.n ℝ) (ξ : Fin m → ℂ) : Prop := ξ I.ζ = ζ ∧
  ∀ j, x j ∈ D.X ∧ C.θ 3 (x j) I.c₀ ≠ 0 ∧ ∀ c, ξ (I.u j c) = linear_recurrence_le_lem (C.θ 3) I.c₀ (x j) c
section
variable {ζ : ℂ} {m₀ l Y : ℕ} (Λ : CoreArithmeticNs428 C ζ m₀ l Y) (v v' : CoreArithmeticNs1920 D.n (ZMod l)) {F : Type} [Field F]
abbrev CoreArithmeticNs428.A := Fin m₀ × Fin Λ.k
def MatrixLinearNs100 (U : Bool → Λ.A → F) (O : ValuationSubring F) (g : Λ.G) : Prop := ∀ a, O.valuation (U false a - Λ.absDef_436 g (U true) a) < 1
def CoreArithmeticNs782 (g : Λ.G) : Prop := ∃ E, ¬ l ∣ E ∧ Commute (Λ.red g ^ E) v
def IsMvpolyPolyValIffPred {A : Type} (ξ : Fin m → F) (U U' : A → F) (O : ValuationSubring F) : Prop := ∀ P Q : MvPolynomial (Fin m ⊕ A) ℤ,
  (aeval (Sum.elim ξ U) P = 0 ↔ aeval (Sum.elim ξ U') P = 0) ∧ (aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q ∈ O →
    O.valuation (aeval (Sum.elim ξ U') P / aeval (Sum.elim ξ U') Q - aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q) < 1)
def CoreArithmeticNs170 (ξ : Fin m → F) (U : Bool → Λ.A → F) (O : ValuationSubring F) : Bool → Prop
  | true => ∃ g, MatrixLinearNs100 Λ U O g ∧ Λ.red g * v = v' * Λ.red g
  | false => ∀ g, IsMvpolyPolyValIffPred ξ (U false) (Λ.absDef_436 g (U false)) O → CoreArithmeticNs782 Λ v g
structure CoreArithmeticNs3620 (L : Type) [Field L] where
  U : Bool → Λ.A → L
  j : L →+* ℂ
  x : Bool → IsPolynomialRingsEqPred490 D.n ℝ
variable {Λ} {L : Type} [Field L] [CharZero L]
def CoreArithmeticNs3620.IsArtinGaloisEqPred476 (G : CoreArithmeticNs3620 Λ L) (φ : L → ℂ) (x : Bool → IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ j a, φ (G.U j a) = Λ.U I.c₀ (x j) a
def CoreArithmeticNs3620.ConvexMeasureSitesNs2 (G : CoreArithmeticNs3620 Λ L) (ξ : Fin m → L) : Prop := ArtinGaloisNs1958 I ζ G.x (fun i => G.j (ξ i)) ∧ G.IsArtinGaloisEqPred476 I G.j G.x
def CoreArithmeticNs3620.K (G : CoreArithmeticNs3620 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (CoreArithmeticNs98 T) L :=
  IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true))
variable (Λ)
def CoreArithmeticNs3660 (P : ℕ) (x : Bool → IsPolynomialRingsEqPred490 D.n ℝ) (S : Fin m → ℂ) (w : ValuationSubring ℂ) : Bool → Prop
  | true => ∀ g, MatrixLinearNs100 Λ (fun j => Λ.U I.c₀ (x j)) w g → Λ.red g * v = v' * Λ.red g
  | false => ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (ξ : Fin m → L) (G : CoreArithmeticNs3620 Λ L) (ev : IC (Set.range ξ) →+* ℂ),
      G.ConvexMeasureSitesNs2 I ξ → G.IsArtinGaloisEqPred476 I (val ev) x → (∀ i, val ev (ξ i) = S i) →
      (∀ f : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) → ∃ s : Finset (IC (Set.range ξ)),
        ∀ (τ : L ≃+* L) g, (∀ i, τ (ξ i) = ξ i) → (∀ a ∈ s, w.valuation (val ev (τ a - a)) < 1) →
          (∀ a, τ (G.U false a) = Λ.absDef_436 g (G.U false) a) → CoreArithmeticNs782 Λ v g
structure ArtinGaloisNs2300 (ζ : ℂ) (x : Bool → IsPolynomialRingsEqPred490 D.n ℝ) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : mvpolyPolyDef_588 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ArtinGaloisNs80 S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 Q X (2 ^ X) ∧ T 0 = ξ I.z * aeval ξ Q
  loc : ArtinGaloisNs1958 I ζ x S
  ty : Is I X ξ
end
def PolynomialRingsNs2324 (C : D.LinearRecurrenceNs6) : Prop := ∃ c : ℕ, ∀ y k η, C.ArtinGaloisNs846 k y → C.PolynomialRingsNs56 k y η →
  ∃ N, D.CoreArithmeticNs2664 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def CanonicalHeights : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ m n, PolynomialRingsNs2324 C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : CoreArithmeticNs30 C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), ArtinGaloisNs2300 I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  IsComplexAnalyticMemPred8 D U (x false) → D.MatrixLinearNs80 U N₀ v → N₀ ≤ 2 ^ X →
  ConvexMeasurePermNs D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (CoreArithmeticNs1070 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < CoreArithmeticNs1070 ∧ CoreArithmeticNs1070 ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : CoreArithmeticNs428 C ζ m₀ l Y), l.Prime → ¬ l ∣ CoreArithmeticNs1070 → 2 ≤ Y →
    ∃ (G : CoreArithmeticNs3620 Λ L) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : mvpolyPolyDef_588 T →+* ℂ) (O : ValuationSubring L), ArtinGaloisNs2300 I ζ x S X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ∧ G.ConvexMeasureSitesNs2 I ξ ∧ G.IsArtinGaloisEqPred476 I (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16) x ∧
      CoreArithmeticNs82 T (G.K T ξ) (T 0 * aeval T J) ∧ MatrixLinearNs2372.CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, MatrixLinearNs100 Λ G.U (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[CoreArithmeticNs98 T] L), B.card * K ≤ c * Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) ∧ IsSaturated O B ∧
        ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ (ξ I.z)) < 1 → CoreArithmeticNs170 Λ (matrix_linear_exists_lem_470 l v) v' ξ G.U (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) I.t → tensor_liouville_le_lem_2 (G.K T ξ) σ ∈ B
def IsArtinGaloisPropPred134 (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → IsPolynomialRingsEqPred490 D.n ℝ) {k : AlgClosureLoc10} (y : Fin m → k) (v : CoreArithmeticNs1920 D.n ℤ) (𝒬 : Finset ℕ)
    (w : ℕ → ValuationSubring k) : Prop :=
  (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧ (w p).valuation (y I.z) < 1) ∧
  ∀ l Y (Λ : CoreArithmeticNs428 C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ (N₁ : ℕ) (v' : _), 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ p ∈ 𝒬, ¬ p ∣ N₁ →
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w p → CoreArithmeticNs3660 I Λ (matrix_linear_exists_lem_470 l v) v' P x (fun i => y i) O I.t
def IsFinrankPrimeValExistsPred : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ m₀ m c₁, PolynomialRingsNs2324 C → IsCoreArithmeticExistsPred432 C ζ m₀ → ∃ c : ℕ, ∀ (I : CoreArithmeticNs30 C m) x (k : AlgClosureLoc10) [NumberField k]
  (y : Fin m → k) U (N P : ℕ) v 𝒬 w, ArtinGaloisNs1958 I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → IsComplexAnalyticMemPred8 D U (x false) → D.MatrixLinearNs80 U N v →
  2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P → IsArtinGaloisPropPred134 I ζ m₀ c₁ P x y v 𝒬 w →
  ConvexMeasurePermNs D (x false) (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
end PureShimura.H
