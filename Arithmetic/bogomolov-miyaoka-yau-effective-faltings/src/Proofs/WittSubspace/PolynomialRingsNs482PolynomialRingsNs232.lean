import Proofs.WittSubspace.MilnorWoodSmoothForm
import Proofs.PolynomialRings.GenusCombinatoricsGraphEq

noncomputable section

open NumberField MvPolynomial Matrix MeasureTheory
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open Genus

variable {R : Type} [CommRing R]

abbrev PolynomialRingsNs232 (R : Type) [CommRing R] : Type := MvPolynomial (Fin 3) R

def genus (δ : ℕ) : ℕ := (δ - 1).choose 2

def value_2 (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : PolynomialRingsNs232 R) : R := aeval (fun m => G.coeff m) Δ

def deriv_sum_eq_lem_42 {A : Type} [CommRing A] [Algebra R A] (G : PolynomialRingsNs232 R) (x : Fin 3 → A) (i : Fin 3) : A := aeval x (pderiv i G)

def IsSuppCoeffSumIffPred (δ : ℕ) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : Prop := Δ.IsHomogeneous (3 * (δ - 1) ^ 2) ∧
  ∑ m ∈ Δ.support, (Δ.coeff m).natAbs ≤ 2 ^ (3 * δ) ^ 5 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (G : PolynomialRingsNs232 L),
    G.IsHomogeneous δ → (value_2 Δ G = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), deriv_sum_eq_lem_42 G x = 0)

def IsNodal (G : PolynomialRingsNs232 R) : Prop := ∀ (L : Type) [Field L] [Algebra R L] (x y : Fin 3 → L) (i : Fin 3), x i ≠ 0 → y i = 0 →
  aeval x G = 0 → deriv_sum_eq_lem_42 G x = 0 → (∀ j ≠ i, ∑ k, aeval x (pderiv k (pderiv j G)) * y k = 0) → y = 0

def IsDerivCoeffEqZeroPred (G : PolynomialRingsNs232 R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩) (ρ : R⸨X⸩) : Prop := aeval X G = 0 ∧
  (∀ i, (X i).coeff 0 = x i ∧ ∀ n < 0, (X i).coeff n = 0) ∧ (∀ n < 0, ρ.coeff n = 0) ∧ IsUnit (ρ.coeff 0) ∧
    X ⨯₃ (fun i => LaurentSeries.derivative R (X i)) = ρ • deriv_sum_eq_lem_42 G X

def LinearRecurrenceNs (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : Prop := ∀ l : Fin 3 → R, ∑ i, l i * (X i).coeff 0 = 0 →
  ∃ (n : ℕ) (H : PolynomialRingsNs232 R), H.IsHomogeneous n ∧ y * (∑ i, l i • X i) ^ n = aeval X H

def lin_indep_eq_lem (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ := Algebra.adjoin R {y | LinearRecurrenceNs X y}

def IsCoeffExistsPred28 (δ : ℕ) (G : PolynomialRingsNs232 R) (X : Fin 3 → R⸨X⸩) : Prop := G.IsHomogeneous δ ∧ IsSmoothForm G ∧
  G.coeff (Finsupp.single 2 δ) = 1 ∧ X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ ∃ ρ, IsDerivCoeffEqZeroPred G ![0, 1, 0] X ρ

def ArtinGaloisNs1256 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L],
  (∀ (a b : ℕ) (G H : PolynomialRingsNs232 L), 0 < a → 0 < b → G.IsHomogeneous a → H.IsHomogeneous b →
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0) ∧
  ∀ (m : ℕ) (F q : Fin 3 → PolynomialRingsNs232 L), (∀ i, (F i).IsHomogeneous m) → (∀ x, (∀ i, eval x (F i) = 0) → x = 0) →
    (∀ i, (q i).totalDegree < m) → ∑ i, q i * F i = 0 → q = 0

def IdealMatrixDetStruct : Prop := ∀ (L : Type) [Field L] (A : Matrix (Fin 3) (Fin 3) (PolynomialRingsNs232 L)),
  (∀ A', A' *ᵥ X = A *ᵥ X → A'.det - A.det ∈ Ideal.span (Set.range (A *ᵥ X))) ∧
    ∀ e : ℕ, (∀ i, X i ^ e ∈ Ideal.span (Set.range (A *ᵥ X))) → A.det ∉ Ideal.span (Set.range (A *ᵥ X))

def CombinatoricsGraphNs18 : Prop := ∀ δ, 2 ≤ δ → ∃ Δ, IsSuppCoeffSumIffPred δ Δ

def PolynomialRingsNs1300 : Prop := ∀ δ Δ, 3 ≤ δ → IsSuppCoeffSumIffPred δ Δ → ∀ (R : Type) [CommRing R] (G : PolynomialRingsNs232 R) (x : Fin 3 → R) (i : Fin 3)
  (I : Ideal R), G.IsHomogeneous δ → x i = 1 → (∀ j, deriv_sum_eq_lem_42 G x j ∈ I) → (eval x G = 0 → value_2 Δ G ∈ I ^ 2) ∧
    ∀ (y : Fin 3 → R) (k : Fin 3), eval x G ∈ I → y i = 0 → y k = 1 →
      (∀ j ≠ i, ∑ k, eval x (pderiv k (pderiv j G)) * y k ∈ I) → value_2 Δ G ∈ I ^ 2

def IsMvpolyPolyLogHeightExistsPred48 : Prop := ∀ δ Δ, 3 ≤ δ → IsSuppCoeffSumIffPred δ Δ → ∀ (G : PolynomialRingsNs232 ℂ) (x : Fin 3 → ℂ), G.IsHomogeneous δ →
  (∀ m, ‖G.coeff m‖ ≤ 1) → ‖value_2 Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 ∧
    (‖x‖ = 1 → eval x G = 0 → ‖value_2 Δ G‖ ≤ 2 ^ (3 * δ) ^ 7 * ‖deriv_sum_eq_lem_42 G x‖ ^ 2)

def ArtinGaloisNs3152 : Prop := ∀ δ Δ, 3 ≤ δ → IsSuppCoeffSumIffPred δ Δ → ∀ (O : Type) [CommRing O] [IsLocalRing O]
  [Finite (IsLocalRing.ResidueField O)] (G : PolynomialRingsNs232 O), G.IsHomogeneous δ →
    value_2 Δ G ∉ IsLocalRing.maximalIdeal O ^ 2 → IsNodal (map (IsLocalRing.residue O) G)

def PolynomialRingsNs2032 : Prop := ∀ δ Δ, 3 ≤ δ → IsSuppCoeffSumIffPred δ Δ → ∀ (O E : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E] (G : PolynomialRingsNs232 O) (x : Fin 3 → E)
  (X : Fin 3 → E⸨X⸩) (ρ c : E⸨X⸩) (i : Fin 3), G.IsHomogeneous δ → value_2 Δ G ≠ 0 → x ≠ 0 →
  IsDerivCoeffEqZeroPred (map (algebraMap O E) G) x X ρ → c ≠ 0 → (∀ j, ConvexMeasureNs78 (algebraMap O E).range (c * X j)) →
    (x i ^ (δ - 3) * ρ.coeff 0) ^ 2 * algebraMap O E (value_2 Δ G) ∈ (algebraMap O E).range ∧
      (IsNodal (map (IsLocalRing.residue O) G) → x i ^ (δ - 3) * ρ.coeff 0 ∈ (algebraMap O E).range)

def ConvexMeasureNs706 : Prop := ∀ (δ : ℕ) (G : PolynomialRingsNs232 ℂ) (U : Set ℂ) (X : ℂ → Fin 3 → ℂ), 2 ≤ δ → G.IsHomogeneous δ → IsSmoothForm G →
  IsOpen U → DifferentiableOn ℂ X U → (∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') →
    ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤ 100 * δ

def CoreArithmeticNs2700 : Prop := ∀ (δ a n : ℕ) (G H H' : PolynomialRingsNs232 ℂ) (x : Fin 3 → ℂ) (X : Fin 3 → ℂ⸨X⸩) (ρ c y z : ℂ⸨X⸩) (m : ℝ),
  3 ≤ δ → G.IsHomogeneous δ → IsSmoothForm G → x ≠ 0 → IsDerivCoeffEqZeroPred G x X ρ → CoreArithmeticEchelonNs2 a y → CoreArithmeticEchelonNs2 (a + 1) z →
  ConvexMeasureNs78 {w | ‖w‖ ≤ 1} y → ConvexMeasureNs78 {w | ‖w‖ ≤ 1} z → c ≠ 0 → (∀ j, c * X j ∈ Algebra.adjoin ℂ {y, z}) →
  H.IsHomogeneous n → H'.IsHomogeneous n → aeval X H' ≠ 0 → y * aeval X H' = z * aeval X H →
  (∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖deriv_sum_eq_lem_42 G w‖) → ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ * m ≤ 10 ^ 4 * δ

def PolynomialRingsNs634 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : PolynomialRingsNs232 R), G.IsHomogeneous δ →
  (eval ![0, 1, 0] G = 0 → IsUnit (deriv_sum_eq_lem_42 G (![0, 1, 0] : Fin 3 → R) 2) →
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ IsDerivCoeffEqZeroPred G ![0, 1, 0] X ρ) ∧ ∀ x X ρ, IsDerivCoeffEqZeroPred G x X ρ →
  (∀ y, y ∈ lin_indep_eq_lem X ↔ LinearRecurrenceNs X y) ∧
  (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsDerivCoeffEqZeroPred (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ)) ∧
  (∀ μ Φ, IsCoeffEqZeroPred6 μ Φ → (lin_indep_eq_lem X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = lin_indep_eq_lem (Φ ∘ X) ∧
    ∃ ρ', IsDerivCoeffEqZeroPred G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0) ∧
  (∀ (M : GL (Fin 3) R) (c : Rˣ) (G' : PolynomialRingsNs232 R), G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G' →
    lin_indep_eq_lem (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = lin_indep_eq_lem X ∧
      ∃ ρ', IsDerivCoeffEqZeroPred G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ') ∧
  (IsField R → x ≠ 0 → deriv_sum_eq_lem_42 G x ≠ 0 → ∀ X' ρ', IsDerivCoeffEqZeroPred G x X' ρ' →
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsCoeffEqZeroPred6 μ Φ ∧ (lin_indep_eq_lem X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = lin_indep_eq_lem X')

def IsIdealLinIndepSubmoduleExistsPred : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsLocalRing O] (G : PolynomialRingsNs232 O) (x : Fin 3 → O),
  G.IsHomogeneous δ → IsSmoothForm G → eval x G = 0 → (∃ i, IsUnit (x i)) → IsUnit ((δ + 2).factorial : O) →
    ∃ (M : GL (Fin 3) O) (c : Oˣ) (X : Fin 3 → O⸨X⸩), M.1 *ᵥ ![0, 1, 0] = x ∧
      IsCoeffExistsPred28 δ (C (c : O) * aeval (M.1.map C *ᵥ MvPolynomial.X) G) X

def IsMvpolyPolySumExistsPred2 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] [IsDomain R] (G : PolynomialRingsNs232 R) X, IsCoeffExistsPred28 δ G X →
  ∀ n (H : PolynomialRingsNs232 R), H.IsHomogeneous n → aeval X H = 0 → G ∣ H

def MatrixLinearNs8 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : PolynomialRingsNs232 R) X, IsCoeffExistsPred28 δ G X → ∃ θ : ℕ → Fin (genus δ) → R,
  ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : R →+* R'),
    (∀ c : ℕ →₀ R', (c.sum fun n a => a • (φ ∘ θ n)) = 0 ↔
      ∃ y ∈ lin_indep_eq_lem fun i => (X i).map φ, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) ∧
    (∀ y ∈ lin_indep_eq_lem fun i => (X i).map φ, (∀ n ≤ 0, y.coeff n = 0) → y = 0) ∧
    (IsField R' → Submodule.span R' (Set.range fun n => φ ∘ θ n) = ⊤)

def PlaneModel : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (G : PolynomialRingsNs232 O) X, IsCoeffExistsPred28 δ G X →
  ∃ D : CoreArithmeticNs2430 O (genus δ), D.CoreArithmeticModelNs ∧ ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'),
    (D.map φ).ring = lin_indep_eq_lem fun i => (X i).map φ

def IsWittSubspaceExistsPred34 : Prop := ∀ (δ : ℕ) (L : Type) [Field L] (G : PolynomialRingsNs232 L) X, IsCoeffExistsPred28 δ G X →
  (IsAlgClosed L → IsIntegrallyClosed (lin_indep_eq_lem X)) ∧ ∃ c ≠ (0 : L⸨X⸩), ∀ i, c * X i ∈ lin_indep_eq_lem X

def MatrixLinearNs148 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (g : ℕ) (D : CoreArithmeticNs2430 R g), 0 < g →
  IsUnit (small g : R) → D.CoreArithmeticModelNs → D.CoreArithmeticNs946 (fun _ : Unit => 1) → Algebra.Smooth R D.ring

def IsPrimeEqPred128 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : FinitePlace F)
  (O : Subring F) (D : CoreArithmeticNs2430 O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), 0 < g → (∀ a, a ∈ O ↔ w a ≤ 1) → w (small g) = 1 → D.CoreArithmeticModelNs →
  D.CoreArithmeticNs946 (fun _ : Unit => 1) → IsCoeffEqZeroPred6 μ Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring → GoodReduction g A w.1

def SchemesCurvesNs12 : Prop := ∀ δ Δ, 3 ≤ δ → IsSuppCoeffSumIffPred δ Δ → ∀ (F : Type) [Field F] [NumberField F] (G : PolynomialRingsNs232 F)
  (x : Fin 3 → F), G.IsHomogeneous δ → IsSmoothForm G → eval x G = 0 → x ≠ 0 → ∃ X ρ, IsDerivCoeffEqZeroPred G x X ρ ∧
    IsPointedCurve (genus δ) (lin_indep_eq_lem X) ∧ (∀ (w : FinitePlace F) (a : F), w (small (genus δ)) = 1 →
      (∀ m, w (a * G.coeff m) ≤ 1) → w (value_2 Δ (C a * G)) = 1 → GoodReduction (genus δ) (lin_indep_eq_lem X) w.1) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (v : AbsoluteValue E ℝ) (ι : lin_indep_eq_lem X →ₐ[F] E⸨X⸩) μ, IsDisc (genus δ) v ι μ →
      ∃ (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩) (n : ℕ) (H H' : PolynomialRingsNs232 E),
        IsDerivCoeffEqZeroPred (map (algebraMap F E) G) (algebraMap F E ∘ x) X' ρ' ∧ ρ'.coeff 0 = μ * algebraMap F E (ρ.coeff 0) ∧
        CoreArithmeticEchelonNs2 (2 * genus δ) y ∧ CoreArithmeticEchelonNs2 (2 * genus δ + 1) z ∧ ConvexMeasureNs78 {w | v w ≤ 1} y ∧ ConvexMeasureNs78 {w | v w ≤ 1} z ∧ c ≠ 0 ∧
        (∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) ∧ H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X' H' ≠ 0 ∧
        y * aeval X' H' = z * aeval X' H

def IsWittSubspaceLePred24 : Prop := ∀ (δ r : ℕ) (ε B : ℝ), 3 ≤ δ → 0 ≤ ε → ε ≤ 1 → PointHeightAt (genus δ) r ε B →
  MvpolyPolyLogHeightStruct18 δ r (3 * (δ - 1) ^ 2 * ε) (max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (genus δ)))

def CoreArithmeticNs3310 : Prop := IsPolynomialRingsLePred186 → IsWittSubspaceLePred128 ∧ IsWittSubspaceExistsPred214

end Arithmetic2.MilnorWood.PolynomialRingsNs482
