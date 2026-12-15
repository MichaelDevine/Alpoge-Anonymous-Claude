import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs1732

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial CoreArithmeticNs3662 Module IntermediateField
open scoped Classical

def CoreArithmeticNs3454 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K], p k K

structure AbsFinrankStruct (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  const (c : k) : mvpolyPolyDef_1002 k (algebraMap k K c) = 0
  add (f g : K) : mvpolyPolyDef_1002 k (f + g) ≤ mvpolyPolyDef_1002 k f + mvpolyPolyDef_1002 k g
  mul (f g : K) : mvpolyPolyDef_1002 k (f * g) ≤ mvpolyPolyDef_1002 k f + mvpolyPolyDef_1002 k g
  inv (f : K) : mvpolyPolyDef_1002 k f⁻¹ = mvpolyPolyDef_1002 k f
  rank (f : K) : (∀ c, f ≠ algebraMap k K c) → mvpolyPolyDef_1002 k f = finrank k⟮f⟯ K ∧ 0 < mvpolyPolyDef_1002 k f
  zeros (f : K) : f ≠ 0 → {P : Place k K | P.suppSumProdDef 1 f}.Finite ∧ {P : Place k K | P.suppSumProdDef 1 f}.ncard ≤ mvpolyPolyDef_1002 k f ∧
    {P : Place k K | ¬P.suppSumProdDef 0 f}.Finite ∧ {P : Place k K | ¬P.suppSumProdDef 0 f}.ncard ≤ mvpolyPolyDef_1002 k f
  ord (f : K) (P : Place k K) : (P.nat_deg_exists_lem f).natAbs ≤ mvpolyPolyDef_1002 k f
  le (f : K) (e : ℕ) : mvpolyPolyDef_1002 k f ≤ e ↔ ∃ E : SchemesCurvesNs8 k K, 0 ≤ E ∧ E.deg_ne_lem ≤ e ∧ f ∈ matrixDef_200 k E
  list (f : K) (e : ℕ) : mvpolyPolyDef_1002 k f ≤ e ↔ ∃ Q : Fin e → Place k K, ∀ P, ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧
    P.suppSumProdDef (-A.card) f

def IsMatrixLinearEqPred566 : Prop := CoreArithmeticNs3454 AbsFinrankStruct

structure NcardAbsStruct6 (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  matrix_linear_ne_zero_lem_412 (X : Frame k K) : {P | X.K P ≠ 0}.ncard ≤ 2 * genus k K + 4 * mvpolyPolyDef_1002 k X.x
  form (X : Frame k K) (w : ℕ) : ∀ φ ∈ X.R w 0, mvpolyPolyDef_1002 k φ ≤ w * (2 * genus k K + 2 * mvpolyPolyDef_1002 k X.x)
  deriv_sum_eq_of_coeff_lem (X : Frame k K) (f : K) : mvpolyPolyDef_1002 k (X.D f) ≤ 2 * mvpolyPolyDef_1002 k f + 2 * genus k K + 2 * mvpolyPolyDef_1002 k X.x
  single (P : Place k K) : ∃ f : K, mvpolyPolyDef_1002 k f ≤ genus k K + 1 ∧ ∀ Q : Place k K, Q.suppSumProdDef 1 f ↔ Q = P
  param (P : Place k K) : ∃ u : K, mvpolyPolyDef_1002 k u ≤ 2 * genus k K + 1 ∧ P.nat_deg_exists_lem u = 1
  mem (X : Frame k K) (w : ℕ) (φ : K) : φ ∈ X.R w 0 ↔ ∀ P : Place k K, ∃ u : K, P.nat_deg_exists_lem u = 1 ∧ P.suppSumProdDef 0 (φ / X.D u ^ w)
  rank (X : Frame k K) : finrank k (X.R 1 0) = genus k K
  ext (X Y : Frame k K) : X.x = Y.x → X = Y

def IsMatrixLinearEqPred118 : Prop := CoreArithmeticNs3454 NcardAbsStruct6

def IsMvpolyPolyTotDegExistsPred34 : Prop := CoreArithmeticNs3454 fun k K _ _ _ => ∀ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) k) (n : ℕ),
  adjoin k (Set.range z) = ⊤ → G ≠ 0 → G.totalDegree ≤ n → aeval z G = 0 →
    (∀ j, mvpolyPolyDef_1002 k (z j) ≤ n) ∧ genus k K ≤ n ^ 2 ∧ ∃ j, ∀ c, z j ≠ algebraMap k K c

structure IrredMvpolyPolyStruct : Prop where
  combinatorics_graph_eq_lem_462 (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) : (∀ j, p.degreeOf j ≤ D) → matrix_linear_eq_of_mvpoly_poly_lem_274 D (fun m => p.coeff
    (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p
  deg (D : ℕ) (y) : (matrix_linear_eq_of_mvpoly_poly_lem_274 D y).totalDegree ≤ 2 * D
  null (C : ArtinGaloisNs1732) (p : MvPolynomial (Fin 2) ℂ) : aeval C.z p = 0 ↔ ∀ a, C.ArtinGaloisNs2186 a → eval a p = 0
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (C : ArtinGaloisNs1732) (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → aeval C.z G = 0 →
    ∃ G', Irreducible G' ∧ G' ∣ G ∧ aeval C.z G' = 0
  on (C : ArtinGaloisNs1732) (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → aeval C.z G = 0 → ∀ a, C.ArtinGaloisNs2186 a ↔ eval a G = 0
  polynomial_rings_mem_of_has_deriv_deriv_lem (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → ∃ C : ArtinGaloisNs1732, aeval C.z G = 0
  core_arithmetic_eq_lem_20320 {Γ : ComplexAnalyticNs64} {D : Γ.P → ℕ} {y a} : ArtinGaloisNs2378 D → PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) y → PolynomialRingsNs1110 Γ (fun _ => Fin 2) a →
    PolynomialRingsNs1346 Γ fun π x => eval (a π x) (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x))
  prop_fld_592 {Γ : ComplexAnalyticNs64} {D : Γ.P → ℕ} {y} : ArtinGaloisNs2378 D → PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) y →
    PolynomialRingsNs30 Γ fun π x => Irreducible (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)) ∧ (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x)).totalDegree ≤ D π

def CoreArithmeticNs42 : Prop := ∀ (C : ArtinGaloisNs1732) (n : ℕ), C.PolynomialRingsLemmasNs n → (∀ D y, mvpolyPolyDef_1002 ℂ (C.linearRecurrenceDef D y) ≤ 4 * D * n) ∧
  ∀ (f : C.K) (D : ℕ), mvpolyPolyDef_1002 ℂ f + (n + 1) ^ 2 ≤ D → ∃ y, f = C.linearRecurrenceDef D y

def ArtinGaloisNs24 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K] (u v : K) (D : ℕ), mvpolyPolyDef_1002 ℂ u < D →
  mvpolyPolyDef_1002 ℂ v < D → ((∃ P : Place ℂ K, P.suppSumProdDef 1 u ∧ P.suppSumProdDef 1 v) ↔ ∀ y, aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) = 0 → y (0, 0) = 0) ∧
    ∀ (X : Frame ℂ K) (ψ : K), X.x = u → (ψ = X.D v ↔ ∀ y, aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) = 0 →
      aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ = 0)

structure MatrixLinearStruct204 : Prop where
  el {Γ : ComplexAnalyticNs64} {C} {D : Γ.P → ℕ} {y} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 D → PolynomialRingsNs1110 Γ (fun _ => Bool × ℕ × ℕ) y →
    ArtinGaloisNs1644 Γ C fun π x => (C π x).linearRecurrenceDef (D π) (y π x)
  eq {Γ C φ ψ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs1644 Γ C ψ → PolynomialRingsNs30 Γ fun π x => φ π x = ψ π x
  const {Γ C a} : ConvexMeasureNs1422 Γ C → PolynomialRingsNs1346 Γ a → ArtinGaloisNs1644 Γ C fun π x => algebraMap ℂ _ (a π x)
  gen {Γ : ComplexAnalyticNs64} {C} (j : Γ.P → Fin 2) : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C fun π x => (C π x).z (j π)
  add {Γ C φ ψ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs1644 Γ C ψ → ArtinGaloisNs1644 Γ C fun π x => φ π x + ψ π x
  mul {Γ C φ ψ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs1644 Γ C ψ → ArtinGaloisNs1644 Γ C fun π x => φ π x * ψ π x
  inv {Γ C φ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs1644 Γ C fun π x => (φ π x)⁻¹
  graph {Γ : ComplexAnalyticNs64} {C} {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 e → (∀ π x, mvpolyPolyDef_1002 ℂ (φ π x) ≤ e π) →
    (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) ψ, ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) ψ → PolynomialRingsNs30 Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) →
      ArtinGaloisNs1644 Γ C φ
  ex {Γ : ComplexAnalyticNs64} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 e →
    (∀ π x f, R π x f → ∃ f', (∀ w, mvpolyPolyDef_1002 ℂ (f' w) ≤ e π) ∧ R π x f') → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) f,
      ArtinGaloisNs2468 Γ' (ρ.sumDef_12 C) (fun π => W (ρ.par π)) f → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) →
        PolynomialRingsNs30 Γ fun π x => ∃ f, R π x f

structure MatrixLinearStruct66 : Prop extends MatrixLinearStruct204 where
  val_fld_1770 {Γ C} : ConvexMeasureNs1422 Γ C → ∃ g : Γ.P → ℕ, ArtinGaloisNs2378 g ∧ ∀ π x, genus ℂ (C π x).K ≤ g π
  zero {Γ C} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C fun _ _ => 0
  one {Γ C} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C fun _ _ => 1
  nat {Γ : ComplexAnalyticNs64} {C} {n : Γ.P → ℕ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 n → ArtinGaloisNs1644 Γ C fun π _ => n π
  sub {Γ C φ ψ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs1644 Γ C ψ → ArtinGaloisNs1644 Γ C fun π x => φ π x - ψ π x
  div {Γ C φ ψ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs1644 Γ C ψ → ArtinGaloisNs1644 Γ C fun π x => φ π x / ψ π x
  smul {Γ C a φ} : ConvexMeasureNs1422 Γ C → PolynomialRingsNs1346 Γ a → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs1644 Γ C fun π x => a π x • φ π x
  pow {Γ : ComplexAnalyticNs64} {C φ} {n : Γ.P → ℕ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs2378 n → ArtinGaloisNs1644 Γ C fun π x => φ π x ^ n π
  zpow {Γ : ComplexAnalyticNs64} {C φ} {n : Γ.P → ℤ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs2378 n → ArtinGaloisNs1644 Γ C fun π x => φ π x ^ n π
  sum {Γ : ComplexAnalyticNs64} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : ConvexMeasureNs1422 Γ C → FewOptimal J → ArtinGaloisNs2468 Γ C J φ →
    ArtinGaloisNs1644 Γ C fun π x => ∑ j, φ π x j
  prod {Γ : ComplexAnalyticNs64} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : ConvexMeasureNs1422 Γ C → FewOptimal J → ArtinGaloisNs2468 Γ C J φ →
    ArtinGaloisNs1644 Γ C fun π x => ∏ j, φ π x j
  matrix_linear_eq_of_mvpoly_poly_lem_274 {Γ : ComplexAnalyticNs64} {C φ ψ y} {D : Γ.P → ℕ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 D → ArtinGaloisNs1644 Γ C φ → ArtinGaloisNs1644 Γ C ψ → PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) y →
    ArtinGaloisNs1644 Γ C fun π x => aeval ![φ π x, ψ π x] (matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x))
  prop_fld_454 {Γ : ComplexAnalyticNs64} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 e →
    (∀ π x f, R π x f → ∃ f', mvpolyPolyDef_1002 ℂ f' ≤ e π ∧ R π x f') → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) f,
      ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) f → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → PolynomialRingsNs30 Γ fun π x => ∃ f, R π x f
  prop_fld_2034 {Γ : ComplexAnalyticNs64} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 e →
    (∀ π x, (∀ f, mvpolyPolyDef_1002 ℂ f ≤ e π → R π x f) → ∀ f, R π x f) → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) f,
      ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) f → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → PolynomialRingsNs30 Γ fun π x => ∀ f, R π x f
  deriv_sum_eq_of_coeff_lem {Γ : ComplexAnalyticNs64} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} : ConvexMeasureNs1422 Γ C → (ArtinGaloisNs1644 Γ C fun π x => (X π x).x) → ArtinGaloisNs1644 Γ C φ →
    ArtinGaloisNs1644 Γ C fun π x => (X π x).D (φ π x)
  prop_fld_1716 {Γ : ComplexAnalyticNs64} {C} {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ) : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 e →
    (∀ π x X, R π x X → ∃ X', mvpolyPolyDef_1002 ℂ X'.x ≤ e π ∧ R π x X') → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.sumDef_12 C π x).K), (ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) fun π x => (X π x).x) →
        PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) → PolynomialRingsNs30 Γ fun π x => ∃ X, R π x X
  indep {Γ : ComplexAnalyticNs64} {C} {J : Γ.P → Type} {φ} : ConvexMeasureNs1422 Γ C → FewOptimal J → ArtinGaloisNs2468 Γ C J φ →
    PolynomialRingsNs30 Γ fun π x => LinearIndependent ℂ (φ π x)
  span {Γ : ComplexAnalyticNs64} {C} {J : Γ.P → Type} {φ ψ} : ConvexMeasureNs1422 Γ C → FewOptimal J → ArtinGaloisNs2468 Γ C J φ → ArtinGaloisNs1644 Γ C ψ →
    PolynomialRingsNs30 Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x))

structure MatrixLinearStruct74 : Prop where
  zero {Γ C Q φ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1704 Γ C Q → ArtinGaloisNs1644 Γ C φ → PolynomialRingsNs30 Γ fun π x => (Q π x).suppSumProdDef 1 (φ π x)
  ex {Γ : ComplexAnalyticNs64} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → Place ℂ (C π x).K) → Prop} : ConvexMeasureNs1422 Γ C → FewOptimal W →
    (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) Q, ArtinGaloisNs3060 Γ' (ρ.sumDef_12 C) (fun π => W (ρ.par π)) Q →
      PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → PolynomialRingsNs30 Γ fun π x => ∃ Q, R π x Q

structure MatrixLinearStruct16 : Prop extends MatrixLinearStruct74 where
  prop_fld_454 {Γ : ComplexAnalyticNs64} {C} {R : ∀ π x, Place ℂ (C π x).K → Prop} : ConvexMeasureNs1422 Γ C → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) Q,
    ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) Q → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → PolynomialRingsNs30 Γ fun π x => ∃ Q, R π x Q
  prop_fld_2034 {Γ : ComplexAnalyticNs64} {C} {R : ∀ π x, Place ℂ (C π x).K → Prop} : ConvexMeasureNs1422 Γ C → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) Q,
    ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) Q → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → PolynomialRingsNs30 Γ fun π x => ∀ Q, R π x Q
  eq {Γ C Q Q'} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1704 Γ C Q → ArtinGaloisNs1704 Γ C Q' → PolynomialRingsNs30 Γ fun π x => Q π x = Q' π x
  val {Γ C Q φ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1704 Γ C Q → ArtinGaloisNs1644 Γ C φ → PolynomialRingsNs1346 Γ fun π x => (Q π x).val (φ π x)
  param {Γ C Q φ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1704 Γ C Q → ArtinGaloisNs1644 Γ C φ → PolynomialRingsNs30 Γ fun π x => (Q π x).nat_deg_exists_lem (φ π x) = 1
  ge {Γ : ComplexAnalyticNs64} {C Q φ} {n : Γ.P → ℤ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 n → ArtinGaloisNs1704 Γ C Q → ArtinGaloisNs1644 Γ C φ →
    PolynomialRingsNs30 Γ fun π x => (Q π x).suppSumProdDef (n π) (φ π x)
  prop_fld_1176 {Γ : ComplexAnalyticNs64} {C φ} {e : Γ.P → ℕ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 e → ArtinGaloisNs1644 Γ C φ → PolynomialRingsNs30 Γ fun π x => mvpolyPolyDef_1002 ℂ (φ π x) ≤ e π
  core_arithmetic_eq_lem_11162 {Γ : ComplexAnalyticNs64} {C Q} {X : ∀ π x, Frame ℂ (C π x).K} : ConvexMeasureNs1422 Γ C → (ArtinGaloisNs1644 Γ C fun π x => (X π x).x) → ArtinGaloisNs1704 Γ C Q →
    PolynomialRingsNs30 Γ fun π x => (X π x).K (Q π x) = 0
  form {Γ : ComplexAnalyticNs64} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : ConvexMeasureNs1422 Γ C → (ArtinGaloisNs1644 Γ C fun π x => (X π x).x) →
    ArtinGaloisNs2378 w → ArtinGaloisNs1644 Γ C φ → PolynomialRingsNs30 Γ fun π x => φ π x ∈ (X π x).R (w π) 0
  forms {Γ : ComplexAnalyticNs64} {C} {J : Γ.P → Type} {φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : ConvexMeasureNs1422 Γ C →
    (ArtinGaloisNs1644 Γ C fun π x => (X π x).x) → ArtinGaloisNs2378 w → FewOptimal J → ArtinGaloisNs2468 Γ C J φ →
      PolynomialRingsNs30 Γ fun π x => Submodule.span ℂ (Set.range (φ π x)) = (X π x).R (w π) 0
  genus {Γ : ComplexAnalyticNs64} {C} {g : Γ.P → ℕ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs2378 g → PolynomialRingsNs30 Γ fun π x => genus ℂ (C π x).K = g π
  artin_galois_lt_of_sum_lem {Γ : ComplexAnalyticNs64} {C φ} {ψ : ∀ π x, Place ℂ (C π x).K → ℂ} : ConvexMeasureNs1422 Γ C → ArtinGaloisNs1644 Γ C φ → (∀ π x, φ π x ≠ 0) →
    (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) Q, ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) Q → PolynomialRingsNs1346 Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) →
      PolynomialRingsNs1346 Γ fun π x => ∑ᶠ (y : Place ℂ (C π x).K) (_ : y.suppSumProdDef 1 (φ π x)), ψ π x y

def IsMatrixLinearEqPred170 (Γ : ComplexAnalyticNs64) (R : ∀ π, Γ.X π → ArtinGaloisNs1732 → Prop) : Prop := ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) C, ConvexMeasureNs1422 Γ' C →
  PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (C π x)

structure MvpolyPolyStruct160 : Prop where
  ex {Γ : ComplexAnalyticNs64} {R} {n : Γ.P → ℕ} : ArtinGaloisNs2378 n → IsMatrixLinearEqPred170 Γ R → PolynomialRingsNs30 Γ fun π x => ∃ C : ArtinGaloisNs1732, C.PolynomialRingsLemmasNs (n π) ∧ R π x C
  list (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → ∃ (m : ℕ) (T : Fin m → ArtinGaloisNs1732), ∀ C : ArtinGaloisNs1732, aeval C.z G = 0 →
    ∃ i, ∀ Γ R, IsMatrixLinearEqPred170 Γ R → ∀ π x, R π x C ↔ R π x (T i)
  all {P : Type} [PolynomialRingsNs10 P] {n : P → ℕ} : ArtinGaloisNs2378 n → ∃ (Γ : ComplexAnalyticNs64) (ρ : Hom Γ (.ArtinGaloisStruct12 P)) (C : _), ConvexMeasureNs1422 Γ C ∧
    ∃ s : P → Γ.P, ArtinGaloisNs2378 s ∧ (∀ π, ρ.par (s π) = π) ∧ ∀ π (C₀ : ArtinGaloisNs1732), C₀.PolynomialRingsLemmasNs (n π) → ∃ x : Γ.X (s π), C _ x = C₀

def IsMatrixLinearEqPred1920 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEqPred566
def IsMatrixLinearEqPred1492 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEqPred566 → IsMatrixLinearEqPred118
def IsMatrixLinearEqPred194 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEqPred566 → IsMvpolyPolyTotDegExistsPred34
def IsMatrixLinearEqPred1676 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct68 → ArtinGaloisStruct208 → IrredMvpolyPolyStruct
def IsMatrixLinearEqPred212 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEqPred566 → IsMvpolyPolyTotDegExistsPred34 → IrredMvpolyPolyStruct → CoreArithmeticNs42
def IsCoreArithmeticEqPred2476 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEqPred566 → IrredMvpolyPolyStruct → ArtinGaloisNs24
def IsMatrixLinearEqPred1754 : Prop := ArtinGaloisStruct68 → ArtinGaloisStruct208 → IsMatrixLinearEqPred566 → IsMvpolyPolyTotDegExistsPred34 → IrredMvpolyPolyStruct → CoreArithmeticNs42 → MatrixLinearStruct204
def IsMatrixLinearEqPred1054 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct68 → ArtinGaloisStruct208 → IsMatrixLinearEqPred566 → IsMatrixLinearEqPred118 → IsMvpolyPolyTotDegExistsPred34 → ArtinGaloisNs24 → MatrixLinearStruct204 → MatrixLinearStruct66
def IsMatrixLinearEqPred788 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct68 → ArtinGaloisStruct208 → IsMatrixLinearEqPred566 → IsMatrixLinearEqPred118 → CoreArithmeticNs42 → ArtinGaloisNs24 → MatrixLinearStruct66 → MatrixLinearStruct74
def IsMatrixLinearEqPred1022 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct68 → ArtinGaloisStruct208 → IsMatrixLinearEqPred566 → IsMatrixLinearEqPred118 → IsMvpolyPolyTotDegExistsPred34 → MatrixLinearStruct66 → MatrixLinearStruct74 → MatrixLinearStruct16
def IsMatrixLinearEqPred1644 : Prop := ArtinGaloisStruct68 → ArtinGaloisStruct208 → IrredMvpolyPolyStruct → MvpolyPolyStruct160

end Arithmetic2.EffectiveForm
