import Proofs.PolynomialRings.PolynomialRingsNs1198MvpolyPolyFinrank
import Proofs.CoreArithmetic.MatrixLinearNs2554Uniform2
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open Module Filter Matrix
open Fintype (card)
abbrev Q := AlgebraicClosure ℚ
abbrev ArtinGaloisNs220 := IntermediateField ℚ Q
abbrev MatrixLinearOneNs2 := AbsoluteValue Q ℝ
def absDef_436 (k R : ℕ) : ℕ := (2 ^ ·)^[20 * k] (R + 65536)
section IsCombinatoricsGraphIffPred16
variable {ι κ T D : Type}
def ht [Finite ι] (x : ι → Q) : ℝ :=
  sSup {r | ∃ (F : ArtinGaloisNs220) (_ : NumberField F) (y : ι → F), x = (fun i => (y i : Q)) ∧ r = Height.logHeight y / finrank ℚ F}
def mvpoly_poly_eq_lem (x : ι → Q) : Option ι → Q := fun o => o.elim 1 x
def ConvexMeasureNs1122 (x y : ι → Q) : Prop := ∃ c : Q, c ≠ 0 ∧ x = c • y
def ArtinGaloisNs846 (k : ArtinGaloisNs220) (x : ι → Q) : Prop := ∀ i, x i ∈ k
def ArtinGaloisNs2824 (k : ArtinGaloisNs220) (x : ι → Q) : Prop := ∃ y, ArtinGaloisNs846 k y ∧ ConvexMeasureNs1122 x y
def val_iff_lem_8 (v : MatrixLinearOneNs2) (x : ι → Q) : ℝ := ⨆ i, v (x i)
open Classical in
def wt (v : MatrixLinearOneNs2) (C : ℕ) : ℝ := if IsNonarchimedean v then 1 else C
def sum_iff_lem_44 (x : ι → Q) (y : κ → Q) : ι × κ → Q := fun p => x p.1 * y p.2
def prod_eq_lem_2 (e : ℕ) (x : ι → Q) : (Fin e → ι) → Q := fun w => ∏ s, x (w s)
abbrev ArtinGaloisNs1316 (e : ℕ) (ι : Type) := (Fin e → ι) → Q
abbrev CoreArithmeticNs1810 (ι : Type) := Matrix (ι × ι) ((Fin 2 → ι) × (Fin 2 → ι)) Q
variable [Fintype ι] [Fintype κ] [AddCommGroup T] [AddCommGroup D]
def schemes_curves_eq_lem_2 (L : CoreArithmeticNs1810 ι) (x y : ι → Q) : ι × ι → Q := L *ᵥ sum_iff_lem_44 (prod_eq_lem_2 2 x) (prod_eq_lem_2 2 y)
structure MatrixLinearStruct4 (x : T → ι → Q) (L : CoreArithmeticNs1810 ι) : Prop where
  ne : ∀ a, x a ≠ 0
  add : ∀ a b, ConvexMeasureNs1122 (schemes_curves_eq_lem_2 L (x a) (x b)) (sum_iff_lem_44 (x (a + b)) (x (a - b)))
def PolynomialRingsNs34 (ξ : D → ι → Q) (L : CoreArithmeticNs1810 ι) : Prop := ∀ a b, schemes_curves_eq_lem_2 L (ξ a) (ξ b) = sum_iff_lem_44 (ξ (a + b)) (ξ (a - b))
omit [AddCommGroup T] in
def core_arithmetic_eq_lem_154 (x : T → ι → Q) (S : Set T) : Set T := {b | ∀ e (p : ArtinGaloisNs1316 e ι), (∀ a ∈ S, p ⬝ᵥ prod_eq_lem_2 e (x a) = 0) → p ⬝ᵥ prod_eq_lem_2 e (x b) = 0}
def ArtinGaloisJoinNs (S : Set T) (n : ℕ) : Set T := {a | ∃ l : List T, l.length ≤ n ∧ (∀ b ∈ l, b ∈ S ∨ -b ∈ S) ∧ l.sum = a}
def coeff_sum_mem_lem_80 (h : T → ℝ) (a : T) : ℝ := limUnder atTop fun n : ℕ => h (n • a) / n ^ 2
def IsMatrixLinearLePred34 (q : T → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b
def CoreArithmeticNs2110 (h : T → ℝ) : Prop := (∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (nhds (coeff_sum_mem_lem_80 h a))) ∧ IsMatrixLinearLePred34 (coeff_sum_mem_lem_80 h)
omit [AddCommGroup D] in
def ArtinGaloisNs2104 (ξ : D → ι → Q) (H : ℝ) : Prop := ∀ n (a : Fin n → D), ht (fun p : Fin n × ι => ξ (a p.1) p.2) ≤ H
omit [AddCommGroup T] [Fintype ι] in
def PolynomialRingsNs2168 (x : T → ι → Q) (P : MvPolynomial ι Q) : Prop := ∀ a (c : Q), P.eval (c • x a) = 0
omit [AddCommGroup T] [Fintype ι] in
structure MatrixLinearNs2040 (x : T → ι → Q) : Prop where
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : ∀ P P', PolynomialRingsNs2168 x (P * P') → PolynomialRingsNs2168 x P ∨ PolynomialRingsNs2168 x P'
  lin : ∀ P, PolynomialRingsNs2168 x P → P.IsHomogeneous 1 → P = 0
  matrix_linear_prop_lem_2132 : ∀ P P' n (c : Fin n → MvPolynomial ι Q), ¬ PolynomialRingsNs2168 x P' → (∀ i, (c i).IsHomogeneous (n - i)) →
    PolynomialRingsNs2168 x (P ^ n + ∑ i, c i * P ^ i.1 * P' ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ PolynomialRingsNs2168 x (P - L * P')
omit [AddCommGroup T] in
def CutOutInWeight (β : ℕ) (x : T → ι → Q) : Prop :=
  ∀ y ≠ 0, (∀ p : ArtinGaloisNs1316 β ι, (∀ a, p ⬝ᵥ prod_eq_lem_2 β (x a) = 0) → p ⬝ᵥ prod_eq_lem_2 β y = 0) → ∃ a, ConvexMeasureNs1122 y (x a)
structure WittSubspaceNs24 (k : ArtinGaloisNs220) (R : ℕ) (ξ : D → ι → Q) : Prop where
  exact : ∃ L, PolynomialRingsNs34 ξ L
  fin : ∀ a, (Set.range fun n : ℕ => ξ (n • a)).Finite
  galois_mem_lem_4 : ∀ (s : Q ≃ₐ[k] Q) (a b : D), ∃ U : D →+ D, ∀ m n : ℤ, s ∘ ξ (m • a + n • b) = ξ (U (m • a + n • b))
  coreArithmeticDef_1336 : ∃ (o : ι) (n : ℕ) (t : Fin n → D), 0 < n ∧ n ≤ R ∧ (∀ a i, ∃ a' ζ, IsOfFinOrder ζ ∧ ξ a i = ζ * ξ a' o) ∧
    ∀ a, ∃ ζ : Fin n → Q, (∀ j, IsOfFinOrder (ζ j)) ∧ ∑ j, ζ j * ξ (a + t j) o = n * ξ a o ∧
      ∀ i ≠ o, ∑ j, ζ j * ξ (a + t j) i = 0
structure MatrixLinearNs2322 (k : ArtinGaloisNs220) (R β : ℕ) (x : T → ι → Q) (ξ : D → ι → Q) (τ : D →+ T) : Prop where
  fd : FiniteDimensional ℚ k
  le : card ι + β + 5 ≤ R ∧ 0 < β ∧ 2 ≤ card ι
  inj : ∀ a b, ConvexMeasureNs1122 (x a) (x b) → a = b
  par : ∀ a, ConvexMeasureNs1122 (ξ a) (x (τ a))
  dense : ∀ b, b ∈ core_arithmetic_eq_lem_154 x (Set.range τ)
  ext : ∀ L, PolynomialRingsNs34 ξ L → MatrixLinearStruct4 x L
  cut : CutOutInWeight β x
  matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2040 x
  tor : WittSubspaceNs24 k R ξ
structure ComplexAnalyticNs60 (k : ArtinGaloisNs220) {β : ℕ} (x : T → ι → Q) (ξ : D → ι → Q) (L : CoreArithmeticNs1810 ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q) : Prop where
  prop_fld_1972 : ∀ i, ArtinGaloisNs846 k (L i)
  prop_fld_1500 : ∀ i, ArtinGaloisNs846 k (G i)
  exact : ∃ c ∈ k, PolynomialRingsNs34 ξ (c • L)
  convexMeasureDef_696 : MatrixLinearStruct4 x L
  cut : ∀ y ≠ 0, G *ᵥ prod_eq_lem_2 β y = 0 ↔ ∃ a, ConvexMeasureNs1122 y (x a)
omit [Fintype ι] [Fintype κ] in
def co {α α' : Type} (F : Matrix ι α Q) (G : Matrix κ α' Q) : Option ((ι × α) ⊕ (κ × α')) → Q :=
  mvpoly_poly_eq_lem (Sum.elim (fun p => F p.1 p.2) fun p => G p.1 p.2)
def CoreArithmeticNs3204 (β : ℕ) (ξ : D → ι → Q) (H : ℝ) : Prop := ∃ (u : (ι → Q) ≃ₗ[Q] ι → Q) (r : ℕ) (F : Matrix ι (Fin 4 → ι) Q)
  (G : Matrix (Fin r) (Fin β → ι) Q), ht (co F G) ≤ H ∧ (∀ y, G *ᵥ prod_eq_lem_2 β y = 0 → F *ᵥ prod_eq_lem_2 4 y = 0 → y = 0) ∧
    ∀ a, G *ᵥ prod_eq_lem_2 β (u (ξ a)) = 0 ∧ F *ᵥ prod_eq_lem_2 4 (u (ξ a)) = u (ξ (2 • a))
omit [AddCommGroup T] in
def CoreArithmeticNs3170 (v : MatrixLinearOneNs2) (x : T → ι → Q) (L : CoreArithmeticNs1810 ι) : Prop :=
  (∀ i j, v (L i j) ≤ 1) ∧ ∀ a, val_iff_lem_8 v (x a) ^ 4 ≤ val_iff_lem_8 v (schemes_curves_eq_lem_2 L (x a) (x a))
omit [Fintype ι] in
def TensorLiouvilleNs68 (v : MatrixLinearOneNs2) (x y : ι → Q) : Prop := ∀ i j, v (x i * y j - x j * y i) < val_iff_lem_8 v x * val_iff_lem_8 v y
def MatrixLinearNs2764 (H : ℝ) (P : MatrixLinearOneNs2 → Prop) : Prop := ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H ∧ ∀ v : MatrixLinearOneNs2, IsNonarchimedean v → v N = 1 → P v
def matrixMatrixDef_4 {r : ℕ} (q : T → ℝ) (P : Fin r → T) : ℝ := (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2).det
end IsCombinatoricsGraphIffPred16
def IsPolynomialRingsPropPred60 (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], ArtinGaloisNs220 → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) → Prop) :
    Prop := ∀ (ι T D : Type) [Fintype ι] [AddCommGroup T] [AddCommGroup D] k R β (x : T → ι → Q) (ξ : D → ι → Q) τ,
  MatrixLinearNs2322 k R β x ξ τ → P k R β x ξ

def IsMatrixLinearLePred100 : Prop := (∀ k k' R R', k ≤ k' → R ≤ R' → absDef_436 k R ≤ absDef_436 k' R') ∧ (∀ k R, R + 65536 ≤ absDef_436 k R) ∧
  (∀ k R x, x ≤ absDef_436 k R → (x ^ x ^ x ^ x ^ x).factorial ≤ absDef_436 (k + 1) R) ∧ (∀ k k' R, absDef_436 k (absDef_436 k' R) ≤ absDef_436 (k + k' + 1) R) ∧
  (∀ k ≤ 99, ∀ R, 0 < R → absDef_436 k R ≤ ack 5 R) ∧ ∀ j R, 5 ≤ j → 2 ≤ R → ack j (ack j (ack j R)) ≤ ack (j + 1) (R + 3) ∧
    absDef_436 9 (ack j (absDef_436 9 R)) ≤ ack (j + 1) R
def wittDef : Prop := ∀ (ι F : Type) [Finite ι] [Field F] [NumberField F] (i : F →+* Q) (y : ι → F),
  ht (i ∘ y) = Height.logHeight y / finrank ℚ F
def IsMatrixLinearExistsPred430 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), 0 ≤ ht x ∧ (∀ x', ConvexMeasureNs1122 x x' → ht x = ht x') ∧
  (∀ s : Q →+* Q, ht (s ∘ x) = ht x) ∧ (x ≠ 0 → y ≠ 0 → ht (sum_iff_lem_44 x y) = ht x + ht y) ∧ (∀ e, ht (prod_eq_lem_2 e x) = e * ht x) ∧
  ((∀ j, y j = 0 ∨ ∃ i ζ, IsOfFinOrder ζ ∧ y j = ζ * x i) → ht y ≤ ht x) ∧ ht (mvpoly_poly_eq_lem (Sum.elim x y)) ≤ ht (mvpoly_poly_eq_lem x) + ht (mvpoly_poly_eq_lem y) ∧
  ∀ a : Matrix κ ι Q, ht (a *ᵥ x) ≤ ht (fun p : κ × ι => a p.1 p.2) + ht x + Real.log (card ι)
def LogStruct6 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (x : ι → Q) (y : κ → Q) (z : μ → Q) (Δ : Q) (a b C : ℕ),
  Δ ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < C → (∀ v : MatrixLinearOneNs2, v Δ * val_iff_lem_8 v x ^ a ≤ wt v C * val_iff_lem_8 v y ^ b * val_iff_lem_8 v z) → a * ht x ≤ Real.log C + b * ht y + ht z
def IsValIffPred16 : Prop := ∀ (ι : Type) [Fintype ι] (k : ArtinGaloisNs220) (x : ι → Q), FiniteDimensional ℚ k → ArtinGaloisNs846 k x →
  MatrixLinearNs2764 (finrank ℚ k * ht (mvpoly_poly_eq_lem x)) fun v => ∀ i, v (x i) ≤ 1
def MvpolyPolyIdealStruct58 : Prop := ∀ (ι : Type) [Fintype ι] (R : ℕ) (S : Set (MvPolynomial ι Q)), card ι ≤ R →
  (∀ P ∈ S, ∃ e ≤ R, P.IsHomogeneous e) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y = 0) →
    ∃ t ≤ absDef_436 1 R, ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span S
def IsAbsNeZeroPred40 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (R δ β : ℕ) (F : Matrix κ (Fin δ → ι) Q)
  (G : Matrix μ (Fin β → ι) Q), card ι + δ + β ≤ R → (∀ y, G *ᵥ prod_eq_lem_2 β y = 0 → F *ᵥ prod_eq_lem_2 δ y = 0 → y = 0) → ∃ Δ ≠ 0,
    (∀ k, ArtinGaloisNs846 k (co F G) → Δ ∈ k) ∧ ∀ v : MatrixLinearOneNs2, v Δ ≤ wt v (absDef_436 2 R) * val_iff_lem_8 v (co F G) ^ absDef_436 2 R ∧ ∀ y ≠ 0, G *ᵥ prod_eq_lem_2 β y = 0 →
      v Δ * val_iff_lem_8 v y ^ δ ≤ wt v (absDef_436 2 R) * val_iff_lem_8 v (co F G) ^ absDef_436 2 R * val_iff_lem_8 v (F *ᵥ prod_eq_lem_2 δ y)
def SumStruct4 : Prop := ∀ (α ι : Type) [Fintype ι] (k : ArtinGaloisNs220) (r : α → ι → Q), (∀ (s : Q ≃ₐ[k] Q) a, ∃ a', ConvexMeasureNs1122 (s ∘ r a) (r a')) →
  ∃ G : Matrix ι ι Q, (∀ i, ArtinGaloisNs846 k (G i)) ∧ (∀ p, (∀ a, p ⬝ᵥ r a = 0) ↔ p ∈ Submodule.span Q (Set.range G)) ∧
    ∀ H : ℝ, 0 ≤ H → (∀ a, ht (r a) ≤ H) → ∀ i, ht (mvpoly_poly_eq_lem (G i)) ≤ card ι * (H + card ι)
def IsLinIndepExistsPred20 : Prop := ∀ (α ι : Type) [Fintype ι] (k : ArtinGaloisNs220) (R : ℕ) (H : ℝ) (Y : α → ι → Q), FiniteDimensional ℚ k →
  card ι ≤ R → 0 ≤ H → (∀ a, ArtinGaloisNs846 k (Y a) ∧ ht (mvpoly_poly_eq_lem (Y a)) ≤ H) → MatrixLinearNs2764 (finrank ℚ k * absDef_436 1 R * (H + 1)) fun v => ∀ i j,
    (∀ a, (∀ l, v (Y a l) ≤ 1) → v (Y a i - Y a j) < 1) → ∀ y ∈ Submodule.span Q (Set.range Y), y ≠ 0 → v (y i - y j) < val_iff_lem_8 v y
def IsPolynomialRingsExistsPred454 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (e : Q →+* ℂ) (S : Set (MvPolynomial (ι ⊕ κ) ℂ)),
  (∀ P ∈ S, ∃ n, P.IsHomogeneous n) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y ∘ Sum.inl = 0 ∨ y ∘ Sum.inr = 0 → y = 0) →
    ∃ C : ℝ, ∀ (a : ι → Q) (b : κ → Q) (s t : ℂ), s • (e ∘ a) ≠ 0 →
      (∀ P ∈ S, P.eval (Sum.elim (s • (e ∘ a)) (t • (e ∘ b))) = 0) → |ht a - ht b| ≤ C

def AbsStruct78 : Prop := ∀ (T : Type) [AddCommGroup T] (h : T → ℝ) (C : ℝ), (∀ a, 0 ≤ h a) →
  (∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) → CoreArithmeticNs2110 h ∧ ∀ a, |h a + h (-a) - 2 * coeff_sum_mem_lem_80 h a| ≤ 4 * C
def ArtinGaloisRelNs : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ), IsMatrixLinearLePred34 q → (∀ (n : ℤ) a, q (n • a) = n ^ 2 * q a) ∧
  (∀ a b, IsOfFinAddOrder b → q (a + b) = q a) ∧ ∀ S n (t : ℝ), 0 ≤ t → (∀ a ∈ S, q a ≤ t) → ∀ a ∈ ArtinGaloisJoinNs S n, q a ≤ n ^ 2 * t
def FinrankSubmoduleStruct2 : Prop := ∀ (T : Type) [AddCommGroup T] (U : Submodule Q (T → Q)) (Z S : Set T) (n : ℕ), FiniteDimensional Q U →
  finrank Q U ≤ n → (∀ b, ∃ E ⊆ (U : Set (T → Q)), ∀ a, a + b ∈ Z ↔ ∀ f ∈ E, f a = 0) → ArtinGaloisJoinNs S n ⊆ Z →
    (AddSubgroup.closure S : Set T) ⊆ Z
def MatrixLinearStruct84 : Prop := ∀ (ι κ T : Type) [Fintype ι] [Fintype κ] [AddCommGroup T] (x : T → ι → Q) (y : T → κ → Q) L L' e e' p S,
  MatrixLinearStruct4 x L → MatrixLinearStruct4 y L' → (∀ a ∈ ArtinGaloisJoinNs S ((2 * e + 1) ^ card ι * (2 * e' + 1) ^ card κ), p ⬝ᵥ sum_iff_lem_44 (prod_eq_lem_2 e (x a)) (prod_eq_lem_2 e' (y a)) = 0) →
    ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ sum_iff_lem_44 (prod_eq_lem_2 e (x a)) (prod_eq_lem_2 e' (y a)) = 0
def IsAbsEventuallyPred4 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L, MatrixLinearStruct4 x L →
  (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = core_arithmetic_eq_lem_154 x Γ) ∧
    ∀ k, (∀ i, ArtinGaloisNs846 k (L i)) → ∀ a b, ArtinGaloisNs2824 k (x a) → ArtinGaloisNs2824 k (x b) → ArtinGaloisNs2824 k (x (a + b)) ∧ ArtinGaloisNs2824 k (x (a - b))
def IsPolyCoeffNatDegNeZeroPred8 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (v : MatrixLinearOneNs2) (n : ℕ) a b, MatrixLinearStruct4 x L →
  IsNonarchimedean v → CoreArithmeticNs3170 v x L → v n = 1 → n • (a - b) = 0 → TensorLiouvilleNs68 v (x a) (x b) → ConvexMeasureNs1122 (x (a - b)) (x 0)
def TensorLiouvilleNs22 : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B : ℕ), IsMatrixLinearLePred34 q → {a | B * q a ≤ 1}.encard ≤ B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B ^ 3 * q a) ∧ ∀ (r t : ℕ) (Γ : AddSubgroup T), Module.rank ℤ Γ ≤ r →
    {a ∈ Γ | q a ≤ t}.encard ≤ (B * ((4 * B ^ 3 * t).sqrt + 1) ^ r : ℕ)
def IsFinrankLePred76 : Prop := ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ), 0 < ε → M.IsSymm →
  (∀ n : Fin r → ℤ, n ≠ 0 → ε ≤ (fun i => (n i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n i : ℝ)) → ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧
    ∏ j, ((fun i => (n j i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n j i : ℝ)) ≤ r ^ r * M.det
def LinIndepAbsStruct : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B r : ℕ) (P : Fin r → T), IsMatrixLinearLePred34 q → 0 < B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B * q a) → LinearIndependent ℤ P → 1 ≤ (B * r) ^ r * matrixMatrixDef_4 q P ∧
    ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * matrixMatrixDef_4 q P ∧ ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t}
def ClosedSubmoduleStruct : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ S : AddSubgroup E),
  DiscreteTopology Λ → Submodule.span ℝ (Λ : Set E) = ⊤ → Λ ≤ S → IsClosed (S : Set E) → ∃ (U : Submodule ℝ E) (N : ℕ), N ≠ 0 ∧
    (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧ U = Submodule.span ℝ (U ∩ Λ : Set E) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U
def IsDiffContNormExistsPred : Prop := ∀ (g : ℕ) (p q b : (Fin g → ℂ) → ℂ), Differentiable ℂ p → Differentiable ℂ q → q ≠ 0 → Continuous b →
  (∀ z, ‖p z‖ ≤ ‖b z‖ * ‖q z‖) → ∃ r, Differentiable ℂ r ∧ p = r * q

def ArtinGaloisStruct8 : Prop := IsPolynomialRingsPropPred60 fun {ι _ _} _ _ _ k R β x ξ => ∃ (L : CoreArithmeticNs1810 ι) (G : Matrix (Fin β → ι) _ Q), ComplexAnalyticNs60 k x ξ L G ∧ ArtinGaloisNs2824 k (x 0) ∧
  ∀ H, ArtinGaloisNs2104 ξ H → ht (co L G) ≤ absDef_436 1 R * (H + 1)
def IsPolynomialRingsEqPred1054 (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], ArtinGaloisNs220 → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) →
    CoreArithmeticNs1810 ι → ℝ → Prop) : Prop := IsPolynomialRingsPropPred60 fun {ι _ _} _ _ _ k R β x ξ =>
  ∀ (L : CoreArithmeticNs1810 ι) (G : Matrix (Fin β → ι) _ Q), ComplexAnalyticNs60 k x ξ L G → P k R β x ξ L (ht (co L G))
def IsMatrixLinearLePred122 : Prop := IsPolynomialRingsEqPred1054 fun _ R _ x _ _ H => CoreArithmeticNs2110 (ht ∘ x) ∧ ∀ a, ht (x a) ≤ coeff_sum_mem_lem_80 (ht ∘ x) a + absDef_436 3 R * (H + 1)
def IsFinrankEqPred26 : Prop := IsPolynomialRingsEqPred1054 fun k R _ x _ L H => MatrixLinearNs2764 (finrank ℚ k * absDef_436 3 R * (H + 1)) fun v => CoreArithmeticNs3170 v x L
def Lw (R d B : ℕ) : Prop := ∀ M β r, 1 ≤ M → M + 4 + β ≤ R → ∀ (K : Type) [Field K] [NumberField K] (f : MatrixLinearNs2160.Y.TensorLiouvilleNs16 K M 4 β r),
  finrank ℚ K ≤ d → f.MatrixLinearNs2040 → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : MatrixLinearNs2160.Y.TensorLiouvilleNs16 K M 4 β r') (H : MvPolynomial (Fin (M + 1)) K),
    f.ArtinGaloisNs4 u g ∧ (∃ e ≤ B, H.IsHomogeneous e) ∧ ¬ f.PolynomialRingsNs2168 (H.map (algebraMap K _)) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.ArtinGaloisNs2186 x → H.eval x ≠ 0 → ∃ B' ≤ B, 1 + g.size ≤ B' * f.abelianHeightsDef_12 x
def IsMatrixLinearLePred112 : Prop := IsPolynomialRingsEqPred1054 fun {ι _ _} _ _ _ k R β x ξ _ _ => ∀ d B, finrank ℚ k ≤ d → Lw R d B → ∃ (H : ℝ) (e : ℕ) (p : ArtinGaloisNs1316 e ι),
  CoreArithmeticNs3204 β ξ H ∧ e ≤ B ∧ (∃ a, p ⬝ᵥ prod_eq_lem_2 e (x a) ≠ 0) ∧ ∀ a, ArtinGaloisNs2824 k (x a) → p ⬝ᵥ prod_eq_lem_2 e (x a) ≠ 0 → 1 + H ≤ d * B * coeff_sum_mem_lem_80 (ht ∘ x) a
def IsFinrankNcardAbsLePred4 : Prop := MatrixLinearNs2554.ConvexMeasurePermNs → IsPolynomialRingsPropPred60 fun k R _ x _ =>
  {a | ArtinGaloisNs2824 k (x a) ∧ (ack 8 (R + finrank ℚ k) : ℕ) * coeff_sum_mem_lem_80 (ht ∘ x) a ≤ 1}.encard ≤ (ack 8 (R + finrank ℚ k) : ℕ)
def IsConvexMeasureEventuallyPred8 : Prop := IsPolynomialRingsPropPred60 fun _ R β _ ξ => ∀ H, CoreArithmeticNs3204 β ξ H → 0 ≤ H ∧ ArtinGaloisNs2104 ξ (absDef_436 3 R * (H + 1))
def TensorLiouvilleNs96 : Prop := IsPolynomialRingsPropPred60 fun {_ T _} _ _ _ k R _ x ξ => (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = core_arithmetic_eq_lem_154 x Γ) ∧
  ∀ d B S (t : ℝ), finrank ℚ k ≤ d → Lw R d B → 0 ≤ t → (∀ a ∈ S, ArtinGaloisNs2824 k (x a) ∧ coeff_sum_mem_lem_80 (ht ∘ x) a ≤ t) →
    (∀ b, b ∈ core_arithmetic_eq_lem_154 x (AddSubgroup.closure S)) → 1 ≤ (B + 2 * d) ^ absDef_436 4 R * t ∧ ArtinGaloisNs2104 ξ ((B + 2 * d) ^ absDef_436 4 R * t)
def IsFinrankInjEqZeroPred : Prop := IsPolynomialRingsPropPred60 fun {ι T _} _ _ _ k R _ x ξ => ∀ (K : ArtinGaloisNs220) (G : Type) [AddCommGroup G] (ρ : (Q ≃ₐ[K] Q) → G ≃+ G) (ψ : G →+ T)
  (S : Set G) (t H : ℝ), Function.Injective ψ → 0 ≤ t → ArtinGaloisNs2104 ξ H → (∀ a ∈ S, (∀ s, ρ s a = a) ∧ ArtinGaloisNs2824 k (x (ψ a)) ∧ coeff_sum_mem_lem_80 (ht ∘ x) (ψ a) ≤ t) →
    MatrixLinearNs2764 (finrank ℚ k ^ 3 * absDef_436 5 R * (H + t + 1)) fun v => ∀ (s : Q ≃ₐ[K] Q) (n : ℕ) b, (∀ z, v z ≤ 1 → v (s z - z) < 1) → v n = 1 → n • b = 0 →
      b ∈ core_arithmetic_eq_lem_154 (fun a => sum_iff_lem_44 (x (ψ (ρ s a))) (s ∘ x (ψ a))) (AddSubgroup.closure S) → ρ s b = b
theorem matrix_linear_eq_lem_1788 (h : PolynomialRingsNs1198.IsMvpolyPolyFinrankExistsPred102) (R d : ℕ) : Lw R d (ack 7 (R + d)) := fun M β r m l K _ _ f k p =>
  have n := ack_mono_right 7 (Nat.add_le_add l k)
  let ⟨r', u, g, H, a, ⟨e, b, b'⟩, c, c'⟩ := h M 4 β r m (by norm_num) K f p
  ⟨r', u, g, H, a, ⟨e, b.trans n, b'⟩, c, fun x x0 x1 core_arithmetic_le_lem_5742 => ⟨_, n, c' x x0 x1 core_arithmetic_le_lem_5742⟩⟩

end CanonicalHeights
