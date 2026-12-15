import Proofs.ArtinGalois.PolynomialRingsNs1172FinrankExistsPred26
import Proofs.PolynomialRings.CPolynomialRingsNs1004
import Proofs.CoreArithmetic.PolynomialRingsNs1370CoreArithmeticEqPart2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.C
open MvPolynomial Module Matrix ArtinGaloisNs2890.PolynomialRingsNs1370
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs3042 (affineHeight)
noncomputable section

abbrev CoreArithmeticNs2062 (N : ℕ) : Type := PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N
abbrev CombinatoricsGraphNs8 (N : ℕ) : Type := MatrixLinearNs2040 ArtinGaloisStruct462 N
abbrev MatrixLinearStruct196 (N : ℕ) : Type := Fin (N + 1) → ArtinGaloisStruct462
def CoreArithmeticNs228 (f : CoreArithmeticNs2062 2) (y : MatrixLinearStruct196 2) : Prop := ∃ (m n : ℕ) (c : ArtinGaloisStruct462), m < n ∧ f.matrix_linear_exists_lem_20^[n] y = c • f.matrix_linear_exists_lem_20^[m] y
def CoreArithmeticNs2402 (f : CoreArithmeticNs2062 2) (g : GL (Fin 3) ArtinGaloisStruct462) (U : ℝ) : Prop := ∀ y, CoreArithmeticNs228 f y → affineHeight (g.1 *ᵥ y) ≤ U
def IsPolyCoeffNatDegNeZeroPred (A : CombinatoricsGraphNs8 2) : ℝ := affineHeight fun α : A.support => A.coeff α
def CoreArithmeticNs3798 (f : CoreArithmeticNs2062 2) (H : ℝ) : Prop := 2 ≤ f.d ∧ 1 ≤ H ∧ CoreArithmeticNs2402 f 1 H ∧ ∀ i α, affineHeight ![1, (f.F i).coeff α] ≤ H
def ArtinGaloisNs220 (k : ℕ) (A : CombinatoricsGraphNs8 2) : Prop := PolynomialRingsNs232 A ∧ A.totalDegree ≤ k
def MatrixLinearNs2814 (e : ℕ) (A : Fin 2 → CombinatoricsGraphNs8 2) : Prop := ∀ i, (A i).IsHomogeneous e
def MatrixLinearNs1132 (f : CoreArithmeticNs2062 2) (e : ℕ) (A : Fin 2 → CombinatoricsGraphNs8 2) (ψ : CoreArithmeticNs2062 1) : Prop := MatrixLinearNs2814 e A ∧ ψ.d = f.d ∧ ∀ i, f.pull (A i) = bind₁ A (ψ.F i)
def CoreArithmeticNs818 {κ : Type} [Field κ] (A B : Fin 2 → MatrixLinearNs2040 κ 2) : Prop := ¬ AlgebraicIndependent κ ![matrix_linear_exists_lem (A 0) (A 1), matrix_linear_exists_lem (B 0) (B 1)]
def PolynomialRingsNs64 (k : ℕ) (ι : Fin 3 → CombinatoricsGraphNs8 1) (A : Fin 2 → CombinatoricsGraphNs8 2) : Prop := ∃ (k' : ℕ) (a : Fin 2 → CombinatoricsGraphNs8 1), k' ≤ k ∧ a ≠ 0 ∧
  (∀ i, (a i).IsHomogeneous k') ∧ ∑ i, a i * bind₁ ι (A i) = 0
def PolynomialRingsNs988 (ι : Fin 3 → CombinatoricsGraphNs8 1) (A : CombinatoricsGraphNs8 2) : Set PolynomialRingsNs244 := {a | eval (IsConvexMeasureExistsPred2 ι a.rep) A = 0}
def MatrixLinearNs1498 (ι : Fin 3 → CombinatoricsGraphNs8 1) (t : MatrixLinearStruct196 1) : Prop := ¬ LinearIndependent ArtinGaloisStruct462 fun (s : Fin 2) (i : Fin 3) => eval t (pderiv s (ι i))
def PolynomialRingsNs1778 (f : CoreArithmeticNs2062 2) (E : CombinatoricsGraphNs8 2) (L : ℕ) : Prop := Prime E ∧ PolynomialRingsNs232 E ∧
  ∀ s t, s < t → t ≤ L → ∀ V, Prime V → E ∣ (f.pow s).pull V → ¬ E ∣ (f.pow t).pull V
def WittSubspaceNs66 (β : ℕ) (E : Fin 4 → CombinatoricsGraphNs8 2) : Prop := (∀ i, Prime (E i) ∧ ArtinGaloisNs220 β (E i)) ∧ ∀ i j, E i ∣ E j → i = j
def PolynomialRingsNs1532 (f : CoreArithmeticNs2062 2) (J β : ℕ) (H : ℝ) : Prop := ∃ E V : Fin 4 → CombinatoricsGraphNs8 2, WittSubspaceNs66 β E ∧
  ∀ i, ArtinGaloisNs220 β (V i) ∧ IsPolyCoeffNatDegNeZeroPred (V i) ≤ H ∧ E i ∣ (f.pow J).pull (V i)
def ArtinGaloisNs2372 {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (f : PolynomialRingsNs.ArtinGaloisNs82 κ 2) (b n : ℕ) (q : MatrixLinearNs2040 Ω 2) : Prop :=
  PolynomialRingsNs232 q ∧ ∀ i ≤ n, ∃ r, PolynomialRingsNs232 r ∧ r.totalDegree ≤ b ∧ q ∣ ArtinGaloisNs2890.PolynomialRingsNs1370.up Ω (f.pow i) r
structure PolynomialRingsNs1658 (E : Fin 4 → CombinatoricsGraphNs8 2) (e r : ℕ) (M : Fin (r + 3) → CombinatoricsGraphNs8 2) : Prop where
  mon : ∀ k, ∃ (c : ArtinGaloisStruct462) (a : Fin 4 → ℕ), c ≠ 0 ∧ M k = C c * ∏ i, E i ^ a i
  hom : ∀ k, (M k).IsHomogeneous e
  sum : ∑ k, M k = 0
  ind : LinearIndependent ArtinGaloisStruct462 fun k : Fin (r + 2) => M k.succ
def IsCoreArithmeticEqPred2 {r : ℕ} (M : Fin (r + 3) → CombinatoricsGraphNs8 2) : Fin 2 → CombinatoricsGraphNs8 2 := ![M 1, M 2]
def IsMvpolyPolyMvpolyLePred2 (A : Fin 2 → CombinatoricsGraphNs8 2) (G : CombinatoricsGraphNs8 2) : CombinatoricsGraphNs8 2 := (of fun i j : Fin 3 => pderiv j (![A 0, A 1, G] i)).det
def matrixLinearDef_580 (A H : Fin 2 → CombinatoricsGraphNs8 2) : Fin 2 → CombinatoricsGraphNs8 2 := ![IsMvpolyPolyMvpolyLePred2 A (H 0) * H 1, IsMvpolyPolyMvpolyLePred2 A (H 1) * H 0]
def IsSumExistsPred80 (A : Fin 2 → CombinatoricsGraphNs8 2) (E : CombinatoricsGraphNs8 2) : Prop := ∃ c : Fin 2 → ArtinGaloisStruct462, c ≠ 0 ∧ E ∣ ∑ i, c i • A i
def MatrixLinearNs666 (A H : Fin 2 → CombinatoricsGraphNs8 2) : Prop := (∀ i, Prime (H i) ∧ PolynomialRingsNs232 (H i) ∧ ¬ H i ∣ IsMvpolyPolyMvpolyLePred2 A (H i)) ∧ ¬ H 0 ∣ H 1

def ex (δ : ℕ) : ℕ := T (220 * δ) δ
structure PolynomialRingsNs280 (δ n : ℕ) : Type 1 where
  K : Type
  [polynomialRingsDef_528 : Field K]
  [sum_exists_of_lin_indep_lem : NumberField K]
  f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ
  σ : K →+* ArtinGaloisStruct462
  (D J : ℕ)
  C : ArtinGaloisNs2890.MvpolyPolyStruct234 f σ n D (n * (finrank ℚ K * D) ^ ex δ) (3 * J)
  g : GL (Fin 3) ArtinGaloisStruct462
  (U τ : ℝ)
  matrix_linear_mem_of_mvpoly_poly_lem_134 : n * D ^ ex δ ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : ArtinGaloisNs2890.Flat f σ g U
  low : ∀ j ≤ 3 * J, ArtinGaloisNs2890.AbelianHeightsNs112 τ (C.X j)
  schemes_curves_prop_lem_1272 : ¬ ∃ g', ArtinGaloisNs2890.Flat f σ g' (n * (D : ℝ) ^ ex δ * (τ + U / (δ : ℝ) ^ J))
attribute [instance] PolynomialRingsNs280.polynomialRingsDef_528 PolynomialRingsNs280.sum_exists_of_lin_indep_lem
structure CoreArithmeticNs812 (f : CoreArithmeticNs2062 2) (R : ℕ) where
  m : ℕ → ℕ
  ι : ℕ → Fin 3 → CombinatoricsGraphNs8 1
  q : ℕ → CombinatoricsGraphNs8 2
  φ : ℕ → CoreArithmeticNs2062 1
  pr : ∀ j, CoreArithmeticInjNs2 (m j) (ι j) (q j)
  step : ∀ j < R, (φ j).d * m (j + 1) = f.d * m j ∧ (φ j).d ≤ f.d ^ 2 ∧
    ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (f.F i)
  ne : ∀ i ≤ R, ∀ j ≤ R, q i ∣ q j → i = j
structure MatrixLinearNs730 (f : CoreArithmeticNs2062 2) (n J : ℕ) extends CoreArithmeticNs812 f (3 * J) where
  D : ℕ
  (U θ : ℝ)
  X : ℕ → Set (MatrixLinearStruct196 1)
  matrix_linear_le_lem_2338 : CoreArithmeticNs3798 f U
  le : ∀ j ≤ 3 * J, m j ≤ D
  matrix_linear_mem_of_mvpoly_poly_lem_134 : n * D ^ ex f.d ≤ f.d ^ J
  pos : 1 ≤ θ
  gen : ∀ j ≤ 3 * J, ArtinGaloisNs2890.GeneralPosition (n * D) (X j)
  maps : ∀ j < 3 * J, ∀ t ∈ X j, ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ c • (φ j).matrix_linear_exists_lem_20 t ∈ X (j + 1)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, affineHeight t ≤ θ
  t1 : ∀ j ≤ 2 * J, ∀ (k : ℕ) V, ArtinGaloisNs220 k V → IsPolyCoeffNatDegNeZeroPred V ≤ k * U → ¬ q (j + J) ∣ V → ∀ t,
    eval (IsConvexMeasureExistsPred2 (ι j) t) ((f.pow J).pull V) = 0 → affineHeight t ≤ (k + 2) ^ 3 * θ
  t2 : ∀ i ≤ 2 * J, ∀ j ≤ 2 * J, i ≠ j → ∀ t, eval (IsConvexMeasureExistsPred2 (ι j) t) (q i) = 0 → affineHeight t ≤ θ
  matrix_linear_le_lem_2088 : ∀ j ≤ 2 * J, ∀ k ≤ J, ∀ t, MatrixLinearNs1498 (fun i => bind₁ (ι j) ((f.pow k).F i)) t → affineHeight t ≤ θ
  one : ∀ j ≤ 3 * J, ∀ (l k : ℕ) (G : CombinatoricsGraphNs8 2) (Z : Set (MatrixLinearStruct196 2)), 0 < l → ArtinGaloisNs220 k G → k * f.d ^ l ≤ n → (∀ y ∈ Z, eval y G = 0) →
    (∀ y ∈ Z, ∀ c : ArtinGaloisStruct462, c • y ∈ Z) → (∀ y, y ∈ Z ↔ (f.pow l).matrix_linear_exists_lem_20 y ∈ Z) → {a : PolynomialRingsNs244 | IsConvexMeasureExistsPred2 (ι j) a.rep ∈ Z}.Subsingleton
  fx : ∀ l e A ψ, 0 < l → T 40 (f.d + l + e) ≤ n → MatrixLinearNs1132 (f.pow l) e A ψ → ∀ j ≤ 3 * J, PolynomialRingsNs64 0 (ι j) A
  schemes_curves_prop_lem_1272 : ∀ g, ¬ CoreArithmeticNs2402 f g (n * D * θ)
def MatrixLinearNs730.SchemesCurvesNs588 {f n J} (c : MatrixLinearNs730 f n J) (k : ℕ) (A : Fin 2 → CombinatoricsGraphNs8 2) (j : ℕ) : Prop :=
  ArtinGaloisNs2890.MatrixLinearNs2764 k (c.X j) fun t => affineHeight (fun i => eval (IsConvexMeasureExistsPred2 (c.ι j) t) (A i)) ≤ k * c.D * c.θ

def FinrankStruct108 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ n D m l e : ℕ) (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (σ : K →+* ArtinGaloisStruct462) (C : ArtinGaloisNs2890.ConvexMeasureNs1122 σ m)
  (X : Set (ArtinGaloisNs2890.ArtinGaloisStruct14 K 1)) (F : CoreArithmeticNs2062 2) A ψ, 2 ≤ δ → F.d = δ → (∀ i, F.F i = map σ (f.F i)) → m ≤ D →
  ArtinGaloisNs2890.GeneralPosition (n * (finrank ℚ K * D) ^ 1100) X → (∀ t ∈ X, f.CoreArithmeticNs228 fun i => eval t (C.ι i)) → 0 < l → T 40 (δ + l + e) ≤ n →
  MatrixLinearNs1132 (F.pow l) e A ψ → PolynomialRingsNs64 0 (fun i => map σ (C.ι i)) A
def IsMvpolyPolyExistsPred142 : Prop := ∀ δ n, 2 ≤ δ → T 30 δ ≤ n → ∀ d : PolynomialRingsNs280 δ (n * n), ∃ f : CoreArithmeticNs2062 2, f.d = δ ∧ Nonempty (MatrixLinearNs730 f n d.J)
def IsMatrixLinearEqPred1446 : Prop := ∀ f R (c : CoreArithmeticNs812 f R) j k, j + k ≤ R → (comp (fun i => c.φ (j + i)) k).d * c.m (j + k) = f.d ^ k * c.m j ∧
  ∃ a : ArtinGaloisStruct462, a ≠ 0 ∧ ∀ i, (comp (fun i => c.φ (j + i)) k).pull (c.ι (j + k) i) = C a * bind₁ (c.ι j) ((f.pow k).F i)
def IsMatrixLinearNeZeroPred4 : Prop := ∀ (F : CoreArithmeticNs2062 2) (Φ : CoreArithmeticNs2062 1) m ι q (ι' : Fin 3 → CombinatoricsGraphNs8 1) (a : ArtinGaloisStruct462), CoreArithmeticInjNs2 m ι q → a ≠ 0 →
  (∀ i, Φ.pull (ι' i) = C a * bind₁ ι (F.F i)) → (PolynomialRingsNs988 ι F.matrix_linear_eq_lem_128).Subsingleton → Φ.d < 2 * m
def ArtinGaloisNs1226 : Prop := ∀ (κ : Type) [Field κ] (e : ℕ) (A B : Fin 3 → MatrixLinearNs2040 κ 2) (d : Fin 3 → ℕ), (∀ i, d i ≤ e ∧ B i ≠ 0 ∧
  (A i).IsHomogeneous (d i) ∧ (B i).IsHomogeneous (d i)) → ∃ R : MvPolynomial (Fin 3) κ, R ≠ 0 ∧ R.totalDegree ≤ T 2 e ∧
    aeval (fun i => matrix_linear_exists_lem (A i) (B i)) R = 0
def ComplexAnalyticStruct : Prop := ∀ e d d' A B, d ≤ e → d' ≤ e → MatrixLinearNs2814 d A → MatrixLinearNs2814 d' B → ¬ CoreArithmeticNs818 A B → ∃ G, ArtinGaloisNs220 (T 4 e) G ∧
  ∀ m ι q k, CoreArithmeticInjNs2 m ι q → ¬ q ∣ G → PolynomialRingsNs64 k ι A → PolynomialRingsNs64 k ι B → m ≤ T 4 e * k
def IsLinIndepPrimeExistsPred : Prop := ∀ (f : CoreArithmeticNs2062 2) e P, 2 ≤ f.d → MatrixLinearNs2814 e P → LinearIndependent ArtinGaloisStruct462 P → CoreArithmeticNs818 P (fun i => f.pull (P i)) →
  (∃ e' ≤ e, ∃ A ψ, MatrixLinearNs1132 f e' A ψ ∧ ∃ (ρ : CoreArithmeticNs2062 1) (h : CombinatoricsGraphNs8 2), ∀ i, P i = h * bind₁ A (ρ.F i)) ∧
    (Prime (P 0) → ∃ ψ, MatrixLinearNs1132 f e P ψ)
def IsPolynomialRingsExistsPred100 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (k₀ : Subfield k) (f : PolynomialRingsNs.ArtinGaloisNs82 k 2) (e : ℕ)
  (P : Fin 2 → MatrixLinearNs2040 k 2) (Y : Set (Fin 3 → k)), ArtinGaloisNs2890.ArtinGaloisNs2840.ArtinGaloisNs1262 k₀ → 2 ≤ f.d → (∀ i, (P i).IsHomogeneous e) →
  ¬ CoreArithmeticNs818 P (fun i => f.pull (P i)) → ArtinGaloisNs2890.GeneralPosition (T 4 (e + f.d)) Y →
  (∀ y ∈ Y, ∀ i ≤ 2, ∃ a ∈ k₀, eval (f.matrix_linear_exists_lem_20^[i] y) (P 0) = a * eval (f.matrix_linear_exists_lem_20^[i] y) (P 1)) → ArtinGaloisNs2890.ArtinGaloisNs2840.IsPolynomialRingsExistsPred112 k₀ f.d f.F
def IsCoeffLePred14 : Prop := ∀ (f : CoreArithmeticNs2062 2) (H : ℝ), 2 ≤ f.d → 1 ≤ H → (∀ i α, affineHeight ![1, (f.F i).coeff α] ≤ H) → CoreArithmeticNs2402 f 1 ((T 10 f.d : ℕ) * H)
def IsMatrixLinearExistsPred614 : Prop := ∀ (f : CoreArithmeticNs2062 2) e P (Y : Set (MatrixLinearStruct196 2)) (H : ℝ), 2 ≤ f.d → 1 ≤ H → MatrixLinearNs2814 e P → ¬ CoreArithmeticNs818 P (fun i => f.pull (P i)) →
  ArtinGaloisNs2890.GeneralPosition (T 6 (e + f.d)) Y → (∀ y ∈ Y, ∀ i ≤ 2, affineHeight (fun s => eval (f.matrix_linear_exists_lem_20^[i] y) (P s)) ≤ H) →
    ∃ g, CoreArithmeticNs2402 f g ((T 50 (e + f.d) : ℕ) * H)
def IsLinIndepLePred2 : Prop := ∀ f n J (c : MatrixLinearNs730 f n J) l e P, 0 < l → T 40 (f.d + l + e) ≤ n → MatrixLinearNs2814 e P → LinearIndependent ArtinGaloisStruct462 P →
  CoreArithmeticNs818 P (fun i => (f.pow l).pull (P i)) → ∀ j ≤ 3 * J, PolynomialRingsNs64 0 (c.ι j) P
def IsLinIndepSumLePred : Prop := ∀ f n J (c : MatrixLinearNs730 f n J) l e k P (S : Finset ℕ), 0 < l → T 60 (f.d + l + e + k) ≤ n → MatrixLinearNs2814 e P →
  LinearIndependent ArtinGaloisStruct462 P → T 10 (f.d + l + e) < ∑ j ∈ S, c.m j → (∀ j ∈ S, j + 2 * l ≤ 3 * J ∧ ∀ i ≤ 2, c.SchemesCurvesNs588 k P (j + i * l)) →
    ∀ j ≤ 3 * J, PolynomialRingsNs64 0 (c.ι j) P
def IsMatrixLinearExistsPred46 : Prop := ∀ β E, WittSubspaceNs66 β E → ∃ e r M, e + r ≤ T 4 β ∧ PolynomialRingsNs1658 E e r M
def CardCoeffStruct2 : Prop := ∀ (τ : Type) [Fintype τ] (N : ℕ) (G : τ → CombinatoricsGraphNs8 1) (H : ℝ), 0 ≤ H → (∀ k, G k ≠ 0 ∧ (G k).IsHomogeneous N ∧
  ∀ t, eval t (G k) = 0 → affineHeight t ≤ H) → ∃ a : τ → ArtinGaloisStruct462, (∀ k, a k ≠ 0 ∧ ∀ α, affineHeight ![1, a k * (G k).coeff α] ≤ N * (H + 1)) ∧
    ∀ t, affineHeight (fun k => a k * eval t (G k)) ≤ Fintype.card τ * N * (H + affineHeight t + 1)
def IsMatrixLinearNeZeroPred54 : Prop := ∀ E e r M (Y : Set (MatrixLinearStruct196 2)) (a : Fin (r + 3) → ArtinGaloisStruct462) (H : ℝ), PolynomialRingsNs1658 E e r M → ArtinGaloisNs2890.GeneralPosition e Y → 1 ≤ H → (∀ k, a k ≠ 0) →
  (∀ y ∈ Y, affineHeight (fun k => a k * eval y (M k)) ≤ H) → ∀ y ∈ Y, affineHeight (fun s => eval y (IsCoreArithmeticEqPred2 M s)) ≤ (r + 5) ^ 3 * H
def PolynomialRingsNs348 : Prop := ∀ b m ι q, CoreArithmeticInjNs2 m ι q → absDef_436 (T 20 b) 1 ≤ m → ∀ A, ArtinGaloisNs220 b A →
  (∀ B, ArtinGaloisNs220 b B → IsRelPrime A B → (PolynomialRingsNs988 ι A ∩ PolynomialRingsNs988 ι B).encard ≤ (8 * m : ℕ)) ∧
    (Squarefree A → {a : PolynomialRingsNs244 | IsDerivEqZeroPred10 (bind₁ ι A) a.rep}.encard ≤ (8 * m : ℕ))
def CoreArithmeticNs812.coreArithmeticDef_382 {f R} (c : CoreArithmeticNs812 f R) (L j₀ : ℕ) : Prop :=
  L ≤ j₀ ∧ j₀ + L ≤ R ∧ absDef_436 (T 25 L) 1 ≤ c.m j₀ ∧ ∀ i ≤ L, c.m (j₀ + i) ≤ f.d * c.m j₀
structure CoreArithmeticNs3984 {f R} (c : CoreArithmeticNs812 f R) (j₀ w b u : ℕ) (N : ℕ → ℕ → Set PolynomialRingsNs244 → Prop) (φ : ℕ → PolynomialRingsNs244 → PolynomialRingsNs244) : Prop where
  app : ∀ j < j₀ + w, ∀ a, ∃ x : ArtinGaloisStruct462, IsConvexMeasureExistsPred2 (c.ι (j + 1)) (φ j a).rep = x • f.matrix_linear_exists_lem_20 (IsConvexMeasureExistsPred2 (c.ι j) a.rep)
  mono : ∀ k k' j s s', k ≤ k' → s ⊆ s' → N k j s' → N k' j s
  union : ∀ k k' j s s', N k j s → N k' j s' → N (k + k') j (s ∪ s')
  pre : ∀ k, ∀ j < j₀ + w, ∀ s, N k (j + 1) s → N (f.d * k) j (φ j ⁻¹' s)
  IsAbsExistsPred156 : ∀ k, ∀ j < j₀ + w, ∀ s, N k j s → N (f.d * k) (j + 1) (φ j '' s)
  card : ∀ j < j₀ + w, j₀ ≤ j → N 1 (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ (c.φ j).d}
  inj : ∀ j < j₀ + w, ∀ a a', φ j a = φ j a' → (∃ x : ArtinGaloisStruct462, IsConvexMeasureExistsPred2 (c.ι j) a'.rep = x • IsConvexMeasureExistsPred2 (c.ι j) a.rep) → a ∉ PolynomialRingsNs988 (c.ι j) f.matrix_linear_eq_lem_128 → a = a'
  pull : ∀ j < j₀ + w, j₀ ≤ j → ∃ s, N 1 j s ∧ ∀ A, PolynomialRingsNs232 A → ∀ a ∉ s,
    (IsDerivEqZeroPred10 (bind₁ (c.ι j) (f.pull A)) a.rep ↔ IsDerivEqZeroPred10 (bind₁ (c.ι (j + 1)) A) (φ j a).rep)
  core_arithmetic_eq_of_prime_lem_4 : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A B, ArtinGaloisNs220 b A → ArtinGaloisNs220 b B → IsRelPrime A B → N 1 j (PolynomialRingsNs988 (c.ι j) A ∩ PolynomialRingsNs988 (c.ι j) B)
  sq : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A, ArtinGaloisNs220 b A → Squarefree ((f.pow u).pull A) → N 1 j {a | IsDerivEqZeroPred10 (bind₁ (c.ι j) A) a.rep}
def IsAbsNeZeroPred40 : Prop := ∀ f R (c : CoreArithmeticNs812 f R) L j₀ w b ω, 2 ≤ f.d → c.coreArithmeticDef_382 L j₀ → f.d + w + b + ω + 5 ≤ L →
  ∃ φ, CoreArithmeticNs3984 c j₀ w b (ω + 5) (fun k j s => ω * s.encard ≤ (k * c.m j : ℕ)) φ
def MatrixLinearNs1352 : Prop := ∀ f R (c : CoreArithmeticNs812 f R) ω L j₀ j E, 2 ≤ f.d → T (200 * f.d) (f.d + ω) ≤ L → c.coreArithmeticDef_382 L j₀ → j₀ ≤ j → j ≤ j₀ + 4 →
  PolynomialRingsNs1778 f E L → E ∣ f.matrix_linear_eq_lem_128 → (c.m j : ℕ∞) < ω * (PolynomialRingsNs988 (c.ι j) E).encard → ∃ B, T 40 (B + f.d) ≤ L ∧ ArtinGaloisNs2372 f B (T 40 (B + f.d)) E
def PolynomialRingsNs2220 : Prop := ∀ f R (c : CoreArithmeticNs812 f R) j E, 2 ≤ f.d → j + 4 ≤ R → PolynomialRingsNs1778 f E 4 → E ∣ f.matrix_linear_eq_lem_128 → T 30 f.d ≤ c.m j →
  (∀ i ≤ 4, (T 20 f.d : ℕ) * (PolynomialRingsNs988 (c.ι (j + i)) E).encard ≤ c.m (j + i)) →
    ∃ e ≤ T 10 f.d, ∃ P, MatrixLinearNs2814 e P ∧ LinearIndependent ArtinGaloisStruct462 P ∧ CoreArithmeticNs818 P fun i => f.pull (P i)
def MatrixLinearStruct122 : Prop := MatrixLinearNs2 fun κ Ω _ _ _ f => ∀ b (q : MatrixLinearNs2040 Ω 2), Prime q → ArtinGaloisNs2372 f b (T 10 (b + f.d)) q →
  (∃ a ∈ coeff_eq_lem_6 q, Transcendental κ a) → IsSumExistsPred2 f b q
def IsMatrixLinearEqPred612 : Prop := ∀ f (H : ℝ) B E J, CoreArithmeticNs3798 f H → PolynomialRingsNs1778 f E (T 40 (B + f.d)) → ArtinGaloisNs2372 f B (T 40 (B + f.d)) E →
  PolynomialRingsNs1532 f J B ((T 50 (B + f.d) : ℕ) * H)
def IsMatrixLinearIffPred96 : Prop := ∀ f (H : ℝ) L J, CoreArithmeticNs3798 f H → 4 ≤ J → (∀ E, E ∣ f.matrix_linear_eq_lem_128 → ¬ PolynomialRingsNs1778 f E L) →
  PolynomialRingsNs1532 f J (T 5 (L + f.d)) ((T 32 (L + f.d) : ℕ) * H) ∨ ∃ G, ArtinGaloisNs220 (T 3 f.d) G ∧ f.matrix_linear_eq_lem_128 ∣ G ∧ ∀ y, eval y G = 0 ↔ eval (f.matrix_linear_exists_lem_20 y) G = 0
def PolynomialRingsNs1328 : Prop := ∀ f n J (c : MatrixLinearNs730 f n J) β j, f.d ≤ β → T 80 β ≤ n → j + 15 * β ≤ 2 * J → PolynomialRingsNs1532 f J β (β * c.U) →
  T 20 β ≤ c.m j → False
def IsMatrixLinearLePred110 : Prop := ∀ f n J (c : MatrixLinearNs730 f n J) j₀, T (300 * f.d) f.d ≤ n → j₀ ≤ J → ¬ c.coreArithmeticDef_382 (T (220 * f.d) f.d) j₀
def CoreArithmeticNs812.MatrixLinearNs42 {f R} (c : CoreArithmeticNs812 f R) (G : CombinatoricsGraphNs8 2) (i j : ℕ) : Prop := i ≠ j ∧ ∃ y, eval y (c.q i) = 0 ∧ eval y (c.q j) = 0 ∧ eval y G ≠ 0
def IsMatrixLinearExistsPred352 : Prop := ∀ m (ι : Fin 3 → CombinatoricsGraphNs8 1) q (y : MatrixLinearStruct196 2), CoreArithmeticInjNs2 m ι q → eval y q = 0 → ∃ t, IsConvexMeasureExistsPred2 ι t = y
def ClosedSubmoduleStruct : Prop := ∀ f n J (c : MatrixLinearNs730 f n J) (a : Fin 4 → ℕ) e r M j (S : Finset ℕ), PolynomialRingsNs1658 (c.q ∘ a) e r M → e ≤ n → (∀ i, a i ≤ 2 * J) →
  j ≤ 2 * J → e < S.card → (∀ i ∈ S, i ≤ 2 * J ∧ c.MatrixLinearNs42 (∏ k, c.q (a k)) i j) →
    c.SchemesCurvesNs588 (T 5 (e + r)) (IsCoreArithmeticEqPred2 M) j ∧ ¬ ∀ i ≤ 3 * J, PolynomialRingsNs64 0 (c.ι i) (IsCoreArithmeticEqPred2 M)
def IsCardNcardAbsExistsPred : Prop := ∀ f R (c : CoreArithmeticNs812 f R) Q j₀ w G (S : Finset ℕ), f.d ≤ Q → T 40 Q ≤ w → j₀ + w ≤ R → ArtinGaloisNs220 Q G → w ≤ Q * S.card →
  (∀ j ∈ S, j₀ ≤ j ∧ j < j₀ + w ∧ c.m j ≤ Q ∧ ¬ c.q j ∣ G ∧ {i | i ∈ S ∧ c.MatrixLinearNs42 G i j}.ncard ≤ Q) →
  ∃ a ∈ S, ∃ a' ∈ S, ∃ l ≤ T 10 Q, 0 < l ∧ a ≠ a' ∧ c.m a = c.m a' ∧
    CoreArithmeticNs818 ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def IsPrimeIffPred2 : Prop := ∀ (f : CoreArithmeticNs2062 2) e A ψ, MatrixLinearNs1132 f e A ψ → IsRelPrime (A 0) (A 1) → 0 < e → (∃ H, MatrixLinearNs666 A H ∧ ∀ i, H i ∣ (f.pow 2).matrix_linear_eq_lem_128) ∨
  ∃ H, ArtinGaloisNs220 (3 * f.d) H ∧ (∀ y, eval y H = 0 ↔ eval (f.matrix_linear_exists_lem_20 y) H = 0) ∧ ∀ k E, Prime E → E ∣ (f.pow k).matrix_linear_eq_lem_128 → E ∣ H ∨ IsSumExistsPred80 A E
def coreArithmeticDef_1572 : Prop := ∀ e A H, MatrixLinearNs2814 e A → MatrixLinearNs666 A H → LinearIndependent ArtinGaloisStruct462 (matrixLinearDef_580 A H) ∧ ¬ CoreArithmeticNs818 A (matrixLinearDef_580 A H) ∧
  MatrixLinearNs2814 (2 * e + (H 0).totalDegree + (H 1).totalDegree - 3) (matrixLinearDef_580 A H)
def IsMatrixLinearExistsPred90 : Prop := ∀ f n J (c : MatrixLinearNs730 f n J) l a a' ψ H β, l ≤ J → a' ≤ 2 * J → a ≤ 2 * J → a ≠ a' → f.d ^ l + c.m a ≤ β →
  MatrixLinearNs1132 (f.pow l) (c.m a) ![c.q a, c.q a'] ψ → MatrixLinearNs666 ![c.q a, c.q a'] H → (∀ i, H i ∣ (f.pow l).matrix_linear_eq_lem_128) → ∃ G, ArtinGaloisNs220 (T 4 β) G ∧
    ∀ j ≤ 2 * J, PolynomialRingsNs64 0 (c.ι j) ![c.q a, c.q a'] → ¬ c.q j ∣ G → c.SchemesCurvesNs588 (T 8 β) (matrixLinearDef_580 ![c.q a, c.q a'] H) j
def MvpolyPolyIdealStruct148 : Prop := ∀ f n J (c : MatrixLinearNs730 f n J) l a a' β, 0 < l → a ≤ 2 * J → a' ≤ 2 * J → a ≠ a' → c.m a = c.m a' →
  f.d + l + c.m a ≤ β → T 90 β ≤ n → ¬ CoreArithmeticNs818 ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def MvpolyPolyTotDegStruct32 : Prop := ∀ f n J (c : MatrixLinearNs730 f n J) b j₀, f.d ≤ b → T 120 b ≤ n → j₀ + T 60 b ≤ 2 * J → ∃ i ≤ T 60 b, b < c.m (j₀ + i)
def IsMatrixLinearExistsPred518 : Prop := ∀ δ, 2 ≤ δ → ∃ n ≤ absDef_436 (T (220 * δ + 27) δ) 1, IsEmpty (PolynomialRingsNs280 δ n)
def IsMatrixLinearEqPred214 : Prop := IsMvpolyPolyExistsPred142 → IsMatrixLinearLePred110 → MvpolyPolyTotDegStruct32 → IsMatrixLinearExistsPred518

end
end PolynomialRingsNs1172.C
