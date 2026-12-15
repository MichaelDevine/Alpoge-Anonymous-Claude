import Proofs.CoreArithmetic.MatrixLinearNs2554Uniform2
import Proofs.CoreArithmetic.MatrixLinearNs2160CoreArithmeticEq
import Proofs.AbelianHeights.PolynomialRingsNs6MatrixLinearEq
import Proofs.ArtinGalois.BMvpolyPolyStruct108
import Proofs.PolynomialRings.CPolynomialRingsNs1004
set_option autoImplicit false

namespace MatrixLinearNs2554
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs Matrix MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm NumberField
open Fintype (card)
open Module (finrank)
noncomputable section
def W (g : ℕ) : ℕ := absDef_436 (T 9 g) 1

section
variable (k : Type) {L τ κ : Type} [Field k] [Field L] [Algebra k L] (g : ℕ)
def ComplexAnalyticNs58 (y : τ → L) (a : L) : Prop := ∃ P : MvPolynomial (Option τ) k, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
def AbsStruct78 (w : κ → L) (a : L) : Prop := ∃ p q : MvPolynomial κ k, p.totalDegree ≤ g ∧ q.totalDegree ≤ g ∧ aeval w q ≠ 0 ∧
  aeval w q * a = aeval w p
def MatrixLinearNs2412 [Fintype τ] [Fintype κ] (y : τ → L) (w : κ → L) : Prop := AlgebraicIndependent k y ∧ card τ + card κ ≤ g ∧ ∀ l, ComplexAnalyticNs58 k g y (w l)
end
def IsMatrixLinearEqPred1128 (P : ∀ (k L τ κ : Type) [Field k] [Field L] [Algebra k L] [Fintype κ], ℕ → (τ → L) → (κ → L) → Prop) : Prop :=
  ∀ (k L τ κ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype τ] [Fintype κ] g y w, MatrixLinearNs2412 k g y w → P k L τ κ g y w
def ArtinGaloisStruct436 : Prop := IsMatrixLinearEqPred1128 fun k L _ κ _ _ _ _ g y w => (∀ (P : Polynomial (MvPolynomial κ k)) (a : L), P.natDegree ≤ g →
  (∀ i, (P.coeff i).totalDegree ≤ g) → P.map (aeval w).toRingHom ≠ 0 → P.eval₂ (aeval w).toRingHom a = 0 → ComplexAnalyticNs58 k (T 8 g) y a) ∧
  (¬ AlgebraicIndependent k w → ∃ P : MvPolynomial κ k, P ≠ 0 ∧ P.totalDegree ≤ T 8 g ∧ aeval w P = 0)
def PolynomialRingsNs1500 : Prop := IsMatrixLinearEqPred1128 fun k _ _ κ _ _ _ _ g _ w => ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (z : κ → Ω),
  (∀ P ∈ polyIdealPrimeDef k w, P.totalDegree ≤ T 20 g → aeval z P = 0) → polyIdealPrimeDef k w ≤ polyIdealPrimeDef k z
def MvpolyPolyCoeffStruct26 : Prop := IsMatrixLinearEqPred1128 fun k L _ κ _ _ _ _ g _ w => ∀ S : Finset κ, (∀ O : ValuationSubring L, Over k O → (∀ l, w l ∈ O) →
  ∃ l ∈ S, O.valuation (w l) = 1) → ∃ Q : κ → MvPolynomial κ k, (∀ l, (Q l).totalDegree ≤ T 30 g) ∧ ∑ l ∈ S, w l * aeval w (Q l) = 1
def IsWittSubspaceMemPred12 : Prop := IsMatrixLinearEqPred1128 fun k L _ _ _ _ _ _ g y w => Set.range y ⊆ Set.range w → ∀ a : L, a ∈ adjoin k (Set.range w) → ComplexAnalyticNs58 k g y a →
  AbsStruct78 k (T 20 g) w a
def IsDetSumExistsPred2 : Prop := ∀ (Ω L τ ι ι' : Type) [Field Ω] [CharZero Ω] [Field L] [IsAlgClosed L] [Algebra Ω L] [Finite τ] [Fintype ι] (y : τ → L)
  (v : ι' → ι → L), IsTranscendenceBasis Ω y → ∃ (r : ℕ) (σ : Fin r → L ≃ₐ[Ω] L) (α : Fin r → ι') (c : Fin r ↪ ι),
    (∀ j t, ∃ n : ℤ, n.natAbs ≤ card ι ∧ σ j (y t) = y t + n) ∧ (of fun j j' => σ j (v (α j) (c j'))).det ≠ 0 ∧
    ∀ i ∉ Set.range c, ∃ u : ι → Ω, u i = 1 ∧ (∀ i' ∉ Set.range c, i' ≠ i → u i' = 0) ∧ ∀ a, ∑ l, u l • v a l = 0
def IsFinrankLePred12 : Prop := ∀ (k Ω L β τ τ' ι ι' V : Type) [Field k] [CharZero k] [Field Ω] [Field L] [Algebra k Ω] [Algebra Ω L] [Algebra k L]
  [IsScalarTower k Ω L] [Fintype β] [Fintype τ] [Fintype τ'] [Fintype ι] [AddCommGroup V] [Module Ω V] (g : ℕ) (b : β → Ω) (S : τ → β)
  (y : τ' → L) (v : ι' → ι → L) (φ : (ι → Ω) →ₗ[Ω] V), adjoin k (Set.range b) = ⊤ → MatrixLinearNs2412 k g (b ∘ S) b →
  (∀ a, MatrixLinearNs2412 k g (Sum.elim (algebraMap Ω L ∘ b ∘ S) y) (v a)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • v a l = 0) →
    ∃ u, φ u ≠ 0 ∧ (∀ a, ∑ l, u l • v a l = 0) ∧ ∀ l, ∃ p : MvPolynomial β k, p.totalDegree ≤ T 50 g ∧ u l = aeval b p

def CoreArithmeticNs1322 (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (g : ℕ) (y z : Fin n → L) : Prop :=
  ∀ j, z j ≠ 0 ∧ ComplexAnalyticNs58 k g (fun i : Set.Iio j => y i) (y j - z j)
abbrev MatrixLinearNs718 (k : Type) [Field k] (n : ℕ) := Fin n → MvPolynomial (Fin n) k
def IsCardTotDegValExistsPred : Prop := IsConvexMeasureNeZeroPred fun k L _ _ _ n D y => ∀ g z, CoreArithmeticNs1322 k g y z → ∃ U : Finset (MatrixLinearNs718 k (n + 1)), U.card ≤ g ^ (n + 1) ∧
  (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ g) ∧ ∀ O : ValuationSubring L, Over k O →
    ∃ u ∈ U, 1 ≤ O.valuation (∏ j, z j) * O.valuation (IsInfPlaceFinPlaceExistsPred4 D fun i => aeval y (u i))
def IsCompactNormExistsPred : Prop := IsConvexMeasureNeZeroPred fun k L _ _ _ n D y => ∀ (g : ℕ) (A : Finset L), MatrixLinearNs2412 k g y (fun a : A => a.1) → ∃ U : Finset (MatrixLinearNs718 k (n + 1)),
  U.card ≤ T (50 * g) g ∧ (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ T (50 * g) g) ∧
  ∀ O : ValuationSubring L, Over k O → (∃ a ∈ A, a ≠ 0 ∧ O.valuation a ≠ 1) → ∃ u ∈ U, ∀ γ ∈ A, ∀ (e l : ℕ) (s : Fin l → L), 0 < e →
    (∀ i, s i ∈ A) → MatrixLinearNs2330 D γ e (valDef_34 · s) → O.valuation γ ^ e < O.valuation (IsInfPlaceFinPlaceExistsPred4 D fun i => aeval y (u i)) ^ e * valDef_34 O s
def LinIndepAbsStruct : Prop := IsConvexMeasureNeZeroPred fun k L _ _ _ _ D y => ∀ (κ : Type) [Fintype κ] (g l : ℕ) (w : κ → L) (s : Fin l → L), MatrixLinearNs2412 k g y w → MatrixLinearNs2412 k g y s →
  Set.range y ⊆ Set.range w → ∃ q : MvPolynomial κ k, q.totalDegree ≤ T 30 g ∧ aeval w q ≠ 0 ∧ ∀ γ ∈ adjoin k (Set.range w), ∀ e, 0 < e →
    MatrixLinearNs2330 D γ e (valDef_34 · s) → ∃ p : MvPolynomial κ k, p.totalDegree ≤ T 30 g ∧ aeval w q * γ = aeval w p

def CoreArithmeticNs930 {E Λ : Type} [Field E] [NumberField E] (g : ℕ) (lam : Λ → E) : Prop := finrank ℚ E ≤ g ∧ ArtinGaloisNs2890.discrLogAbsDef_2 E ≤ g ∧ ∃ N : ℕ, 0 < N ∧ N ≤ g ∧
  ∀ l, IsIntegral ℤ (N * lam l) ∧ ∀ v : InfinitePlace E, v (lam l) ≤ N
def IsPolynomialRingsExistsPred454 : Prop := ∀ (L τ κ Λ ι : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] [Finite ι] (g : ℕ) (w : κ → L) (S : τ → κ)
  (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ), B.ConvexMeasureNs1988 g (w ∘ S) w → card Λ ≤ g → (∀ a, Bounded2 g (F a)) →
  (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E),
    CoreArithmeticNs930 (T 60 g) mu ∧ ∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises w x →
      (∀ a, aeval (Sum.elim x (j ∘ mu)) (F (some a)) = 0) ∧ (aeval (Sum.elim x (j ∘ mu)) (F none) = 0 → Exceptional (T 60 g) (x ∘ S))
def MvpolyPolyInfPlaceStruct : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H : ℝ), n + card Λ + card B ≤ g → CoreArithmeticNs930 g mu → (∀ β i, Bounded2 g (u β i)) → 0 ≤ H →
  (∀ i, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, y i] ≤ H) → ¬ Exceptional (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, artin_galois_lt_of_sum_lem (fun p => Real.log (norm_integral_eq_of_measurable_lem p)) j v α β ≤ finrank ℚ E * (H + (T 30 g : ℕ))
def IsInfPlaceFinPlaceExistsPred6 : Prop := ∀ (E ι ι' ι'' B κ : Type) [Field E] [NumberField E] [Fintype ι] [Fintype ι'] [Fintype ι''] [Finite B] [Finite κ]
  (γ : ι → E) (s : ι' → E) (b : ι'' → E) (j : B → E) (v : B → κ → E) (e N : ℕ) (C : ℝ), 0 < e → 0 < N → s ≠ 0 → (∀ β, j β ≠ 0 ∧ ∀ i, v β i ≠ 0) →
  (∀ (p : InfinitePlace E) i, ∃ β k, p (γ i) ^ e ≤ N * (p (j β) ^ e * p (s k))) →
  (∀ (p : FinitePlace E) i, ∃ β k, p N * p (γ i) ^ e ≤ p (j β) ^ e * p (s k) ∧
    (p N = 1 → (∀ l, p (v β l) = 1) ∨ p (γ i) ^ e < p (j β) ^ e * p (s k))) →
  (∀ p : FinitePlace E, (∀ l, p (b l) ≤ 1) → ∃ ξ, ⨆ k, p (s k) = p ξ ^ e) → (∀ α β, artin_galois_lt_of_sum_lem (fun p => Real.log (norm_integral_eq_of_measurable_lem p)) j v α β ≤ finrank ℚ E * C) →
    e * ArtinGaloisNs2890.logHeightFinrankDef_2 γ ≤ ArtinGaloisNs2890.logHeightFinrankDef_2 s + e * (∑ l, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, b l] + max C 0 + 3 * N)
def ComplexAnalyticNs108 : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  SchemesCurvesNs954 ℚ D (w ∘ S) → B.ConvexMeasureNs1988 g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, Bounded2 g (F a)) → Bounded2 g q →
  (∀ a, (∀ i, Bounded2 g (p a i)) ∧ ∀ i, Bounded2 g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, MatrixLinearNs2330 D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (valDef_34 · fun k => aeval w (s a k))) →
  ∃ mu : Λ → ArtinGaloisStruct462, (∀ x : κ → ArtinGaloisStruct462, Specialises w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (x : κ → ℚ) (H : ℝ), Specialises w x → ¬ Exceptional (W g) (x ∘ S) → (∀ l, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : ArtinGaloisStruct462)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring ℚ, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ, valDef_34 O (fun k => aeval x (s a k)) = O.valuation ξ ^ e) → e * affineHeight (fun i => aeval (Sum.elim (fun l => (x l : ArtinGaloisStruct462)) mu) (p a i)) ≤
          ArtinGaloisNs2890.logHeightFinrankDef_2 (fun k => aeval x (s a k)) + e * ((β.card + 1) * H + (W g : ℕ))

abbrev MatrixLinearStruct196 (M : ℕ) := Fin (M + 1) → ArtinGaloisStruct462
def PolynomialRingsNs1906 {M : ℕ} (g : MatrixLinearStruct196 M → MatrixLinearStruct196 M) (δ l : ℕ) (z : MatrixLinearStruct196 M) : Prop := ∃ c : ℝ, ∀ n, l * affineHeight (g^[n] z) ≤ δ ^ n + c
namespace PolynomialRingsNs1906
variable {M M' δ l l' : ℕ} {g : MatrixLinearStruct196 M → MatrixLinearStruct196 M} {g' : MatrixLinearStruct196 M' → MatrixLinearStruct196 M'} {z : MatrixLinearStruct196 M}
theorem mvpoly_poly_eq_lem_20 : PolynomialRingsNs1906 g δ 0 z := ⟨0, fun n => by simp⟩
theorem mono (q : l' ≤ l) : PolynomialRingsNs1906 g δ l z → PolynomialRingsNs1906 g δ l' z := fun ⟨c, a⟩ => ⟨c, fun n =>
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q) (witt_subspace_le_lem_930 _)).trans (a n)⟩
theorem abs_le_lem_10 (m : ℕ) : PolynomialRingsNs1906 g δ l z → PolynomialRingsNs1906 g^[m] (δ ^ m) l z := fun ⟨c, a⟩ => ⟨c, fun n => by
  rw [← Function.iterate_mul, Nat.cast_pow, ← pow_mul]; exact a _⟩
theorem next (d : 0 < δ) : PolynomialRingsNs1906 g δ (δ * l) z → PolynomialRingsNs1906 g δ l (g z) := fun ⟨c, a⟩ => ⟨c / δ, fun n => by
  have a := a (n + 1)
  rw [Function.iterate_succ_apply, pow_succ, Nat.cast_mul] at a
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 d)]
  linarith⟩
theorem map {Z : MatrixLinearStruct196 M → MatrixLinearStruct196 M' → Prop} (st : ∀ v w, Z v w → Z (g v) (g' w)) {C : ℝ} (b : ∀ v w, Z v w → affineHeight w ≤ affineHeight v + C) {w : MatrixLinearStruct196 M'}
    (m : Z z w) : PolynomialRingsNs1906 g δ l z → PolynomialRingsNs1906 g' δ l w := fun ⟨c, a⟩ => ⟨c + l * C, fun n => by
  have : Z (g^[n] z) (g'^[n] w) := n.rec m fun n i => by simp only [Function.iterate_succ_apply']; exact st _ _ i
  linarith [mul_le_mul_of_nonneg_left (b _ _ this) l.cast_nonneg, a n]⟩
theorem abelian_heights_le_lem_94 (d : 2 ≤ δ) (h : MatrixLinearStruct196 M → ℝ) {C : ℝ} (b : ∀ v, h v ≤ affineHeight v + C) :
    PolynomialRingsNs1906 g δ 1 z → ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := fun ⟨c, a⟩ =>
  AbelianHeightsNs384.CoreArithmeticNs3798.abelian_heights_le_lem_94 d ⟨c + C, fun n => by have := a n; push_cast at this ⊢; linarith [b (g^[n] z)]⟩
end PolynomialRingsNs1906
structure PolynomialRingsNs2078 (M κ δ : ℕ) where
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (ArtinGaloisNs1316 M ArtinGaloisStruct462)
  prime : I.IsPrime
  hom : Hom I
  dim : Algebra.trdeg ArtinGaloisStruct462 (ArtinGaloisNs1316 M ArtinGaloisStruct462 ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462
  artin_galois_eq_lem_1890 : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : MatrixLinearStruct196 M, I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x → matrix_linear_exists_lem_20 F x = 0 → x = 0
namespace PolynomialRingsNs2078
variable {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ)
def P (l : ℕ) : Set (MatrixLinearStruct196 M) := {x | x ≠ 0 ∧ D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x ∧ (∀ j, ∃ q : ℚ, x j = q) ∧ PolynomialRingsNs1906 (matrix_linear_exists_lem_20 D.F) δ l x}
theorem norm_sum_le_lem {l l' : ℕ} (h : l' ≤ l) : D.P l ⊆ D.P l' := fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.mono h⟩
theorem polynomial_rings_eq_lem_1114 {l : ℕ} {x : MatrixLinearStruct196 M} {c : ArtinGaloisStruct462} (h : c ≠ 0) : PolynomialRingsNs1906 (matrix_linear_exists_lem_20 D.F) δ l x → PolynomialRingsNs1906 (matrix_linear_exists_lem_20 D.F) δ l (c • x) :=
  PolynomialRingsNs1906.map (Z := fun v w => ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, a, b⟩ => ⟨c ^ δ, pow_ne_zero _ a, b ▸ PolynomialRingsNs6.artin_galois_eq_of_mvpoly_poly_lem_38 D.artin_galois_eq_lem_1890 c v⟩)
    (fun v _ ⟨c, a, b⟩ => by rw [b, witt_subspace_eq_lem_554 _ a, add_zero]) ⟨c, h, rfl⟩
def MatrixLinearNs2764 (G : ℕ) (H : ArtinGaloisNs1316 M ArtinGaloisStruct462) : Prop := H ∉ D.I ∧ ∃ e ≤ G, H.IsHomogeneous e
def CoreArithmeticNs3878 (G : ℕ) (Y : Set (MatrixLinearStruct196 M)) : Prop := ∀ H, D.MatrixLinearNs2764 G H → ∃ x ∈ Y, eval x H ≠ 0
structure ConvexMeasureSitesNs2 (k G : ℕ) : Prop where
  le : M + δ ≤ k
  cut : ∀ x : MatrixLinearStruct196 M, (∀ P ∈ D.I, P.totalDegree ≤ k → eval x P = 0) → D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x
  artin_galois_exists_of_submodule_lem : ∀ x ∈ D.P 0, ∃ c : ArtinGaloisStruct462, c • matrix_linear_exists_lem_20 D.F x ∈ D.P 0
  dense : D.CoreArithmeticNs3878 G (D.P G)
theorem ConvexMeasureSitesNs2.next {D : PolynomialRingsNs2078 M κ δ} {k G l : ℕ} (o : D.ConvexMeasureSitesNs2 k G) {x : MatrixLinearStruct196 M} (h : x ∈ D.P (δ * l)) : ∃ c : ArtinGaloisStruct462, c • matrix_linear_exists_lem_20 D.F x ∈ D.P l :=
  (o.artin_galois_exists_of_submodule_lem x (D.norm_sum_le_lem (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.polynomial_rings_eq_lem_1114 (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def CombinatoricsGraphNs978 : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra ArtinGaloisStruct462 L] (x : Fin (M + 1) → L) (φ : L →ₐ[ArtinGaloisStruct462] L)
  (V : Submodule ArtinGaloisStruct462 L), polyIdealPrimeDef ArtinGaloisStruct462 x = D.I → adjoin ArtinGaloisStruct462 (Set.range x) = ⊤ → φ ∘ x = matrix_linear_exists_lem_20 D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over ArtinGaloisStruct462 O → O.valuation a ≤ valDef_34 O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span ArtinGaloisStruct462 (Set.range x)
def AbelianHeightsNs112 (g : Matrix (Fin (M + 1)) (Fin (M + 1)) ArtinGaloisStruct462) (U : ℝ) : Prop := ∀ x ∈ D.P 1, affineHeight (g *ᵥ x) ≤ U
end PolynomialRingsNs2078
def IsMatrixLinearEqPred320 (P : ∀ {M κ δ : ℕ}, PolynomialRingsNs2078 M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : PolynomialRingsNs2078 M κ δ) k G, D.ConvexMeasureSitesNs2 k G → P D k G
def wittSubspaceDef_28 (G : ℕ → ℕ) (k : ℕ) : ℕ := T 12 (G (T 40 k))
def IsArtinGaloisExistsPred504 : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ M δ e n k₀, 2 ≤ δ → M + δ + e ≤ k₀ → T 9 ((wittSubspaceDef_28 G)^[M + 2] k₀) ≤ n →
  AbelianHeightsNs384.PolynomialRingsNs6.MvpolyPolyStruct48 (M := M) affineHeight δ e n → ∃ (κ δ' k : ℕ) (D : PolynomialRingsNs2078 M κ δ'), D.ConvexMeasureSitesNs2 k (G k)
def IsSubmoduleExistsPred104 : Prop := IsMatrixLinearEqPred320 fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def IsValExistsPred110 : Prop := IsMatrixLinearEqPred320 fun {M _ _} D k _ => ∃ e ≤ T 20 k, ∃ Δ ∉ D.I, Δ.IsHomogeneous e ∧ ∀ (L : Type) [Field L] [Algebra ArtinGaloisStruct462 L]
  (x : Fin (M + 1) → L) (a : L), polyIdealPrimeDef ArtinGaloisStruct462 x = D.I → a ∈ adjoin ArtinGaloisStruct462 (Set.range x) →
  (∀ O : ValuationSubring L, Over ArtinGaloisStruct462 O → O.valuation a ≤ valDef_34 O x) → ∃ A : ArtinGaloisNs1316 M ArtinGaloisStruct462, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A
def MatrixLinearNs2598 : Prop := IsMatrixLinearEqPred320 fun {_ κ δ} _ k G => ∀ G', T 60 (k + G') ≤ G → ∃ (M' : ℕ) (D' : PolynomialRingsNs2078 M' κ δ), D'.ConvexMeasureSitesNs2 (T 60 k) G' ∧ D'.CombinatoricsGraphNs978
def IsDetExistsPred26 : Prop := IsMatrixLinearEqPred320 fun {M κ δ} D k G => ∀ g (U : ℝ), D.CombinatoricsGraphNs978 → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.AbelianHeightsNs112 g U →
  ∃ D' : PolynomialRingsNs2078 M κ δ, D'.ConvexMeasureSitesNs2 k G ∧ D'.CombinatoricsGraphNs978 ∧ D'.AbelianHeightsNs112 1 ((T 4 k : ℕ) * U)
def MvpolyPolyTotDegStruct32 : Prop := IsMatrixLinearEqPred320 fun D k G => (∃ U, D.AbelianHeightsNs112 1 U) ∧ ∀ u : ℕ, T 6 (k + u) ≤ G → ¬ D.AbelianHeightsNs112 1 u

structure MvpolyPolyIdealStruct146 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → ℚ
  low : ∀ i, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ Exceptional G (b ∘ S)
  Ω : Type
  [polynomialRingsDef_528 : Field Ω]
  [matrix_linear_eventually_lem_106 : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
  reg : ∀ a : Ω, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ Ω)
  lin_indep_exists_lem : B.ConvexMeasureNs1988 j (β ∘ S) β
  I : Ideal (ArtinGaloisNs1316 M Ω)
  hom : Hom I
  polynomial_rings_eq_lem_2166 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (ArtinGaloisNs1316 M Ω ⧸ I) = (κ + 1 : ℕ)
  f : Fin (M + 1) → (Fin (M + 1) → Fin (δ + 1)) → Fin s
  c : Fin (M + 1) → Fin (M + 1) → (Fin (M + 1) → Fin (t + 1)) → Fin s
  maps : ∀ P ∈ I, bind₁ (fun i => C.matrixLinearDef_1116 (β ∘ f i)) P ∈ I
  matrix_linear_eq_lem_3490 : ∀ i, X i ^ (t + δ) - ∑ l, C.matrixLinearDef_1116 (β ∘ c i l) * C.matrixLinearDef_1116 (β ∘ f l) ∈ I
  sp : ∃ a : ArtinGaloisStruct462, a ≠ 0 ∧ ∀ i, C.matrixLinearDef_1116 (fun μ => (b (f i μ) : ArtinGaloisStruct462)) - MvPolynomial.C a * D.F i ∈ D.I ∧
    X i ^ (t + δ) - ∑ l, C.matrixLinearDef_1116 (fun μ => (b (c i l μ) : ArtinGaloisStruct462)) * C.matrixLinearDef_1116 (fun μ => (b (f l μ) : ArtinGaloisStruct462)) ∈ D.I
  e : Fin (κ + 1) ↪ Fin (M + 1)
  ind : ∀ P : ArtinGaloisNs1316 κ ArtinGaloisStruct462, rename e P ∈ D.I → P = 0
  Δ : ArtinGaloisNs1316 M ArtinGaloisStruct462
  off : D.MatrixLinearNs2764 k Δ
  matrix_linear_nonempty_lem_12 : ∀ m, ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), CoreArithmeticNs146 I κ x ∧
    (∀ i, x i (e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (e p.2.succ)) ∧
    (∀ i l, AlgOfSize j (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (e p.succ)) (x i l)) ∧
    ∀ z : Fin m → MatrixLinearStruct196 M, (∀ i, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (z i) ∧ z i (e 0) = 1 ∧ eval (z i) Δ ≠ 0) →
      Specialises (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim (fun i => (b i : ArtinGaloisStruct462)) z.uncurry)
attribute [instance] MvpolyPolyIdealStruct146.polynomialRingsDef_528 MvpolyPolyIdealStruct146.matrix_linear_eventually_lem_106
def IsArtinGaloisExistsPred554 : Prop := IsMatrixLinearEqPred320 fun D k G => T 40 k ≤ G → ∀ (U : ℝ) (G₀ : ℕ → ℕ), 1 ≤ U → D.AbelianHeightsNs112 1 U → Monotone G₀ → (∀ x, T 60 x ≤ G₀ x) →
  ∃ j, T 40 k ≤ j ∧ j ≤ G₀^[T 42 k] k ∧ Nonempty (MvpolyPolyIdealStruct146 D (T 40 k) j (G₀ j) U)
def MatrixDetSumStruct18 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : ConvexMeasureNs1988 ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → ArtinGaloisNs1316 Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : MatrixLinearNs42 Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), SchemesCurvesNs954 ℚ D y →
    CoreArithmeticNs146 Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      MatrixLinearNs2330 D (η * (C.map (algebraMap Ω L) *ᵥ sum_iff_lem_44 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (valDef_34 O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, valDef_34 O ((matrix_linear_exists_lem_20 Φ.F)^[ν] (x i)) ^ w a
structure CoreArithmeticNs1482 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (j m G : ℕ) (Θ : ℝ) where
  A : MatrixLinearNs42 D.I
  le : A.e + A.r 0 + A.r 1 ≤ j
  C : ∀ a, Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) ArtinGaloisStruct462
  det : ∀ a, (C a).det ≠ 0
  ArtinGaloisNs636 : ∀ l, (Fin l → MatrixLinearStruct196 M) → Prop
  nil : ArtinGaloisNs636 0 Fin.elim0
  smul : ∀ l x (c : Fin l → ArtinGaloisStruct462), (∀ i, c i ≠ 0) → ArtinGaloisNs636 l x → ArtinGaloisNs636 l fun i => c i • x i
  snoc : ∀ l < m, ∀ x, ArtinGaloisNs636 l x → ∃ H, D.MatrixLinearNs2764 G H ∧ ∀ z ∈ D.P G, eval z H ≠ 0 → ArtinGaloisNs636 (l + 1) (Fin.snoc x z)
  ht : ∀ x, ArtinGaloisNs636 m x → ∀ a, affineHeight (C a *ᵥ sum_iff_lem_44 (A.P a) x) ≤ Θ
def MatrixLinearNs1854 : Prop := IsMatrixLinearEqPred320 fun D k G => ∀ (k' j m G₀ : ℕ) (U : ℝ), k ≤ k' → k' ≤ j → T 50 j ≤ m → W (W m) ≤ G₀ → W (W (W m)) ≤ G → 1 ≤ U → D.AbelianHeightsNs112 1 U →
  MvpolyPolyIdealStruct146 D k' j G₀ U → Nonempty (CoreArithmeticNs1482 D (T 50 j) m (W (W (W m))) ((T 4 k' : ℕ) * U + (W (W m) : ℕ)))
def IsFinrankEqPred8 : Prop := ∀ (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) ArtinGaloisStruct462) (w : Fin m → Fin 2 × Fin r → Fin r → ArtinGaloisStruct462)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  0 ≤ Θ → (∀ i : Fin m → Fin 2 × Fin r, affineHeight (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, affineHeight ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r)
def ArtinGaloisNs842 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : MatrixLinearNs42 D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) ArtinGaloisStruct462)
  (Y : Finset (MatrixLinearStruct196 M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.CoreArithmeticNs3878 (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x ∧
    ∀ a, ∀ z ∈ ({x, matrix_linear_exists_lem_20 D.F x} : Set (MatrixLinearStruct196 M)), affineHeight (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def CoreArithmeticNs3844 : Prop := IsMatrixLinearEqPred320 fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → CoreArithmeticNs1482 D j m G' Θ →
  ArtinGaloisNs842 D j ((T 20 j : ℕ) * (Θ / m + 1))
def IsPolynomialRingsEqPred1350 : Prop := IsMatrixLinearEqPred320 fun D k _ => ∀ j (ε : ℝ), k ≤ j → 1 ≤ ε → D.CombinatoricsGraphNs978 → ArtinGaloisNs842 D j ε → ∃ g, g.det ≠ 0 ∧ D.AbelianHeightsNs112 g ((T 40 j : ℕ) * ε)
def core_arithmetic_eq_of_matrix_lem_476 (k : ℕ) : ℕ := W^[T 110 k] k
def MvpolyPolyPrimeStruct46 : Prop := ∀ M κ δ (D : PolynomialRingsNs2078 M κ δ) k, ¬ D.ConvexMeasureSitesNs2 k (core_arithmetic_eq_of_matrix_lem_476 k)
def IsWittSubspaceEqPred1300 : Prop := MatrixLinearNs2598 → IsDetExistsPred26 → MvpolyPolyTotDegStruct32 → IsArtinGaloisExistsPred554 → MatrixLinearNs1854 → CoreArithmeticNs3844 → IsPolynomialRingsEqPred1350 → MvpolyPolyPrimeStruct46
def IsMatrixLinearEqPred862 : Prop := IsArtinGaloisExistsPred504 → MvpolyPolyPrimeStruct46 → ConvexMeasurePermNs

end
end MatrixLinearNs2554
