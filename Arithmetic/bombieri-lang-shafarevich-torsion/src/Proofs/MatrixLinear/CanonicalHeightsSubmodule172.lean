import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open Module Matrix
open Fintype (card)
section IsCombinatoricsGraphIffPred16
variable {ι κ T Z : Type}
def submoduleDef_172 (e : ℕ) (y : Z → ι → Q) : Submodule Q (Z → Q) := .span Q (Set.range fun w z => prod_eq_lem_2 e (y z) w)
def artinGaloisDef_56 (e : ℕ) (y : Z → ι → Q) (S : Set Z) : ℕ := finrank Q (submoduleDef_172 e fun z : S => y z)
def matrixDef_400 (x : T → ι → Q) (s : Q ≃+* Q) (p : T × T) : ι × ι → Q := sum_iff_lem_44 (x p.1) (s ∘ x p.2)
def CoreArithmeticNs2824 {r : ℕ} (v : MatrixLinearOneNs2) (A : Matrix (Fin r) (Fin r) Q) : ℝ := ∑ i, Real.log (val_iff_lem_8 v (A i)) - Real.log (v A.det)
def Ab (p : ℕ) (v : MatrixLinearOneNs2) : Prop := p.Prime ∧ IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹
def CoreArithmeticNs1748 (k : ArtinGaloisNs220) (s : Q ≃+* Q) (Ω : ℝ) : Prop := ∃ P : Finset ℕ, Ω ≤ ∑ p ∈ P, Real.log p ∧ ∀ p ∈ P, ∃ (v : MatrixLinearOneNs2) (s' : Q ≃+* Q), Ab p v ∧
  (∀ z, v z ≤ 1 → v (s' z - z) < 1) ∧ ∀ z ∈ k, s' z = s z
variable [Fintype ι] [Fintype κ]
def IsAbsEqZeroPred2 (e : ℕ) (y : Z → ι → Q) (S : Set Z) : Set Z := {b | ∀ p : ArtinGaloisNs1316 e ι, (∀ a ∈ S, p ⬝ᵥ prod_eq_lem_2 e (y a) = 0) → p ⬝ᵥ prod_eq_lem_2 e (y b) = 0}
variable [AddCommGroup T]
omit [Fintype ι] in
def row (y : T → ι → Q) (n a b : ℕ) (z : T) := sum_iff_lem_44 (prod_eq_lem_2 a (y (n • z))) (prod_eq_lem_2 b (y z))
omit [Fintype ι] in
def CoreArithmeticNs1732 (y : T → ι → Q) (C : ℕ) : Prop := ∀ ν a b, C * 4 ^ ν ≤ b → ∃ c : T → Q, (∀ z, c z ≠ 0) ∧
  Submodule.span Q (Set.range fun J z => c z * row y (2 ^ ν) a b z J) = submoduleDef_172 (a * 4 ^ ν + b) y
def matrix_linear_le_lem_12 (S : Set T) (b : T) : Set (T × T) := (fun a => (a, a + b)) '' S
def CoreArithmeticNs1236 (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∀ b, (0, b) ∈ core_arithmetic_eq_lem_154 (matrixDef_400 x s) (matrix_linear_le_lem_12 Γ 0) → IsOfFinAddOrder b → b = 0
omit [AddCommGroup T] in
def IsMatrixExistsPred32 (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∃ M : Matrix ι ι Q, ∀ a ∈ Γ, ConvexMeasureNs1122 (s ∘ x a) (M *ᵥ x a)
def IsNcardAbsEqZeroPred (x : T → ι → Q) (R : ℕ) : Prop := (∀ K : AddSubgroup T, core_arithmetic_eq_lem_154 x K ⊆ K → (∀ b ∈ K, 2 • b = 0 → b = 0) → (K : Set T).Finite) ∧
  ∀ l : ℕ, 0 < l → {b : T | l • b = 0}.encard ≤ (l ^ R : ℕ)
def CoreArithmeticNs3798 (k : ArtinGaloisNs220) (x : T → ι → Q) (S : Set T) (t U : ℝ) : Prop :=
  0 ≤ t ∧ 1 ≤ U ∧ (∀ a ∈ S, ArtinGaloisNs2824 k (x a) ∧ coeff_sum_mem_lem_80 (ht ∘ x) a ≤ t) ∧ ∀ a, ht (x a) ≤ coeff_sum_mem_lem_80 (ht ∘ x) a + U
end IsCombinatoricsGraphIffPred16

def IsMatrixDetLogNeZeroPred : Prop := ∀ (v : MatrixLinearOneNs2) (r r' : ℕ) (A A' : Matrix (Fin r) (Fin r) Q) (S T : Matrix (Fin r) (Fin r') Q) (l l' : Fin r → Q) (α α' : ℝ),
  A.det ≠ 0 → A'.det ≠ 0 → Function.Injective T.mulVec → (∀ i, l i ≠ 0) → A * S = diagonal l * A * T → A' * S = diagonal l' * A' * T →
  0 < α → (∀ I : Finset (Fin r), I.card = r' → α ≤ ∏ i ∈ I, v (l i) ∧ ∏ i ∈ I, v (l' i) ≤ α') →
    Real.log α - Real.log α' ≤ CoreArithmeticNs2824 v A + CoreArithmeticNs2824 v A' + 2 * Real.log (wt v (r ^ (2 * r)))
def IsFinrankMatrixDetNeZeroPred : Prop := ∀ (F : ArtinGaloisNs220) (r D : ℕ) (A : Matrix (Fin r) (Fin r) Q), FiniteDimensional ℚ F → finrank ℚ F ≤ D → A.det ≠ 0 →
  (∀ i, ArtinGaloisNs2824 F (A i)) → (∀ (P : Finset ℕ) (v : ℕ → MatrixLinearOneNs2), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, CoreArithmeticNs2824 (v p) A ≤ D * (∑ i, ht (A i) + r * Real.log r)) ∧
    ∀ (φ : Q →+* ℂ) (v : MatrixLinearOneNs2), (∀ z, v z = ‖φ z‖) → CoreArithmeticNs2824 v A ≤ D * (∑ i, ht (A i) + r * Real.log r)
def FinrankSubmoduleDetStruct : Prop := ∀ (Z J : Type) [Fintype J] (f : J → Z → Q) (A B : Set Z),
  (∀ p : J → Q, (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0) → ∃ (r : ℕ) (j : Fin r → J) (z z' : Fin r → Z),
    r = finrank Q (Submodule.span Q (Set.range fun j (b : B) => f j b)) ∧ (∀ i, z i ∈ A ∧ z' i ∈ B) ∧
    (of fun i l => f (j l) (z i)).det ≠ 0 ∧ (of fun i l => f (j l) (z' i)).det ≠ 0 ∧
    ∀ g ∈ Submodule.span Q (Set.range f), ∃ c : Fin r → Q, ∀ w ∈ A ∪ B, g w = ∑ l, c l * f (j l) w
def MatrixLinearStruct150 : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (k₀ m N J : ℕ), (∀ z, y z ≠ 0) → S.Nonempty →
  (∀ e, 0 < artinGaloisDef_56 e y S ∧ artinGaloisDef_56 e y S ≤ artinGaloisDef_56 (e + 1) y S ∧ artinGaloisDef_56 e y S ≤ (e + 1) ^ card ι) ∧
    (0 < N → (k₀ + J * N * m + 1) ^ card ι < 2 ^ J → ∃ i < J * N, N * artinGaloisDef_56 (k₀ + i * m + m) y S ≤ (N + 1) * artinGaloisDef_56 (k₀ + i * m) y S)
def DetSumStruct2 : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (p : ℕ) (v : MatrixLinearOneNs2) (r k a t : ℕ) (g : Fin r → Z → Q)
  (z z' : Fin r → Z) (P P' : Z → Fin 2 → Q) (ϖ : Q) (I : Finset (Fin r)), Ab p v → (∀ w, y w ≠ 0) → (∀ i, z i ∈ S ∧ z' i ∈ S) →
  (of fun i l => g l (z i)).det ≠ 0 → (of fun i l => g l (z' i)).det ≠ 0 →
  (∀ f ∈ submoduleDef_172 (k + a * t) y, ∃ c : Fin r → Q, ∀ w ∈ S, f w = ∑ l, c l * g l w) → (∀ i j, (fun w => P w i * P' w j) ∈ submoduleDef_172 t y) →
  ϖ ≠ 0 → v ϖ < 1 → (∀ i, v (P (z' i) 0 * P' (z' i) 1 - P (z' i) 1 * P' (z' i) 0) ≤ v ϖ * (val_iff_lem_8 v (P (z' i)) * val_iff_lem_8 v (P' (z' i)))) →
  (∀ i ∈ I, P (z i) ≠ 0 ∧ P' (z i) ≠ 0 ∧ ¬ TensorLiouvilleNs68 v (P (z i)) (P' (z i))) →
    a * ((I.card : ℝ) + artinGaloisDef_56 k y S - r) * -Real.log (v ϖ) ≤ CoreArithmeticNs2824 v (of fun i l => g l (z i)) + CoreArithmeticNs2824 v (of fun i l => g l (z' i))
def IsFinrankLogAbsExistsPred : Prop := ∀ (k : ArtinGaloisNs220) (D : ℕ), FiniteDimensional ℚ k → finrank ℚ k ≤ D → (∀ p v, Ab p v →
  (∀ z ∈ k, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹) ∧ ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) ∧
    ∀ z ∈ k, z ≠ 0 → ∀ (P : Finset ℕ) (v : ℕ → MatrixLinearOneNs2), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, |Real.log (v p z)| ≤ 2 * D * ht ![1, z]
def IsDiscrFinrankLogExistsPred22 : Prop := ∀ (k : ArtinGaloisNs220) (Ω : ℝ), FiniteDimensional ℚ k → 0 ≤ Ω → ∃ (k₁ : ArtinGaloisNs220) (_ : NumberField k₁), k₁ ≤ k ∧
  (∀ z ∈ k, (∀ s, CoreArithmeticNs1748 k s Ω → s z = z) → z ∈ k₁) ∧ Real.log |(NumberField.discr k₁ : ℝ)| ≤ 2 * finrank ℚ k ^ 3 * Ω
def NcardStruct4 : Prop := ∀ (ι Z : Type) [Fintype ι] (x : Z → ι → Q) (β e : ℕ) (K : Set Z), (∀ a, x a ≠ 0) → (∀ a b, ConvexMeasureNs1122 (x a) (x b) → a = b) →
  CutOutInWeight β x → IsAbsEqZeroPred2 e x K ⊆ K → K.Finite → K.encard ≤ ((e + β + 2) ^ (2 ^ card ι) : ℕ)
def MatrixLinearStruct144 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L s, MatrixLinearStruct4 x L →
  (∃ L', MatrixLinearStruct4 (matrixDef_400 x s) L') ∧ ∀ C, CoreArithmeticNs1732 x C → CoreArithmeticNs1732 (matrixDef_400 x s) C
def MatrixLinearStruct122 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (y : T → ι → Q) L (Γ : AddSubgroup T) e, MatrixLinearStruct4 y L →
  ∃ H : AddSubgroup T, Γ ≤ H ∧ IsAbsEqZeroPred2 (4 * e) y H ⊆ H ∧ ∀ g ∈ H, ∀ n ≤ e, IsAbsEqZeroPred2 n y ((· + g) '' Γ) = IsAbsEqZeroPred2 n y Γ
def MatrixPrimeStruct : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (k : ArtinGaloisNs220) (l : ℕ) (b : T) (h_step_hyp_11688 : Q), MatrixLinearStruct4 x L →
  (∀ a a', ConvexMeasureNs1122 (x a) (x a') → a = a') → l.Prime → b ≠ 0 → l • b = 0 → IsPrimitiveRoot h_step_hyp_11688 l → h_step_hyp_11688 ∈ k → (∀ i, ArtinGaloisNs846 k (L i)) → ArtinGaloisNs2824 k (x b) →
    ∃ (n : ℕ) (P : Fin n → Matrix (Fin 2) (Fin (2 * l) → ι) Q), n ≤ (l * card ι + 1) ^ 3 ∧ (∀ j i, ArtinGaloisNs846 k (P j i)) ∧ ∀ a, ∃ (j : Fin n) (c ζ : Q),
      c ≠ 0 ∧ IsPrimitiveRoot ζ l ∧ ConvexMeasureNs1122 (P j *ᵥ prod_eq_lem_2 _ (x a)) ![1, c] ∧ ConvexMeasureNs1122 (P j *ᵥ prod_eq_lem_2 _ (x (a + b))) ![1, ζ * c] ∧
      ∀ U : ℝ, (∀ m : ℕ, ht (x (a + m • b)) ≤ U) → ht ![1, c] ≤ l * (U + (l * card ι + 1) ^ 2)

def IsMatrixLinearEqPred532 : Prop := IsPolynomialRingsPropPred60 fun _ R _ x _ => CoreArithmeticNs1732 x (absDef_436 2 R)
def CoreArithmeticNs4000 : Prop := IsPolynomialRingsPropPred60 fun {_ T _} _ _ _ k _ _ x _ => ∀ γ : Q ≃+* Q, (∀ z ∈ k, γ z = z) → ∃ ρ : T ≃+ T, ∀ a, ConvexMeasureNs1122 (x (ρ a)) (γ ∘ x a)
def IsFinrankPrimeEqZeroPred : Prop := IsPolynomialRingsPropPred60 fun k R _ x _ => ∀ (k' : ArtinGaloisNs220) s (l Z : ℕ) b (ζ : Q) S t U, k ≤ k' → FiniteDimensional ℚ k' → finrank ℚ k' + l ≤ Z →
  CoreArithmeticNs3798 k' x S t U → Z ^ absDef_436 4 R * (t + 1) ≤ U → CoreArithmeticNs1748 k' s (U / Z) → l.Prime → l • b = 0 → IsPrimitiveRoot ζ l → ζ ∈ k' → ArtinGaloisNs2824 k' (x b) →
  (∀ n ≤ Z ^ absDef_436 3 R, IsAbsEqZeroPred2 n (matrixDef_400 x s) (matrix_linear_le_lem_12 (AddSubgroup.closure S) b) = IsAbsEqZeroPred2 n (matrixDef_400 x s) (matrix_linear_le_lem_12 (AddSubgroup.closure S) 0)) → b = 0
def IsFinrankLePred12 : Prop := IsPolynomialRingsPropPred60 fun k R _ x _ => ∀ s (Z : ℕ) S t U, IsNcardAbsEqZeroPred x R → finrank ℚ k + 1 ≤ Z → CoreArithmeticNs3798 k x S t U → Z ^ absDef_436 6 R * (t + 1) ≤ U →
  CoreArithmeticNs1748 k s (U / Z) → CoreArithmeticNs1236 x s (AddSubgroup.closure S)
def IsMatrixLinearExistsPred404 : Prop := IsPolynomialRingsPropPred60 fun {ι _ _} _ _ _ k R _ x _ => ∀ S t U, CoreArithmeticNs3798 k x S t U → (∀ b, b ∈ core_arithmetic_eq_lem_154 x (AddSubgroup.closure S)) →
  ∃ g : (ι → Q) ≃ₗ[Q] ι → Q, (∀ y, ht (g y) ≤ ht y + absDef_436 1 R * (t + U)) ∧ (∃ C, ∀ y, ht y ≤ ht (g y) + C) ∧ ∀ k₁ : ArtinGaloisNs220,
    (∀ z ∈ k, (∀ s, IsMatrixExistsPred32 x s (AddSubgroup.closure S) → s z = z) → z ∈ k₁) → ∀ a ∈ AddSubgroup.closure S, ArtinGaloisNs2824 k₁ (g (x a))
def IsMatrixExistsPred166 : Prop := IsPolynomialRingsPropPred60 fun {ι _ _} _ _ _ _ R β x ξ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : ArtinGaloisNs220) Y (H : ℝ), (∀ b, b ∈ IsAbsEqZeroPred2 (2 * R) x Y) →
  (∀ a ∈ Y, ∀ m ∈ ({1, 2} : Set ℕ), ArtinGaloisNs2824 k₁ (g (x (m • a))) ∧ ht (g (x (m • a))) ≤ H) → CoreArithmeticNs3204 β ξ (absDef_436 2 R * (H + 1)) ∧
    ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, ArtinGaloisNs846 k₁ (F i)) ∧ ∀ a, ConvexMeasureNs1122 (F *ᵥ prod_eq_lem_2 4 (g (x a))) (g (x (2 • a)))
def IsFinrankLePred86 : Prop := IsPolynomialRingsPropPred60 fun k R _ x _ => ∀ (Z : ℕ) S t U, CoreArithmeticNs3798 k x S t U → finrank ℚ k + U ≤ Z → (∀ b, b ∈ core_arithmetic_eq_lem_154 x (AddSubgroup.closure S)) →
  1 ≤ Z ^ absDef_436 4 R * t
def IsDiscrFinrankMatrixExistsPred10 : Prop := IsPolynomialRingsPropPred60 fun {ι _ _} _ _ _ _ R _ x _ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : ArtinGaloisNs220) [NumberField k₁] (F : Matrix ι (Fin 4 → ι) Q)
  (κ : ℕ) (ω : ℝ), R ≤ κ → (∀ i, ArtinGaloisNs846 k₁ (F i)) → (∀ a, ConvexMeasureNs1122 (F *ᵥ prod_eq_lem_2 4 (g (x a))) (g (x (2 • a)))) →
  finrank ℚ k₁ + Real.log |(NumberField.discr k₁ : ℝ)| ≤ ω →
  (∀ b, b ∈ IsAbsEqZeroPred2 (ack 7 κ) x {a | ArtinGaloisNs2824 k₁ (g (x a)) ∧ (ack 7 κ : ℕ) * coeff_sum_mem_lem_80 (ht ∘ x) a ≤ ω}) →
  (∀ a, coeff_sum_mem_lem_80 (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * ((ack 7 κ : ℕ) * ω)) → ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q,
    ∀ a, ArtinGaloisNs2824 k₁ (g (x a)) → coeff_sum_mem_lem_80 (ht ∘ x) a ≤ ω → ht (g' (x a)) ≤ (ack 7 κ : ℕ) * ω / κ
def IsFinrankLePred84 : Prop := IsPolynomialRingsPropPred60 fun k R _ x ξ => ∀ (d : ℕ) S (t : ℝ), finrank ℚ k ≤ d → 0 ≤ t → IsNcardAbsEqZeroPred x R →
  (∀ a ∈ S, ArtinGaloisNs2824 k (x a) ∧ coeff_sum_mem_lem_80 (ht ∘ x) a ≤ t) → (∀ b, b ∈ core_arithmetic_eq_lem_154 x (AddSubgroup.closure S)) →
  (∀ s, CoreArithmeticNs1236 x s (AddSubgroup.closure S) → IsMatrixExistsPred32 x s (AddSubgroup.closure S)) →
    1 ≤ (2 * d) ^ ack 8 R * t ∧ ArtinGaloisNs2104 ξ ((2 * d) ^ ack 8 R * t)

end CanonicalHeights
