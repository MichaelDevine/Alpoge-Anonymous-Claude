import Proofs.CoreArithmetic.LinearRecurrenceNs8MatIntegralExists
import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2
import Proofs.ArtinGalois.ValMatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisNs214Size

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Filter Module CoreArithmeticNs3662 IntermediateField DynamicalSetting
open scoped NNReal Classical Pointwise

set_option linter.unusedVariables false

def IsMatrixPropPred2 (p : ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (_ : k → ℝ) (_ : Matrix (Fin r) J k), (J → ℝ) → Prop) :
    Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ),
  IsNonarchimedean v → (∀ j, ∃ c, ω j = v c) → p k J r v A ω

def ConvexMeasureNs1754 : Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (A : Matrix (Fin r) J k),
  (LinearIndependent k A ↔ ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0) ∧
  ∀ (v : AbsoluteValue k ℝ) (ω : J → ℝ), (∀ j, 0 ≤ ω j) →
    (∀ g : Matrix (Fin r) (Fin r) k, detProdDef v (g * A) ω = v g.det * detProdDef v A ω) ∧
    (∀ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ detProdDef v A ω) ∧ 1 ≤ coreArithmeticDef_98 v A ω ∧
    ((∃ σ : Fin r → J, detProdDef v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ detProdDef v A ω = 0) ∧
    (LinearIndependent k A → (∀ j, 0 < ω j) → 0 < detProdDef v A ω)

def IsFinrankCoeffValExistsPred : Prop := IsMatrixPropPred2 fun k J _ _ r v A ω => (0 < detProdDef v A ω → ∀ a,
  (⨆ i, v (a i)) ≤ coreArithmeticDef_98 v A ω * norm_integral_eq_of_measurable_lem v A ω a ∧ norm_integral_eq_of_measurable_lem v A ω a ≤ coreArithmeticDef_98 v A ω * ⨆ i, v (a i)) ∧
  ((∀ a, norm_integral_eq_of_measurable_lem v A ω a = ⨆ i, v (a i)) → detProdDef v A ω = 1 ∧ coreArithmeticDef_98 v A ω = 1)

def IsSumIffPred10 : Prop := IsMatrixPropPred2 fun k J _ _ r v A ω => (∃ c, detProdDef v A ω = v c) ∧ (0 < detProdDef v A ω → ∀ p (t : ℝ), 0 ≤ t →
  ((∀ a, norm_integral_eq_of_measurable_lem v A ω a ≤ 1 → v (∑ i, a i * p i) ≤ t) ↔ val_lt_lem_294 v A ω p ≤ t))

def Span : Prop := IsMatrixPropPred2 fun k J _ _ r v A _ => 0 < detProdDef v A 1 → ∀ y, (∃ c : J → k, (∀ j, v (c j) ≤ 1) ∧
  y = A.mulVec c) ↔ ∀ (σ : Fin r → J) i, v ((A.submatrix id σ).updateCol i y).det ≤ detProdDef v A 1

section

variable {K : Type} [Field K] (A : Subfield K)

structure ArtinGaloisStruct118 : Prop where
  congr : ∀ f g, WittSubspaceNs1056 A f → (∀ᶠ τ in gen K, f τ = g τ) → WittSubspaceNs1056 A g
  atom : ∀ a ∈ A, WittSubspaceNs1056 A fun τ => τ.φ a
  nat : ∀ n : ℕ, WittSubspaceNs1056 A fun _ => n
  add : ∀ f g, WittSubspaceNs1056 A f → WittSubspaceNs1056 A g → WittSubspaceNs1056 A fun τ => f τ + g τ
  sub : ∀ f g, WittSubspaceNs1056 A f → WittSubspaceNs1056 A g → WittSubspaceNs1056 A fun τ => f τ - g τ
  mul : ∀ f g, WittSubspaceNs1056 A f → WittSubspaceNs1056 A g → WittSubspaceNs1056 A fun τ => f τ * g τ
  div : ∀ f g, WittSubspaceNs1056 A f → WittSubspaceNs1056 A g → WittSubspaceNs1056 A fun τ => f τ / g τ
  det : ∀ (r : ℕ) (M : ∀ τ : ConvexMeasureNs42 K, Matrix (Fin r) (Fin r) τ.k), (∀ i j, WittSubspaceNs1056 A fun τ => M τ i j) →
    WittSubspaceNs1056 A fun τ => (M τ).det

structure ArtinGaloisStruct200 : Prop where
  congr : ∀ f g, CombinatoricsGraphNs4 A f → (∀ᶠ τ in gen K, f τ = g τ) → CombinatoricsGraphNs4 A g
  atom : ∀ f, WittSubspaceNs1056 A f → CombinatoricsGraphNs4 A fun τ => τ.v (f τ)
  zero : CombinatoricsGraphNs4 A fun _ => 0
  one : CombinatoricsGraphNs4 A fun _ => 1
  mul : ∀ f g, CombinatoricsGraphNs4 A f → CombinatoricsGraphNs4 A g → CombinatoricsGraphNs4 A fun τ => f τ * g τ
  inv : ∀ f, CombinatoricsGraphNs4 A f → CombinatoricsGraphNs4 A fun τ => (f τ)⁻¹
  pow : ∀ f (n : ℕ), CombinatoricsGraphNs4 A f → CombinatoricsGraphNs4 A fun τ => f τ ^ n
  max : ∀ f g, CombinatoricsGraphNs4 A f → CombinatoricsGraphNs4 A g → CombinatoricsGraphNs4 A fun τ => max (f τ) (g τ)
  min : ∀ f g, CombinatoricsGraphNs4 A f → CombinatoricsGraphNs4 A g → CombinatoricsGraphNs4 A fun τ => min (f τ) (g τ)
  prod : ∀ (ι : Type) (s : Finset ι) (f : ι → ConvexMeasureNs42 K → ℝ), (∀ i ∈ s, CombinatoricsGraphNs4 A (f i)) → CombinatoricsGraphNs4 A fun τ => ∏ i ∈ s, f i τ
  sup : ∀ (ι : Type) [Finite ι] (f : ι → ConvexMeasureNs42 K → ℝ), (∀ i, CombinatoricsGraphNs4 A (f i)) → CombinatoricsGraphNs4 A fun τ => ⨆ i, f i τ
  inf : ∀ (ι : Type) [Finite ι] (f : ι → ConvexMeasureNs42 K → ℝ), (∀ i, CombinatoricsGraphNs4 A (f i)) → CombinatoricsGraphNs4 A fun τ => ⨅ i, f i τ

structure LogStruct34 : Prop where
  congr : ∀ f g, MatrixLinearRingNs2 A f → (∀ᶠ τ in gen K, f τ = g τ) → MatrixLinearRingNs2 A g
  log : ∀ f, CombinatoricsGraphNs4 A f → MatrixLinearRingNs2 A fun τ => Real.log (f τ)
  zero : MatrixLinearRingNs2 A fun _ => 0
  add : ∀ f g, MatrixLinearRingNs2 A f → MatrixLinearRingNs2 A g → MatrixLinearRingNs2 A fun τ => f τ + g τ
  neg : ∀ f, MatrixLinearRingNs2 A f → MatrixLinearRingNs2 A fun τ => -f τ
  int : ∀ f (n : ℤ), MatrixLinearRingNs2 A f → MatrixLinearRingNs2 A fun τ => n * f τ
  max : ∀ f g, MatrixLinearRingNs2 A f → MatrixLinearRingNs2 A g → MatrixLinearRingNs2 A fun τ => max (f τ) (g τ)
  min : ∀ f g, MatrixLinearRingNs2 A f → MatrixLinearRingNs2 A g → MatrixLinearRingNs2 A fun τ => min (f τ) (g τ)
  inf : ∀ (ι : Type) [Finite ι] (f : ι → ConvexMeasureNs42 K → ℝ), (∀ i, MatrixLinearRingNs2 A (f i)) → MatrixLinearRingNs2 A fun τ => ⨅ i, f i τ

end

def ArtinGaloisStruct668 : Prop := ∀ (K : Type) [Field K] (A : Subfield K), ArtinGaloisStruct118 A

def ArtinGaloisStruct424 : Prop := ∀ (K : Type) [Field K] (S T : Finset K), (∀ τ : ConvexMeasureNs42 K, 0 ≤ τ.abs_eq_lem_14 S ∧
  τ.abs_eq_lem_14 (S ∪ T) = max (τ.abs_eq_lem_14 S) (τ.abs_eq_lem_14 T) ∧ (∀ a ∈ S, τ.v (τ.φ a) ≤ τ.abs_eq_lem_14 S) ∧ (∀ a, τ.abs_eq_lem_14 {a} = τ.v (τ.φ a)) ∧
    (S.Nonempty → ∃ a ∈ S, τ.abs_eq_lem_14 S = τ.v (τ.φ a))) ∧
  ∀ᶠ τ in gen K, τ.abs_eq_lem_14 (S * T) = τ.abs_eq_lem_14 S * τ.abs_eq_lem_14 T ∧ (0 < τ.abs_eq_lem_14 S ↔ ∃ a ∈ S, a ≠ 0)

def ArtinGaloisStruct62 : Prop := ∀ (K : Type) [Field K] (A : Subfield K), ArtinGaloisStruct200 A
def LogStruct36 : Prop := ∀ (K : Type) [Field K] (A : Subfield K), LogStruct34 A

def MatrixStruct60 : Prop := ∀ (K J : Type) [Field K] [Fintype J] (A : Subfield K) (r : ℕ)
  (M : ∀ τ : ConvexMeasureNs42 K, Matrix (Fin r) J τ.k) (ω : ConvexMeasureNs42 K → J → ℝ), (∀ i j, WittSubspaceNs1056 A fun τ => M τ i j) →
  (∀ j, CombinatoricsGraphNs4 A fun τ => ω τ j) → CombinatoricsGraphNs4 A (fun τ => detProdDef τ.v (M τ) (ω τ)) ∧ CombinatoricsGraphNs4 A (fun τ => coreArithmeticDef_98 τ.v (M τ) (ω τ)) ∧
    ∀ p : ∀ τ : ConvexMeasureNs42 K, Fin r → τ.k, (∀ i, WittSubspaceNs1056 A fun τ => p τ i) → CombinatoricsGraphNs4 A fun τ => val_lt_lem_294 τ.v (M τ) (ω τ) (p τ)

def ArtinGaloisNs356 {K : Type} [Field K] (β : Valuation K ℝ≥0) : Prop := ∀ n : ℕ, n ≠ 0 → β n = 1

def CombinatoricsGraphNs12 {K : Type} [Field K] (S T : Finset K) : Prop := ∀ β : Valuation K ℝ≥0, ArtinGaloisNs356 β → ∀ s ∈ S, ∃ t ∈ T, β s ≤ β t

def ArtinGaloisStruct236 : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (v : Valuation K ℝ≥0),
  ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def ArtinGaloisStruct342 : Prop := ∀ (R M : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field M] [Algebra R M]
  [IsFractionRing R M] (c : M), c ∉ (algebraMap R M).range →
    ∃ β : Valuation M ℝ≥0, (∀ a, β (algebraMap R M a) ≤ 1) ∧ 1 < β c

def Integral : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : Finset K) (y : K),
  (∀ β : Valuation K ℝ≥0, ArtinGaloisNs356 β → (∀ a ∈ s, β a ≤ 1) → β y ≤ 1) → IsIntegral (Algebra.adjoin ℚ (s : Set K)) y

def ConvexMeasureNs48 : Prop := ∀ (K : Type) [Field K] [CharZero K] (s : Finset K) (y : K),
  IsIntegral (Algebra.adjoin ℚ (s : Set K)) y → ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : ConvexMeasureNs42 K in gen K,
    (∀ a ∈ s, τ.v (τ.φ a) ≤ 1) →
    τ.v M * τ.v (τ.φ y) ≤ L ∧ (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ y) ≤ 1)

def CoreArithmeticNs152 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T : Finset K), CombinatoricsGraphNs12 S T →
  ∃ M L : ℕ, M ≠ 0 ∧ L ≠ 0 ∧ ∀ᶠ τ : ConvexMeasureNs42 K in gen K, τ.v M * τ.abs_eq_lem_14 S ≤ L * τ.abs_eq_lem_14 T ∧
    (IsNonarchimedean τ.v → τ.v M * τ.abs_eq_lem_14 S ≤ τ.abs_eq_lem_14 T)

def Algebraic2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (H S : Finset K), 1 ∈ H →
  Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K → ∃ (f : K) (n : ℕ), f ≠ 0 ∧ CombinatoricsGraphNs12 ({f} * S) (H ^ n)

def mvpoly_poly_lin_indep_le_lem {K : Type} (φ : K → ArtinGaloisStruct462) (S : Finset K) : ℝ := height_2 fun a : S => φ a

def IsArtinGaloisPropPred128 (p : ∀ (I : Type) (_ : Filter I) (K : Type) [Field K] (_ : I → K → ArtinGaloisStruct462) (κ : Type) [Finite κ],
    (κ → K) → Prop) : Prop := ∀ (I : Type) (U : Filter I) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (φ : I → K → ArtinGaloisStruct462) (κ : Type) [Finite κ] (a : κ → K), TensorLiouvilleNs154 U (B := fun _ => ArtinGaloisStruct462) φ →
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K → p I U K φ κ a

def Heights : Prop := IsArtinGaloisPropPred128 fun I U K _ φ κ _ a => (∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  (∀ᶠ i in U, 0 ≤ mvpoly_poly_lin_indep_le_lem (φ i) S ∧ mvpoly_poly_lin_indep_le_lem (φ i) (S * T) = mvpoly_poly_lin_indep_le_lem (φ i) S + mvpoly_poly_lin_indep_le_lem (φ i) T) ∧
    (CombinatoricsGraphNs12 S T → ∃ C, ∀ᶠ i in U, mvpoly_poly_lin_indep_le_lem (φ i) S ≤ mvpoly_poly_lin_indep_le_lem (φ i) T + C)) ∧ (∀ f i, mvpoly_poly_lin_indep_le_lem (φ i) {f} = 0) ∧
  ∀ (ι : Type) [Fintype ι] (c : ι → K), ∀ᶠ i in U, mvpoly_poly_lin_indep_le_lem (φ i) (insert 1 (Finset.univ.image c)) = ht fun j => φ i (c j)

def IsArtinGaloisEventuallyPred18 : Prop := IsArtinGaloisPropPred128 fun I U K _ φ κ _ a => ∀ (ι : Type) [Finite ι] (c : ι → K),
  ∃ C, ∀ᶠ i in U, ht (fun j => φ i (c j)) ≤ C * (ht (fun t => φ i (a t)) + 1)

def IsMatrixLinearExistsPred210 : Prop := ∀ (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ i : K →+* Ω, (∀ A f, MatrixLinearRingNs2 A f → ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => f ⟨Ω, i, IsIntegralExistsPred b.1⟩) ∧ ∀ (S : Finset K), ∀ s ∈ S, s ≠ 0 →
    ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S)) ∧
      integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S)) = ArtinGaloisNs214.ht L t i ({s⁻¹} * S)

def IsWeightedHomogPrimeTotDegExistsPred : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T H : Finset K) (m : ℕ), 1 ∈ H →
  (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) → Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ i : K →+* Ω,
    integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ T)) ≤
      integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S)) →
  ∃ (f : K) (n : ℕ), f ≠ 0 ∧ CombinatoricsGraphNs12 ({f} * T ^ (m * n + 1)) (S ^ (m * n) * H ^ n)

def IsFinrankLogSuppEventuallyPred : Prop := IsArtinGaloisPropPred128 fun I U K _ φ κ _ a => ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  ∀ f : ConvexMeasureNs42 K → ℝ, (∀ᶠ τ in gen K, f τ = Real.log (τ.abs_eq_lem_14 S) - Real.log (τ.abs_eq_lem_14 T)) → ∀ᶠ i in U,
    WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ T' : Ext E, (∀ c ∈ S ∪ T, ArtinGaloisNs846 E (φ i c)) →
      (Function.support fun v => f ⟨ArtinGaloisStruct462, φ i, T'.fin v⟩).Finite ∧
        T'.matrix_linear_eq_lem_60 (fun v => f ⟨ArtinGaloisStruct462, φ i, v⟩) = finrank ℚ E * (mvpoly_poly_lin_indep_le_lem (φ i) S - mvpoly_poly_lin_indep_le_lem (φ i) T)

def HeightTransfer : Prop := IsArtinGaloisPropPred128 fun I U K _ φ κ _ a => ∀ A f, MatrixLinearRingNs2 A f →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ i : K →+* Ω,
    0 ≤ integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => f ⟨Ω, i, IsIntegralExistsPred b.1⟩) → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
  ∀ᶠ i in U, WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, ArtinGaloisNs846 E (φ i c)) →
    (Function.support fun v => f ⟨ArtinGaloisStruct462, φ i, T.fin v⟩).Finite ∧
      -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.matrix_linear_eq_lem_60 fun v => f ⟨ArtinGaloisStruct462, φ i, v⟩

def IsPolyFinrankLogExistsPred : Prop := WittSubspaceNs2.FinPlaceStruct2 fun F _ _ _ => ∀ (c : ArtinGaloisStruct462) (p : Polynomial F), p ≠ 0 → Polynomial.aeval c p = 0 →
  ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ p.natDegree * finrank ℚ F * ht ![c] ∧
    ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, IsNonarchimedean v → v M * v c ≤ 1

def IsMvpolyPolyLogHeightExistsPred : Prop := IsArtinGaloisPropPred128 fun I U K _ φ κ _ a => ∀ A f, CombinatoricsGraphNs4 A f → ∃ C : ℝ, ∀ᶠ i in U,
  WittSubspaceNs2.FinPlaceStruct2 fun F _ _ _ => (∀ t, ArtinGaloisNs846 F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
    Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧
      ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, IsNonarchimedean v → v M * f ⟨ArtinGaloisStruct462, φ i, v⟩ ≤ 1

def IsArtinGaloisEqPred684 : Prop := ConvexMeasureNs1754
def IsArtinGaloisEqPred240 : Prop := ConvexMeasureNs1754 → IsFinrankCoeffValExistsPred
def IsArtinGaloisEqPred274 : Prop := ConvexMeasureNs1754 → IsSumIffPred10
def IsPolynomialRingsEqPred952 : Prop := ConvexMeasureNs1754 → Span
def IsArtinGaloisEqPred1930 : Prop := ArtinGaloisStruct668
def IsArtinGaloisEqPred1152 : Prop := ArtinGaloisStruct424
def IsArtinGaloisEqPred914 : Prop := ArtinGaloisStruct424 → ArtinGaloisStruct62
def IsArtinGaloisEqPred1118 : Prop := ArtinGaloisStruct424 → ArtinGaloisStruct62 → LogStruct36
def IsArtinGaloisEqPred1502 : Prop := ArtinGaloisStruct668 → ArtinGaloisStruct62 → MatrixStruct60
def IsArtinGaloisEqPred1390 : Prop := ArtinGaloisNs3152.ArtinGaloisStruct454 → Val.ArtinGaloisStruct530 → Val.ArtinGaloisStruct524 → ArtinGaloisStruct236
def IsArtinGaloisEqPred2218 : Prop := ArtinGaloisStruct342
def IsArtinGaloisEqPred2224 : Prop := ArtinGaloisStruct236 → ArtinGaloisStruct342 → Integral
def IsPolynomialRingsEqPred1532 : Prop := ConvexMeasureNs48
def IsCoreArithmeticEqPred2288 : Prop := ArtinGaloisStruct424 → Integral → ConvexMeasureNs48 → CoreArithmeticNs152
def IsArtinGaloisEqPred292 : Prop := Algebraic2
def IsArtinGaloisEqPred2128 : Prop := WittSubspaceNs2.WittSubspaceNs188 → ArtinGaloisStruct424 → CoreArithmeticNs152 → Heights
def IsArtinGaloisEqPred154 : Prop := WittSubspaceNs2.WittSubspaceNs188 → Algebraic2 → Heights → IsArtinGaloisEventuallyPred18
def IsArtinGaloisEqPred1024 : Prop := DegStruct10 → ArtinGaloisStruct424 → IsMatrixLinearExistsPred210
def IsWittSubspaceEqPred344 : Prop := DegStruct10 → ArtinGaloisNs214.Dual → ArtinGaloisStruct424 → IsMatrixLinearExistsPred210 → IsWeightedHomogPrimeTotDegExistsPred
def IsArtinGaloisEqPred850 : Prop := WittSubspaceNs2.WittSubspaceNs188 → IsFinrankLogSuppEventuallyPred
def IsCoreArithmeticEqPred906 : Prop := DegStruct10 → Heights → IsMatrixLinearExistsPred210 → IsWeightedHomogPrimeTotDegExistsPred → IsFinrankLogSuppEventuallyPred → HeightTransfer
def IsArtinGaloisEqPred964 : Prop := WittSubspaceNs2.WittSubspaceNs188 → IsPolyFinrankLogExistsPred
def PolynomialRingsNs836 : Prop := WittSubspaceNs2.WittSubspaceNs188 → ArtinGaloisStruct424 → IsArtinGaloisEventuallyPred18 → IsPolyFinrankLogExistsPred → IsMvpolyPolyLogHeightExistsPred

structure CoreArithmeticNs134 : Prop where
  polynomial_rings_eq_lem_4394 : ConvexMeasureNs1754
  defect : IsFinrankCoeffValExistsPred
  val_fld_5158 : IsSumIffPred10
  span : Span
  alg : ArtinGaloisStruct668
  mon : ArtinGaloisStruct62
  trop : LogStruct36
  mat : MatrixStruct60
  artinGaloisDef_1076 : IsArtinGaloisEventuallyPred18
  artin_galois_eq_lem_4804 : IsMatrixLinearExistsPred210
  totals : IsFinrankLogSuppEventuallyPred
  transfer : HeightTransfer
  clear : IsMvpolyPolyLogHeightExistsPred

end Arithmetic2.Parshin.LinearRecurrenceNs8
