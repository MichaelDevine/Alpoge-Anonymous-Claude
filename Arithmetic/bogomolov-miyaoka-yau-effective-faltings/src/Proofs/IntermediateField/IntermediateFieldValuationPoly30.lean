import Proofs.Valuation.ValuationMatrixDet4
import Proofs.NumberField.NumberFieldPlaceFinrank28
import Proofs.IntermediateField.IntermediateFieldValuationDerivation37
import Proofs.IntermediateField.IntermediateFieldValuationRingHom2

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Filter Module AuxNs6291 IntermediateField AuxNs5946
open scoped NNReal Classical Pointwise

set_option linter.unusedVariables false

def matrixDef_15 (p : ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (_ : k → ℝ) (_ : Matrix (Fin r) J k), (J → ℝ) → Prop) :
    Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ),
  IsNonarchimedean v → (∀ j, ∃ c, ω j = v c) → p k J r v A ω

def AuxNs5479 : Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (A : Matrix (Fin r) J k),
  (LinearIndependent k A ↔ ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0) ∧
  ∀ (v : AbsoluteValue k ℝ) (ω : J → ℝ), (∀ j, 0 ≤ ω j) →
    (∀ g : Matrix (Fin r) (Fin r) k, detISupProdDef v (g * A) ω = v g.det * detISupProdDef v A ω) ∧
    (∀ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ detISupProdDef v A ω) ∧ 1 ≤ auxDef_245 v A ω ∧
    ((∃ σ : Fin r → J, detISupProdDef v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ detISupProdDef v A ω = 0) ∧
    (LinearIndependent k A → (∀ j, 0 < ω j) → 0 < detISupProdDef v A ω)

def auxDef_3405 : Prop := matrixDef_15 fun k J _ _ r v A ω => (0 < detISupProdDef v A ω → ∀ a,
  (⨆ i, v (a i)) ≤ auxDef_245 v A ω * aux_sym_2804 v A ω a ∧ aux_sym_2804 v A ω a ≤ auxDef_245 v A ω * ⨆ i, v (a i)) ∧
  ((∀ a, aux_sym_2804 v A ω a = ⨆ i, v (a i)) → detISupProdDef v A ω = 1 ∧ auxDef_245 v A ω = 1)

def sumDef_73 : Prop := matrixDef_15 fun k J _ _ r v A ω => (∃ c, detISupProdDef v A ω = v c) ∧ (0 < detISupProdDef v A ω → ∀ p (t : ℝ), 0 ≤ t →
  ((∀ a, aux_sym_2804 v A ω a ≤ 1 → v (∑ i, a i * p i) ≤ t) ↔ aux_sym_10587 v A ω p ≤ t))

def Span : Prop := matrixDef_15 fun k J _ _ r v A _ => 0 < detISupProdDef v A 1 → ∀ y, (∃ c : J → k, (∀ j, v (c j) ≤ 1) ∧
  y = A.mulVec c) ↔ ∀ (σ : Fin r → J) i, v ((A.submatrix id σ).updateCol i y).det ≤ detISupProdDef v A 1

section

variable {K : Type} [Field K] (A : Subfield K)

structure MatrixDetEventuallyStruct : Prop where
  congr : ∀ f g, aux_sym_9507 A f → (∀ᶠ τ in gen K, f τ = g τ) → aux_sym_9507 A g
  atom : ∀ a ∈ A, aux_sym_9507 A fun τ => τ.φ a
  nat : ∀ n : ℕ, aux_sym_9507 A fun _ => n
  add : ∀ f g, aux_sym_9507 A f → aux_sym_9507 A g → aux_sym_9507 A fun τ => f τ + g τ
  sub : ∀ f g, aux_sym_9507 A f → aux_sym_9507 A g → aux_sym_9507 A fun τ => f τ - g τ
  mul : ∀ f g, aux_sym_9507 A f → aux_sym_9507 A g → aux_sym_9507 A fun τ => f τ * g τ
  div : ∀ f g, aux_sym_9507 A f → aux_sym_9507 A g → aux_sym_9507 A fun τ => f τ / g τ
  det : ∀ (r : ℕ) (M : ∀ τ : AuxNs147 K, Matrix (Fin r) (Fin r) τ.k), (∀ i j, aux_sym_9507 A fun τ => M τ i j) →
    aux_sym_9507 A fun τ => (M τ).det

structure EventuallyFinsetIInfStruct : Prop where
  congr : ∀ f g, aux_sym_87 A f → (∀ᶠ τ in gen K, f τ = g τ) → aux_sym_87 A g
  atom : ∀ f, aux_sym_9507 A f → aux_sym_87 A fun τ => τ.v (f τ)
  zero : aux_sym_87 A fun _ => 0
  one : aux_sym_87 A fun _ => 1
  mul : ∀ f g, aux_sym_87 A f → aux_sym_87 A g → aux_sym_87 A fun τ => f τ * g τ
  inv : ∀ f, aux_sym_87 A f → aux_sym_87 A fun τ => (f τ)⁻¹
  pow : ∀ f (n : ℕ), aux_sym_87 A f → aux_sym_87 A fun τ => f τ ^ n
  max : ∀ f g, aux_sym_87 A f → aux_sym_87 A g → aux_sym_87 A fun τ => max (f τ) (g τ)
  min : ∀ f g, aux_sym_87 A f → aux_sym_87 A g → aux_sym_87 A fun τ => min (f τ) (g τ)
  prod : ∀ (ι : Type) (s : Finset ι) (f : ι → AuxNs147 K → ℝ), (∀ i ∈ s, aux_sym_87 A (f i)) → aux_sym_87 A fun τ => ∏ i ∈ s, f i τ
  sup : ∀ (ι : Type) [Finite ι] (f : ι → AuxNs147 K → ℝ), (∀ i, aux_sym_87 A (f i)) → aux_sym_87 A fun τ => ⨆ i, f i τ
  inf : ∀ (ι : Type) [Finite ι] (f : ι → AuxNs147 K → ℝ), (∀ i, aux_sym_87 A (f i)) → aux_sym_87 A fun τ => ⨅ i, f i τ

structure EventuallyLogIInfStruct : Prop where
  congr : ∀ f g, AuxNs3956 A f → (∀ᶠ τ in gen K, f τ = g τ) → AuxNs3956 A g
  log : ∀ f, aux_sym_87 A f → AuxNs3956 A fun τ => Real.log (f τ)
  zero : AuxNs3956 A fun _ => 0
  add : ∀ f g, AuxNs3956 A f → AuxNs3956 A g → AuxNs3956 A fun τ => f τ + g τ
  neg : ∀ f, AuxNs3956 A f → AuxNs3956 A fun τ => -f τ
  int : ∀ f (n : ℤ), AuxNs3956 A f → AuxNs3956 A fun τ => n * f τ
  max : ∀ f g, AuxNs3956 A f → AuxNs3956 A g → AuxNs3956 A fun τ => max (f τ) (g τ)
  min : ∀ f g, AuxNs3956 A f → AuxNs3956 A g → AuxNs3956 A fun τ => min (f τ) (g τ)
  inf : ∀ (ι : Type) [Finite ι] (f : ι → AuxNs147 K → ℝ), (∀ i, AuxNs3956 A (f i)) → AuxNs3956 A fun τ => ⨅ i, f i τ

end

def aux_decl_1014 : Prop := ∀ (K : Type) [Field K] (A : Subfield K), MatrixDetEventuallyStruct A

def eventuallyFinsetDef : Prop := ∀ (K : Type) [Field K] (S T : Finset K), (∀ τ : AuxNs147 K, 0 ≤ τ.aux_decl_213 S ∧
  τ.aux_decl_213 (S ∪ T) = max (τ.aux_decl_213 S) (τ.aux_decl_213 T) ∧ (∀ a ∈ S, τ.v (τ.φ a) ≤ τ.aux_decl_213 S) ∧ (∀ a, τ.aux_decl_213 {a} = τ.v (τ.φ a)) ∧
    (S.Nonempty → ∃ a ∈ S, τ.aux_decl_213 S = τ.v (τ.φ a))) ∧
  ∀ᶠ τ in gen K, τ.aux_decl_213 (S * T) = τ.aux_decl_213 S * τ.aux_decl_213 T ∧ (0 < τ.aux_decl_213 S ↔ ∃ a ∈ S, a ≠ 0)

def aux_decl_504 : Prop := ∀ (K : Type) [Field K] (A : Subfield K), EventuallyFinsetIInfStruct A
def aux_decl_838 : Prop := ∀ (K : Type) [Field K] (A : Subfield K), EventuallyLogIInfStruct A

def matrixDef_182 : Prop := ∀ (K J : Type) [Field K] [Fintype J] (A : Subfield K) (r : ℕ)
  (M : ∀ τ : AuxNs147 K, Matrix (Fin r) J τ.k) (ω : AuxNs147 K → J → ℝ), (∀ i j, aux_sym_9507 A fun τ => M τ i j) →
  (∀ j, aux_sym_87 A fun τ => ω τ j) → aux_sym_87 A (fun τ => detISupProdDef τ.v (M τ) (ω τ)) ∧ aux_sym_87 A (fun τ => auxDef_245 τ.v (M τ) (ω τ)) ∧
    ∀ p : ∀ τ : AuxNs147 K, Fin r → τ.k, (∀ i, aux_sym_9507 A fun τ => p τ i) → aux_sym_87 A fun τ => aux_sym_10587 τ.v (M τ) (ω τ) (p τ)

def AuxNs1014 {K : Type} [Field K] (β : Valuation K ℝ≥0) : Prop := ∀ n : ℕ, n ≠ 0 → β n = 1

def AuxNs188 {K : Type} [Field K] (S T : Finset K) : Prop := ∀ β : Valuation K ℝ≥0, AuxNs1014 β → ∀ s ∈ S, ∃ t ∈ T, β s ≤ β t

def valuationAlgHomNnrealDef_11 : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (v : Valuation K ℝ≥0),
  ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def valuationAlgHomNnrealDef_12 : Prop := ∀ (R M : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field M] [Algebra R M]
  [IsFractionRing R M] (c : M), c ∉ (algebraMap R M).range →
    ∃ β : Valuation M ℝ≥0, (∀ a, β (algebraMap R M a) ≤ 1) ∧ 1 < β c

def Integral : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : Finset K) (y : K),
  (∀ β : Valuation K ℝ≥0, AuxNs1014 β → (∀ a ∈ s, β a ≤ 1) → β y ≤ 1) → IsIntegral (Algebra.adjoin ℚ (s : Set K)) y

def AuxNs203 : Prop := ∀ (K : Type) [Field K] [CharZero K] (s : Finset K) (y : K),
  IsIntegral (Algebra.adjoin ℚ (s : Set K)) y → ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : AuxNs147 K in gen K,
    (∀ a ∈ s, τ.v (τ.φ a) ≤ 1) →
    τ.v M * τ.v (τ.φ y) ≤ L ∧ (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ y) ≤ 1)

def AuxNs303 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T : Finset K), AuxNs188 S T →
  ∃ M L : ℕ, M ≠ 0 ∧ L ≠ 0 ∧ ∀ᶠ τ : AuxNs147 K in gen K, τ.v M * τ.aux_decl_213 S ≤ L * τ.aux_decl_213 T ∧
    (IsNonarchimedean τ.v → τ.v M * τ.aux_decl_213 S ≤ τ.aux_decl_213 T)

def aux_sym_335 : Prop := ∀ (K : Type) [Field K] [CharZero K] (H S : Finset K), 1 ∈ H →
  Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K → ∃ (f : K) (n : ℕ), f ≠ 0 ∧ AuxNs188 ({f} * S) (H ^ n)

def aux_decl_381 {K : Type} (φ : K → aux_sym_7787) (S : Finset K) : ℝ := aux_decl_136 fun a : S => φ a

def filterDef_8 (p : ∀ (I : Type) (_ : Filter I) (K : Type) [Field K] (_ : I → K → aux_sym_7787) (κ : Type) [Finite κ],
    (κ → K) → Prop) : Prop := ∀ (I : Type) (U : Filter I) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (φ : I → K → aux_sym_7787) (κ : Type) [Finite κ] (a : κ → K), AuxNs5148 U (B := fun _ => aux_sym_7787) φ →
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K → p I U K φ κ a

def AuxNs1028 : Prop := filterDef_8 fun I U K _ φ κ _ a => (∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  (∀ᶠ i in U, 0 ≤ aux_decl_381 (φ i) S ∧ aux_decl_381 (φ i) (S * T) = aux_decl_381 (φ i) S + aux_decl_381 (φ i) T) ∧
    (AuxNs188 S T → ∃ C, ∀ᶠ i in U, aux_decl_381 (φ i) S ≤ aux_decl_381 (φ i) T + C)) ∧ (∀ f i, aux_decl_381 (φ i) {f} = 0) ∧
  ∀ (ι : Type) [Fintype ι] (c : ι → K), ∀ᶠ i in U, aux_decl_381 (φ i) (insert 1 (Finset.univ.image c)) = ht fun j => φ i (c j)

def auxDef_8351 : Prop := filterDef_8 fun I U K _ φ κ _ a => ∀ (ι : Type) [Finite ι] (c : ι → K),
  ∃ C, ∀ᶠ i in U, ht (fun j => φ i (c j)) ≤ C * (ht (fun t => φ i (a t)) + 1)

def auxDef_5085 : Prop := ∀ (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ i : K →+* Ω, (∀ A f, AuxNs3956 A f → AuxNs46 fun b : aux_sym_3292 L t => f ⟨Ω, i, aux_sym_7835 b.1⟩) ∧ ∀ (S : Finset K), ∀ s ∈ S, s ≠ 0 →
    AuxNs46 (fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S)) ∧
      aux_sym_181 (fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S)) = AuxNs727.ht L t i ({s⁻¹} * S)

def auxDef_208 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T H : Finset K) (m : ℕ), 1 ∈ H →
  (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) → Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ i : K →+* Ω,
    aux_sym_181 (fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ T)) ≤
      aux_sym_181 fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S)) →
  ∃ (f : K) (n : ℕ), f ≠ 0 ∧ AuxNs188 ({f} * T ^ (m * n + 1)) (S ^ (m * n) * H ^ n)

def finrankEventuallyLogDef : Prop := filterDef_8 fun I U K _ φ κ _ a => ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  ∀ f : AuxNs147 K → ℝ, (∀ᶠ τ in gen K, f τ = Real.log (τ.aux_decl_213 S) - Real.log (τ.aux_decl_213 T)) → ∀ᶠ i in U,
    AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ T' : Ext E, (∀ c ∈ S ∪ T, AuxStruct101 E (φ i c)) →
      (Function.support fun v => f ⟨aux_sym_7787, φ i, T'.fin v⟩).Finite ∧
        T'.aux_sym_134 (fun v => f ⟨aux_sym_7787, φ i, v⟩) = finrank ℚ E * (aux_decl_381 (φ i) S - aux_decl_381 (φ i) T)

def AuxNs228 : Prop := filterDef_8 fun I U K _ φ κ _ a => ∀ A f, AuxNs3956 A f →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ i : K →+* Ω,
    0 ≤ aux_sym_181 fun b : aux_sym_3292 L t => f ⟨Ω, i, aux_sym_7835 b.1⟩) → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
  ∀ᶠ i in U, AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, AuxStruct101 E (φ i c)) →
    (Function.support fun v => f ⟨aux_sym_7787, φ i, T.fin v⟩).Finite ∧
      -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.aux_sym_134 fun v => f ⟨aux_sym_7787, φ i, v⟩

def polyFinrankLogDef : Prop := AuxNs9.numberFieldDef_25 fun F _ _ _ => ∀ (c : aux_sym_7787) (p : Polynomial F), p ≠ 0 → Polynomial.aeval c p = 0 →
  ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ p.natDegree * finrank ℚ F * ht ![c] ∧
    ∀ v : AbsoluteValue aux_sym_7787 ℝ, IsNonarchimedean v → v M * v c ≤ 1

def auxDef_132 : Prop := filterDef_8 fun I U K _ φ κ _ a => ∀ A f, aux_sym_87 A f → ∃ C : ℝ, ∀ᶠ i in U,
  AuxNs9.numberFieldDef_25 fun F _ _ _ => (∀ t, AuxStruct101 F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
    Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧
      ∀ v : AbsoluteValue aux_sym_7787 ℝ, IsNonarchimedean v → v M * f ⟨aux_sym_7787, φ i, v⟩ ≤ 1

def auxDef_4262 : Prop := AuxNs5479
def auxDef_1753 : Prop := AuxNs5479 → auxDef_3405
def auxDef_1920 : Prop := AuxNs5479 → sumDef_73
def auxDef_8127 : Prop := AuxNs5479 → Span
def auxDef_12224 : Prop := aux_decl_1014
def auxDef_7568 : Prop := eventuallyFinsetDef
def auxDef_5689 : Prop := eventuallyFinsetDef → aux_decl_504
def auxDef_7290 : Prop := eventuallyFinsetDef → aux_decl_504 → aux_decl_838
def auxDef_9716 : Prop := aux_decl_1014 → aux_decl_504 → matrixDef_182
def auxDef_9052 : Prop := AuxNs6813.valuationAlgHomNnrealDef_20 → Val.valuationAlgHomNnrealDef_24 → Val.valuationNnrealDef_22 → valuationAlgHomNnrealDef_11
def auxDef_14046 : Prop := valuationAlgHomNnrealDef_12
def auxDef_14075 : Prop := valuationAlgHomNnrealDef_11 → valuationAlgHomNnrealDef_12 → Integral
def auxDef_12963 : Prop := AuxNs203
def auxDef_10767 : Prop := eventuallyFinsetDef → Integral → AuxNs203 → AuxNs303
def auxDef_1979 : Prop := aux_sym_335
def auxDef_13412 : Prop := AuxNs9.AuxNs1230 → eventuallyFinsetDef → AuxNs303 → AuxNs1028
def auxDef_1221 : Prop := AuxNs9.AuxNs1230 → aux_sym_335 → AuxNs1028 → auxDef_8351
def auxDef_6448 : Prop := ValuationNormNnrealStruct → eventuallyFinsetDef → auxDef_5085
def auxDef_2929 : Prop := ValuationNormNnrealStruct → AuxNs727.Dual → eventuallyFinsetDef → auxDef_5085 → auxDef_208
def auxDef_5242 : Prop := AuxNs9.AuxNs1230 → finrankEventuallyLogDef
def auxDef_4231 : Prop := ValuationNormNnrealStruct → AuxNs1028 → auxDef_5085 → auxDef_208 → finrankEventuallyLogDef → AuxNs228
def auxDef_5945 : Prop := AuxNs9.AuxNs1230 → polyFinrankLogDef
def AuxNs2592 : Prop := AuxNs9.AuxNs1230 → eventuallyFinsetDef → auxDef_8351 → polyFinrankLogDef → auxDef_132

structure AuxNs263 : Prop where
  aux_sym_6674 : AuxNs5479
  aux_sym_3781 : auxDef_3405
  fld_2268 : sumDef_73
  span : Span
  alg : aux_decl_1014
  mon : aux_decl_504
  trop : aux_decl_838
  mat : matrixDef_182
  aux_sym_7231 : auxDef_8351
  aux_sym_5298 : auxDef_5085
  totals : finrankEventuallyLogDef
  transfer : AuxNs228
  clear : auxDef_132

end aux_sym_5167.AuxNs6225.aux_sym_170
