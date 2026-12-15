import Proofs.ArtinGalois.ParshinMvpolyPolyEq

noncomputable section

namespace Arithmetic2.Parshin.Val

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped NNReal Classical

abbrev matrix_linear_le_lem_4 {k : Type} [Field k] (β : Valuation k ℝ≥0) : k → ℝ := fun a => β a

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def ArtinGaloisNs88 (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (w : Valuation K ℝ≥0) : Prop :=
  ∀ p, (w (aeval x p) : ℝ) = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ

def IsArtinGaloisEqPred242 (X : Frame k K) (φ : K) : Prop := aeval (AdjoinSimple.gen k X.x) (mvpoly_poly_eq_lem_4 X φ) = Algebra.trace k⟮X.x⟯ K φ

def matrixLinearDef_666 (X : Frame k K) (c : k) (η : K) : k := ∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), X.tensor_liouville_le_lem_2 y η

def mvpoly_poly_exists_lem_126 {s : ℕ} (b r : Fin s → k) : k[X] := ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))

structure CoeffStruct26 (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) : Prop where
  coeff : ∀ p j, β ((taylor c p).coeff j) * ρ ^ j ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ
  core_arithmetic_le_of_exp_norm_lem : ∀ p, ∃ j, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j
  zero : ∀ p, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ = 0 ↔ p = 0
  add : ∀ p q, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (p + q) c ρ ≤ max (matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ) (matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) q c ρ)
  mul : ∀ p q, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (p * q) c ρ = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) q c ρ
  const : ∀ a, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (C a) c ρ = β a
  lin : ∀ a, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (Polynomial.X - C a) c ρ = max ρ (β (c - a))
  deriv_sum_eq_of_coeff_lem : ∀ p, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (derivative p) c ρ * ρ ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ

def IsArtinGaloisPropPred94 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ), (Fin s → k) → Prop) :
    Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (X : Frame k K) (s : ℕ) (b : Fin s → k),
  MatrixLinearNs118 X b → p k K X s b

def ArtinGaloisStruct194 : Prop := ∀ (k : Type) [Field k] (v : AbsoluteValue k ℝ), (∀ n : ℕ, v n ≤ 1) →
  ∃ β : Valuation k ℝ≥0, ⇑v = matrix_linear_le_lem_4 β

def ArtinGaloisStruct524 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ), 0 < ρ → CoeffStruct26 β c ρ

def ArtinGaloisStruct530 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (x : K) (c : k),
  (∀ ρ > 0, Transcendental k x → Algebra.IsAlgebraic k⟮x⟯ K → ∃ w, ArtinGaloisNs88 β x c ρ w) ∧
  (IsAlgClosed k → ∀ e ≠ 0, ∀ w, ArtinGaloisNs88 β x c (β e) w ↔ ArtinGaloisNs1820 β w ((x - algebraMap k K c) / algebraMap k K e))

def ArtinGaloisStruct390 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  (w₀ : Valuation K ℝ≥0) (φ : K), ∃ w : Valuation K ℝ≥0, (∀ a, w (algebraMap k K a) = w₀ (algebraMap k K a)) ∧
    ∀ i : ℕ, w₀ (algebraMap k K (Algebra.trace k K (φ ^ i))) ≤ w φ ^ i

def FinrankSumStruct : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k] (φ : K),
  ∃ e : ℕ → k, e 0 = 1 ∧ (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * Algebra.trace k K (φ ^ (j - i))) ∧
    ∑ j ∈ Finset.range (finrank k K + 1), e j • φ ^ (finrank k K - j) = 0

def FinrankStruct152 : Prop := ∀ (k K Γ : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (φ : K) (γ : Γ) (N : ℕ), finrank k K ≤ N → w (N.factorial : K) = 1 →
    (∀ i < finrank k K, w (algebraMap k K (Algebra.trace k K (φ ^ (i + 1)))) ≤ γ ^ (i + 1)) → w φ ≤ γ

def NatDegStruct32 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (X : Frame k K) (φ : K),
  (∀ y : Place k K, y.suppSumProdDef 0 X.x → y.suppSumProdDef 0 φ) → IsArtinGaloisEqPred242 X φ ∧
    ∀ m : ℕ, (∀ y : Place k K, ¬y.suppSumProdDef 0 X.x → y.suppSumProdDef (m * y.nat_deg_exists_lem X.x) φ) → (mvpoly_poly_eq_lem_4 X φ).natDegree ≤ m

def IsSumEqPred48 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ φ, (∀ y : Place k K, y.suppSumProdDef 0 X.x → y.suppSumProdDef 0 φ) →
  ∀ c ∉ Set.range b, (mvpoly_poly_eq_lem_4 X φ).eval c = ∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), y.val φ

def WittSubspaceNs1140 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => Transcendental k X.x ∧ FiniteDimensional k⟮X.x⟯ K ∧ 0 < deg_ne_lem X ∧
  (∀ c, {y : Place k K | y.suppSumProdDef 1 (X.x - algebraMap k K c)}.Finite) ∧ ∀ y : Place k K,
    (¬y.suppSumProdDef 0 X.x → X.K y = -2 ∧ ∀ c, y.nat_deg_exists_lem (X.x - algebraMap k K c) = -1) ∧
    ∀ c, y.suppSumProdDef 1 (X.x - algebraMap k K c) → y.suppSumProdDef 0 X.x ∧ y.val X.x = c ∧ X.K y = y.nat_deg_exists_lem (X.x - algebraMap k K c) - 1 ∧
      (c ∉ Set.range b → X.K y = 0) ∧ ∀ c' ≠ c, y.nat_deg_exists_lem (X.x - algebraMap k K c') = 0

def IsNatDegLePred22 : Prop := IsArtinGaloisPropPred94 fun _ _ _ _ _ X s b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ i : ℕ,
  IsArtinGaloisEqPred242 X ((φ * derivDef_8 X b ^ w) ^ i) ∧ (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i)).natDegree ≤ (s - 2) * w * i

def IsSumEqZeroPred16 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ η ∈ X.R 2 0, ∑ i, matrixLinearDef_666 X (b i) η = 0 ∧ ∀ c ∉ Set.range b,
  ∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), y.val η = ∑ i, matrixLinearDef_666 X (b i) η / (c - b i)

def MatrixLinearNs50 : Prop := IsArtinGaloisPropPred94 fun _ _ _ _ _ X _ b => ∀ η ∈ X.R 2 0, IsArtinGaloisEqPred242 X (η * derivDef_8 X b) ∧
  mvpoly_poly_eq_lem_4 X (η * derivDef_8 X b) = mvpoly_poly_exists_lem_126 b (fun i => matrixLinearDef_666 X (b i) η) ∧
  mvpoly_poly_eq_lem_4 X (η * derivDef_8 X b ^ 2) = mvpoly_poly_exists_lem_126 b (fun i => matrixLinearDef_666 X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
  ∀ u, mvpoly_poly_eq_lem_28 X b u η = ∑ i, u i * matrixLinearDef_666 X (b i) η

def IsSumEqZeroPred10 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ K K), ConvexMeasureNs256 d a →
  a X.x = 0 → ∀ η ∈ X.R 2 0, sumDef_80 X a η = -∑ i, d (b i) * matrixLinearDef_666 X (b i) η

def WittSubspaceNs908 : Prop := IsArtinGaloisPropPred94 fun k _ _ _ _ X _ b => ∀ v : k → ℝ, (∀ a, 0 ≤ v a) → v 0 = 0 →
  (∀ a a', v (a * a') = v a * v a') → ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ a : k,
    (∀ c ρ, 0 ≤ ρ → 0 ≤ subsetLogPrice v X b w φ c ρ ∧ subsetLogPrice v X b w (a • φ) c ρ = v a * subsetLogPrice v X b w φ c ρ) ∧
      0 ≤ mkPlacedTensor v X b w φ ∧ mkPlacedTensor v X b w (a • φ) = v a * mkPlacedTensor v X b w φ

def IsArtinGaloisExistsPred532 : Prop := IsArtinGaloisPropPred94 fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (w : ℕ), ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0,
  ∃ ν, ArtinGaloisNs88 β X.x c ρ ν ∧ subsetLogPrice (matrix_linear_le_lem_4 β) X b w φ c ρ ≤ ν φ * ρ ^ w

def Below : Prop := IsArtinGaloisPropPred94 fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), deg_ne_lem X ≤ N → β (N.factorial : k) = 1 →
  ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0, ∀ ν, ArtinGaloisNs88 β X.x c ρ ν → ν φ * ρ ^ w ≤ subsetLogPrice (matrix_linear_le_lem_4 β) X b w φ c ρ

def InjNatDegValStruct : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (V : ValuationSubring K)
  (x : K) (s m : ℕ) (b : Fin s → k) (i : Fin s) (p : k[X]), (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) →
  Function.Injective b → 2 ≤ s → (∀ c, x ≠ algebraMap k K c) → p.natDegree ≤ (s - 1) * m →
  (∀ j, V.valuation (x - algebraMap k K (b i)) ≤ V.valuation (x - algebraMap k K (b j))) →
  (∀ j ≠ i, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p (b i) (β (b i - b j)) ≤
    (∏ l ∈ Finset.univ.erase i, max (β (b i - b j)) (β (b i - b l)) : ℝ≥0) ^ m) →
      aeval x p / (∏ l ∈ Finset.univ.erase i, (x - algebraMap k K (b l))) ^ m ∈ V

def IsArtinGaloisIffPred28 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ) (V : ValuationSubring K),
  deg_ne_lem X ≤ N → β (N.factorial : k) = 1 → (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) → ∀ φ ∈ X.R w 0, mkPlacedTensor (matrix_linear_le_lem_4 β) X b w φ ≤ 1 →
    ∃ i, φ * (X.x - algebraMap k K (b i)) ^ w ∈ V

def DerivNatDegStruct : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (f : E[X]) (N : ℕ)
  (α α' : E), f ≠ 0 → f.natDegree ≤ N → f.IsRoot α → f.IsRoot α' → α ≠ α' →
    ∃ a, (derivative f).IsRoot a ∧ w (N.factorial : E) * w (α - a) ≤ w (α - α')

def AbelianHeightsNs284 : Prop := ∀ (E : Type) [Field E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (α : E) (R : Multiset E)
  (κ γ : ℝ≥0), (∀ a ∈ R, κ * max (w α) (w a) ≤ w (α - a)) → α ≠ 0 →
  (∀ j, γ * w (D (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) ≤
    w (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) → γ * κ ^ R.card * w (D α) ≤ w α

def NatDegStruct8 : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E)
  (k : Subfield E) (γ : ℝ≥0) (N : ℕ), (∀ a ∈ k, γ * w (D a) ≤ w a) → ∀ α : E, IsIntegral k α →
    (minpoly k α).natDegree ≤ N → γ * w (N.factorial : E) ^ N ^ 2 * w (D α) ≤ w α

def ArtinGaloisNs2378 : Prop := IsArtinGaloisPropPred94 fun k _ _ _ _ X _ _ => ∀ (β : Valuation k ℝ≥0) (N : ℕ), deg_ne_lem X ≤ N → ∀ c, ∀ ρ > 0, ∀ ν,
  ArtinGaloisNs88 β X.x c ρ ν → ∀ u, (β (N.factorial : k) : ℝ) ^ N ^ 2 * ν (X.D u) * ρ ≤ ν u

def SumProdStruct20 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r : Fin s → k) (c : k), ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, r i) * ∏ j, max ρ (β (c - b j)) ≤ ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_exists_lem_126 b r) c ρ

def IsSumLePred12 : Prop := IsArtinGaloisPropPred94 fun k _ _ _ _ X _ b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ c, ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, matrixLinearDef_666 X (b i) η) * ρ ≤ subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 η c ρ ∧
    β (∑ i with β (b i - c) < ρ, matrixLinearDef_666 X (b i) η * (b i - c)) ≤ subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 η c ρ

def InjSumStruct2 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b : Fin s → k), Function.Injective b →
  ∃ p : Fin s → Fin s, (∀ u r : Fin s → k, ∑ i, r i = 0 →
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l) ∧
  ∀ i, p i ≠ i → ∀ l, β (b l - b (p i)) = β (b i - b (p i)) →
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j

def WittSubspaceNs68 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r u : Fin s → k), Function.Injective b →
  ∑ i, r i = 0 → (∀ i j, β (∑ l with β (b l - b i) < β (b i - b j), r l) * β (b i - b j) ≤ 1) →
  (∀ i (ρ : ℝ), β (∑ l with β (b l - b i) < ρ, r l * (b l - b i)) < 1) → (∀ π, β (convex_measure_le_lem_54 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (convex_measure_le_lem_54 b u (i, j) - convex_measure_le_lem_54 b u (i, l)) < 1) → β (∑ i, u i * r i) < 1

def IsSumExistsPred66 : Prop := IsArtinGaloisPropPred94 fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0,
  ∃ Λ : Fin s × Fin s → k, (∀ π, β (Λ π) ≤ mkPlacedTensor (matrix_linear_le_lem_4 β) X b 2 η) ∧ ∀ u, mvpoly_poly_eq_lem_28 X b u η = ∑ π, convex_measure_le_lem_54 b u π * Λ π

def IsAbsLePred132 : Prop := IsArtinGaloisPropPred94 fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ u : Fin s → k,
  (∀ i, {ρ | 0 < ρ ∧ 1 ≤ subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 η (b i) ρ}.Finite) → (∀ π, β (convex_measure_le_lem_54 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (convex_measure_le_lem_54 b u (i, j) - convex_measure_le_lem_54 b u (i, l)) < 1) → β (mvpoly_poly_eq_lem_28 X b u η) < 1

def MatrixDetExpStruct : Prop := ∀ (k : Type) [Field k] (v : k → ℝ) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k) (n : ℕ),
  (∀ a, 0 ≤ v a) → v 1 = 1 → 0 ≤ artin_galois_exists_lem_16 v b u n ∧ ∀ y : ℝ, artin_galois_exists_lem_16 v b u n ≤ y ↔ ∀ q ≤ n,
    ∀ (σ : Fin q → Fin r) (τ : Fin q → Fin s × Fin s), v (Matrix.of fun i j => convex_measure_le_lem_54 b (u (σ i)) (τ j)).det ≤ Real.exp y

def ArtinGaloisStruct490 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (c : Fin s × Fin s → k) (ρ : Fin r → k), (∀ a π, β (convex_measure_le_lem_54 b (u a) π - c π * ρ a) ≤ 1) →
    ∀ n, artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u n ≤ artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1

def IsArtinGaloisEqPred1060 : Prop := ArtinGaloisStruct194
def IsArtinGaloisEqPred164 : Prop := ArtinGaloisStruct524
def IsArtinGaloisEqPred1802 : Prop := ArtinGaloisNs3152.ArtinGaloisStruct454 → ArtinGaloisStruct524 → ArtinGaloisStruct530
def IsArtinGaloisEqPred1582 : Prop := ArtinGaloisNs3152.ArtinGaloisStruct454 → ArtinGaloisStruct390
def IsArtinGaloisEqPred1342 : Prop := FinrankSumStruct
def IsArtinGaloisEqPred2252 : Prop := FinrankSumStruct → FinrankStruct152
def IsArtinGaloisEqPred1150 : Prop := LinearRecurrenceNs64 → NatDegStruct32
def IsMatrixLinearEqPred1848 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs3152.ArtinGaloisStruct266 → WittSubspaceNs1140
def IsArtinGaloisEqPred792 : Prop := LinearRecurrenceNs64 → WittSubspaceNs1140 → NatDegStruct32 → IsSumEqPred48
def IsArtinGaloisEqPred388 : Prop := LinearRecurrenceNs64 → WittSubspaceNs1140 → NatDegStruct32 → IsNatDegLePred22
def IsArtinGaloisEqPred1186 : Prop := LinearRecurrenceNs64 → WittSubspaceNs1140 → IsSumEqZeroPred16
def IsWittSubspaceEqPred480 : Prop := LinearRecurrenceNs64 → WittSubspaceNs1140 → NatDegStruct32 → IsSumEqPred48 → IsSumEqZeroPred16 → MatrixLinearNs50
def IsArtinGaloisEqPred1276 : Prop := LinearRecurrenceNs64 → WittSubspaceNs1140 → IsSumEqZeroPred10
def IsArtinGaloisEqPred1568 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → WittSubspaceNs1140 → MatrixLinearNs50 → IsSumEqZeroPred10 → ArtinGaloisStruct60
def IsCoreArithmeticEqPred642 : Prop := WittSubspaceNs1140 → IsNatDegLePred22 → WittSubspaceNs908
def IsArtinGaloisEqPred2166 : Prop := ArtinGaloisStruct524 → ArtinGaloisStruct530 → ArtinGaloisStruct390 → WittSubspaceNs1140 → IsNatDegLePred22 → IsArtinGaloisExistsPred532
def IsArtinGaloisEqPred2064 : Prop := ArtinGaloisStruct524 → FinrankStruct152 → WittSubspaceNs1140 → IsNatDegLePred22 → Below
def IsArtinGaloisEqPred1424 : Prop := ArtinGaloisStruct524 → InjNatDegValStruct
def IsArtinGaloisEqPred1226 : Prop := ArtinGaloisStruct524 → FinrankStruct152 → WittSubspaceNs1140 → IsNatDegLePred22 → InjNatDegValStruct → IsArtinGaloisIffPred28
def IsArtinGaloisEqPred2048 : Prop := ArtinGaloisStruct524 → DerivNatDegStruct
def IsAbelianHeightsEqPred540 : Prop := ArtinGaloisStruct524 → AbelianHeightsNs284
def IsArtinGaloisEqPred540 : Prop := DerivNatDegStruct → AbelianHeightsNs284 → NatDegStruct8
def IsMvpolyPolyFinrankExistsPred : Prop := LinearRecurrenceNs64 → ArtinGaloisNs3152.ArtinGaloisStruct454 → ArtinGaloisStruct524 → WittSubspaceNs1140 → NatDegStruct8 → ArtinGaloisNs2378
def IsArtinGaloisEqPred124 : Prop := ArtinGaloisStruct524 → SumProdStruct20
def IsArtinGaloisEqPred2208 : Prop := ArtinGaloisStruct524 → WittSubspaceNs1140 → IsSumEqZeroPred16 → MatrixLinearNs50 → SumProdStruct20 → IsSumLePred12
def IsArtinGaloisEqPred1074 : Prop := InjSumStruct2
def IsArtinGaloisEqPred876 : Prop := InjSumStruct2 → WittSubspaceNs68
def IsArtinGaloisEqPred1634 : Prop := IsSumEqZeroPred16 → MatrixLinearNs50 → WittSubspaceNs908 → IsSumLePred12 → InjSumStruct2 → IsSumExistsPred66
def IsArtinGaloisEqPred1576 : Prop := IsSumEqZeroPred16 → MatrixLinearNs50 → IsSumLePred12 → WittSubspaceNs68 → IsAbsLePred132
def IsArtinGaloisEqPred2010 : Prop := MatrixDetExpStruct
def IsArtinGaloisEqPred2112 : Prop := MatrixDetExpStruct → ArtinGaloisStruct490

structure CoreArithmeticNs134 : Prop where
  val_fld_5240 : ArtinGaloisStruct194
  poly : ArtinGaloisStruct524
  matrix_linear_eq_lem_10600 : ArtinGaloisStruct530
  matrix_linear_ne_of_mvpoly_poly_lem : FinrankSumStruct
  val_fld_5538 : ArtinGaloisStruct390
  core_arithmetic_eq_lem_452 : FinrankStruct152
  coeffNatDegSumDef_16 : NatDegStruct32
  val_fld_5476 : IsSumEqPred48
  coreArithmeticDef_992 : WittSubspaceNs1140
  primeDef_30 : IsNatDegLePred22
  val_fld_4132 : IsSumEqZeroPred16
  traceForm : MatrixLinearNs50
  val_fld_3316 : ArtinGaloisStruct60
  IsMvpolyPolySuppLePred16 : WittSubspaceNs908
  val_fld_988 : IsArtinGaloisExistsPred532
  below : Below
  val_fld_5906 : IsArtinGaloisIffPred28
  core_arithmetic_prop_of_prime_lem_8 : ArtinGaloisNs2378
  val_fld_1668 : IsSumExistsPred66
  val_fld_940 : IsAbsLePred132
  pole : MatrixDetExpStruct
  val_fld_3736 : ArtinGaloisStruct490

end Arithmetic2.Parshin.Val
