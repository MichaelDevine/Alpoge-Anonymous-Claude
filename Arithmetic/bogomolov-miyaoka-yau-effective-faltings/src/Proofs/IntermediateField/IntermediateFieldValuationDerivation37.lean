import Proofs.IntermediateField.IntermediateFieldValuationDerivation44

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Module AuxNs6291 IntermediateField Polynomial
open scoped NNReal Classical

abbrev aux_decl_53 {k : Type} [Field k] (β : Valuation k ℝ≥0) : k → ℝ := fun a => β a

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def AuxNs444 (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (w : Valuation K ℝ≥0) : Prop :=
  ∀ p, (w (aeval x p) : ℝ) = aux_sym_3533 (aux_decl_53 β) p c ρ

def traceAevalDef (X : Frame k K) (φ : K) : Prop := aeval (AdjoinSimple.gen k X.x) (aux_sym_79 X φ) = Algebra.trace k⟮X.x⟯ K φ

def aux_sym_4713 (X : Frame k K) (c : k) (η : K) : k := ∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), X.aux_sym_81 y η

def aux_sym_4111 {s : ℕ} (b r : Fin s → k) : k[X] := ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))

structure aux_decl_931 (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) : Prop where
  coeff : ∀ p j, β ((taylor c p).coeff j) * ρ ^ j ≤ aux_sym_3533 (aux_decl_53 β) p c ρ
  aux_sym_6565 : ∀ p, ∃ j, aux_sym_3533 (aux_decl_53 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j
  zero : ∀ p, aux_sym_3533 (aux_decl_53 β) p c ρ = 0 ↔ p = 0
  add : ∀ p q, aux_sym_3533 (aux_decl_53 β) (p + q) c ρ ≤ max (aux_sym_3533 (aux_decl_53 β) p c ρ) (aux_sym_3533 (aux_decl_53 β) q c ρ)
  mul : ∀ p q, aux_sym_3533 (aux_decl_53 β) (p * q) c ρ = aux_sym_3533 (aux_decl_53 β) p c ρ * aux_sym_3533 (aux_decl_53 β) q c ρ
  const : ∀ a, aux_sym_3533 (aux_decl_53 β) (C a) c ρ = β a
  lin : ∀ a, aux_sym_3533 (aux_decl_53 β) (Polynomial.X - C a) c ρ = max ρ (β (c - a))
  aux_sym_1508 : ∀ p, aux_sym_3533 (aux_decl_53 β) (derivative p) c ρ * ρ ≤ aux_sym_3533 (aux_decl_53 β) p c ρ

def auxDef_7365 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ), (Fin s → k) → Prop) :
    Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (X : Frame k K) (s : ℕ) (b : Fin s → k),
  AuxNs364 X b → p k K X s b

def valuationNnrealDef_8 : Prop := ∀ (k : Type) [Field k] (v : AbsoluteValue k ℝ), (∀ n : ℕ, v n ≤ 1) →
  ∃ β : Valuation k ℝ≥0, ⇑v = aux_decl_53 β

def valuationNnrealDef_22 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ), 0 < ρ → aux_decl_931 β c ρ

def valuationAlgHomNnrealDef_24 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (x : K) (c : k),
  (∀ ρ > 0, Transcendental k x → Algebra.IsAlgebraic k⟮x⟯ K → ∃ w, AuxNs444 β x c ρ w) ∧
  (IsAlgClosed k → ∀ e ≠ 0, ∀ w, AuxNs444 β x c (β e) w ↔ AuxNs4021 β w ((x - algebraMap k K c) / algebraMap k K e))

def valuationTraceAlgHomDef : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  (w₀ : Valuation K ℝ≥0) (φ : K), ∃ w : Valuation K ℝ≥0, (∀ a, w (algebraMap k K a) = w₀ (algebraMap k K a)) ∧
    ∀ i : ℕ, w₀ (algebraMap k K (Algebra.trace k K (φ ^ i))) ≤ w φ ^ i

def sumDef_3 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k] (φ : K),
  ∃ e : ℕ → k, e 0 = 1 ∧ (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * Algebra.trace k K (φ ^ (j - i))) ∧
    ∑ j ∈ Finset.range (finrank k K + 1), e j • φ ^ (finrank k K - j) = 0

def auxDef_14089 : Prop := ∀ (k K Γ : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (φ : K) (γ : Γ) (N : ℕ), finrank k K ≤ N → w (N.factorial : K) = 1 →
    (∀ i < finrank k K, w (algebraMap k K (Algebra.trace k K (φ ^ (i + 1)))) ≤ γ ^ (i + 1)) → w φ ≤ γ

def polyDef_199 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (X : Frame k K) (φ : K),
  (∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → y.aux_decl_218 0 φ) → traceAevalDef X φ ∧
    ∀ m : ℕ, (∀ y : aux_sym_9762 k K, ¬y.aux_decl_218 0 X.x → y.aux_decl_218 (m * y.aux_sym_61 X.x) φ) → (aux_sym_79 X φ).natDegree ≤ m

def algHomEvalSumDef_4 : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ φ, (∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → y.aux_decl_218 0 φ) →
  ∀ c ∉ Set.range b, (aux_sym_79 X φ).eval c = ∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), y.val φ

def AuxNs6470 : Prop := auxDef_7365 fun k K _ _ _ X _ b => Transcendental k X.x ∧ FiniteDimensional k⟮X.x⟯ K ∧ 0 < aux_sym_377 X ∧
  (∀ c, {y : aux_sym_9762 k K | y.aux_decl_218 1 (X.x - algebraMap k K c)}.Finite) ∧ ∀ y : aux_sym_9762 k K,
    (¬y.aux_decl_218 0 X.x → X.K y = -2 ∧ ∀ c, y.aux_sym_61 (X.x - algebraMap k K c) = -1) ∧
    ∀ c, y.aux_decl_218 1 (X.x - algebraMap k K c) → y.aux_decl_218 0 X.x ∧ y.val X.x = c ∧ X.K y = y.aux_sym_61 (X.x - algebraMap k K c) - 1 ∧
      (c ∉ Set.range b → X.K y = 0) ∧ ∀ c' ≠ c, y.aux_sym_61 (X.x - algebraMap k K c') = 0

def polyDef_195 : Prop := auxDef_7365 fun _ _ _ _ _ X s b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ i : ℕ,
  traceAevalDef X ((φ * aux_sym_310 X b ^ w) ^ i) ∧ (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i)).natDegree ≤ (s - 2) * w * i

def algHomSumDef : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ η ∈ X.R 2 0, ∑ i, aux_sym_4713 X (b i) η = 0 ∧ ∀ c ∉ Set.range b,
  ∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), y.val η = ∑ i, aux_sym_4713 X (b i) η / (c - b i)

def AuxNs180 : Prop := auxDef_7365 fun _ _ _ _ _ X _ b => ∀ η ∈ X.R 2 0, traceAevalDef X (η * aux_sym_310 X b) ∧
  aux_sym_79 X (η * aux_sym_310 X b) = aux_sym_4111 b (fun i => aux_sym_4713 X (b i) η) ∧
  aux_sym_79 X (η * aux_sym_310 X b ^ 2) = aux_sym_4111 b (fun i => aux_sym_4713 X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
  ∀ u, aux_sym_352 X b u η = ∑ i, u i * aux_sym_4713 X (b i) η

def derivationSumDef_3 : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ K K), AuxNs1031 d a →
  a X.x = 0 → ∀ η ∈ X.R 2 0, aux_sym_1211 X a η = -∑ i, d (b i) * aux_sym_4713 X (b i) η

def AuxNs5223 : Prop := auxDef_7365 fun k _ _ _ _ X _ b => ∀ v : k → ℝ, (∀ a, 0 ≤ v a) → v 0 = 0 →
  (∀ a a', v (a * a') = v a * v a') → ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ a : k,
    (∀ c ρ, 0 ≤ ρ → 0 ≤ aux_sym_7356 v X b w φ c ρ ∧ aux_sym_7356 v X b w (a • φ) c ρ = v a * aux_sym_7356 v X b w φ c ρ) ∧
      0 ≤ aux_sym_5630 v X b w φ ∧ aux_sym_5630 v X b w (a • φ) = v a * aux_sym_5630 v X b w φ

def valuationNnrealDef_26 : Prop := auxDef_7365 fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (w : ℕ), ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0,
  ∃ ν, AuxNs444 β X.x c ρ ν ∧ aux_sym_7356 (aux_decl_53 β) X b w φ c ρ ≤ ν φ * ρ ^ w

def AuxNs1162 : Prop := auxDef_7365 fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), aux_sym_377 X ≤ N → β (N.factorial : k) = 1 →
  ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0, ∀ ν, AuxNs444 β X.x c ρ ν → ν φ * ρ ^ w ≤ aux_sym_7356 (aux_decl_53 β) X b w φ c ρ

def valuationPolyAlgHomDef_5 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (V : ValuationSubring K)
  (x : K) (s m : ℕ) (b : Fin s → k) (i : Fin s) (p : k[X]), (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) →
  Function.Injective b → 2 ≤ s → (∀ c, x ≠ algebraMap k K c) → p.natDegree ≤ (s - 1) * m →
  (∀ j, V.valuation (x - algebraMap k K (b i)) ≤ V.valuation (x - algebraMap k K (b j))) →
  (∀ j ≠ i, aux_sym_3533 (aux_decl_53 β) p (b i) (β (b i - b j)) ≤
    (∏ l ∈ Finset.univ.erase i, max (β (b i - b j)) (β (b i - b l)) : ℝ≥0) ^ m) →
      aeval x p / (∏ l ∈ Finset.univ.erase i, (x - algebraMap k K (b l))) ^ m ∈ V

def valuationAlgHomNnrealDef_8 : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ) (V : ValuationSubring K),
  aux_sym_377 X ≤ N → β (N.factorial : k) = 1 → (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) → ∀ φ ∈ X.R w 0, aux_sym_5630 (aux_decl_53 β) X b w φ ≤ 1 →
    ∃ i, φ * (X.x - algebraMap k K (b i)) ^ w ∈ V

def valuationPolyNnrealDef : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (f : E[X]) (N : ℕ)
  (α α' : E), f ≠ 0 → f.natDegree ≤ N → f.IsRoot α → f.IsRoot α' → α ≠ α' →
    ∃ a, (derivative f).IsRoot a ∧ w (N.factorial : E) * w (α - a) ≤ w (α - α')

def AuxNs3282 : Prop := ∀ (E : Type) [Field E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (α : E) (R : Multiset E)
  (κ γ : ℝ≥0), (∀ a ∈ R, κ * max (w α) (w a) ≤ w (α - a)) → α ≠ 0 →
  (∀ j, γ * w (D (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) ≤
    w (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) → γ * κ ^ R.card * w (D α) ≤ w α

def valuationDerivationPolyDef : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E)
  (k : Subfield E) (γ : ℝ≥0) (N : ℕ), (∀ a ∈ k, γ * w (D a) ≤ w a) → ∀ α : E, IsIntegral k α →
    (minpoly k α).natDegree ≤ N → γ * w (N.factorial : E) ^ N ^ 2 * w (D α) ≤ w α

def AuxNs5212 : Prop := auxDef_7365 fun k _ _ _ _ X _ _ => ∀ (β : Valuation k ℝ≥0) (N : ℕ), aux_sym_377 X ≤ N → ∀ c, ∀ ρ > 0, ∀ ν,
  AuxNs444 β X.x c ρ ν → ∀ u, (β (N.factorial : k) : ℝ) ^ N ^ 2 * ν (X.D u) * ρ ≤ ν u

def valuationNnrealSumDef_5 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r : Fin s → k) (c : k), ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, r i) * ∏ j, max ρ (β (c - b j)) ≤ ρ * aux_sym_3533 (aux_decl_53 β) (aux_sym_4111 b r) c ρ

def valuationNnrealSumDef : Prop := auxDef_7365 fun k _ _ _ _ X _ b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ c, ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, aux_sym_4713 X (b i) η) * ρ ≤ aux_sym_7356 (aux_decl_53 β) X b 2 η c ρ ∧
    β (∑ i with β (b i - c) < ρ, aux_sym_4713 X (b i) η * (b i - c)) ≤ aux_sym_7356 (aux_decl_53 β) X b 2 η c ρ

def valuationNnrealSumDef_4 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b : Fin s → k), Function.Injective b →
  ∃ p : Fin s → Fin s, (∀ u r : Fin s → k, ∑ i, r i = 0 →
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l) ∧
  ∀ i, p i ≠ i → ∀ l, β (b l - b (p i)) = β (b i - b (p i)) →
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j

def AuxNs419 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r u : Fin s → k), Function.Injective b →
  ∑ i, r i = 0 → (∀ i j, β (∑ l with β (b l - b i) < β (b i - b j), r l) * β (b i - b j) ≤ 1) →
  (∀ i (ρ : ℝ), β (∑ l with β (b l - b i) < ρ, r l * (b l - b i)) < 1) → (∀ π, β (aux_sym_326 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (aux_sym_326 b u (i, j) - aux_sym_326 b u (i, l)) < 1) → β (∑ i, u i * r i) < 1

def valuationNnrealSumDef_3 : Prop := auxDef_7365 fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0,
  ∃ Λ : Fin s × Fin s → k, (∀ π, β (Λ π) ≤ aux_sym_5630 (aux_decl_53 β) X b 2 η) ∧ ∀ u, aux_sym_352 X b u η = ∑ π, aux_sym_326 b u π * Λ π

def valuationNnrealDef_19 : Prop := auxDef_7365 fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ u : Fin s → k,
  (∀ i, {ρ | 0 < ρ ∧ 1 ≤ aux_sym_7356 (aux_decl_53 β) X b 2 η (b i) ρ}.Finite) → (∀ π, β (aux_sym_326 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (aux_sym_326 b u (i, j) - aux_sym_326 b u (i, l)) < 1) → β (aux_sym_352 X b u η) < 1

def matrixDetExpDef : Prop := ∀ (k : Type) [Field k] (v : k → ℝ) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k) (n : ℕ),
  (∀ a, 0 ≤ v a) → v 1 = 1 → 0 ≤ aux_sym_308 v b u n ∧ ∀ y : ℝ, aux_sym_308 v b u n ≤ y ↔ ∀ q ≤ n,
    ∀ (σ : Fin q → Fin r) (τ : Fin q → Fin s × Fin s), v (Matrix.of fun i j => aux_sym_326 b (u (σ i)) (τ j)).det ≤ Real.exp y

def valuationNnrealDef_21 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (c : Fin s × Fin s → k) (ρ : Fin r → k), (∀ a π, β (aux_sym_326 b (u a) π - c π * ρ a) ≤ 1) →
    ∀ n, aux_sym_308 (aux_decl_53 β) b u n ≤ aux_sym_308 (aux_decl_53 β) b u 1

def auxDef_6756 : Prop := valuationNnrealDef_8
def auxDef_1312 : Prop := valuationNnrealDef_22
def auxDef_11468 : Prop := AuxNs6813.valuationAlgHomNnrealDef_20 → valuationNnrealDef_22 → valuationAlgHomNnrealDef_24
def auxDef_10123 : Prop := AuxNs6813.valuationAlgHomNnrealDef_20 → valuationTraceAlgHomDef
def auxDef_8763 : Prop := sumDef_3
def auxDef_14227 : Prop := sumDef_3 → auxDef_14089
def auxDef_7567 : Prop := AuxNs2638 → polyDef_199
def auxDef_13066 : Prop := AuxNs2638 → AuxNs6813.algHomDef_105 → AuxNs6470
def auxDef_4859 : Prop := AuxNs2638 → AuxNs6470 → polyDef_199 → algHomEvalSumDef_4
def auxDef_2560 : Prop := AuxNs2638 → AuxNs6470 → polyDef_199 → polyDef_195
def auxDef_7715 : Prop := AuxNs2638 → AuxNs6470 → algHomSumDef
def auxDef_4114 : Prop := AuxNs2638 → AuxNs6470 → polyDef_199 → algHomEvalSumDef_4 → algHomSumDef → AuxNs180
def auxDef_8366 : Prop := AuxNs2638 → AuxNs6470 → derivationSumDef_3
def auxDef_10048 : Prop := AuxNs2638 → auxDef_126 → AuxNs6470 → AuxNs180 → derivationSumDef_3 → derivationLinearMapDef_4
def auxDef_3064 : Prop := AuxNs6470 → polyDef_195 → AuxNs5223
def auxDef_13661 : Prop := valuationNnrealDef_22 → valuationAlgHomNnrealDef_24 → valuationTraceAlgHomDef → AuxNs6470 → polyDef_195 → valuationNnrealDef_26
def auxDef_13060 : Prop := valuationNnrealDef_22 → auxDef_14089 → AuxNs6470 → polyDef_195 → AuxNs1162
def auxDef_9304 : Prop := valuationNnrealDef_22 → valuationPolyAlgHomDef_5
def auxDef_8032 : Prop := valuationNnrealDef_22 → auxDef_14089 → AuxNs6470 → polyDef_195 → valuationPolyAlgHomDef_5 → valuationAlgHomNnrealDef_8
def auxDef_12969 : Prop := valuationNnrealDef_22 → valuationPolyNnrealDef
def auxDef_6258 : Prop := valuationNnrealDef_22 → AuxNs3282
def auxDef_3337 : Prop := valuationPolyNnrealDef → AuxNs3282 → valuationDerivationPolyDef
def auxDef_317 : Prop := AuxNs2638 → AuxNs6813.valuationAlgHomNnrealDef_20 → valuationNnrealDef_22 → AuxNs6470 → valuationDerivationPolyDef → AuxNs5212
def auxDef_1051 : Prop := valuationNnrealDef_22 → valuationNnrealSumDef_5
def auxDef_13938 : Prop := valuationNnrealDef_22 → AuxNs6470 → algHomSumDef → AuxNs180 → valuationNnrealSumDef_5 → valuationNnrealSumDef
def auxDef_6858 : Prop := valuationNnrealSumDef_4
def auxDef_5410 : Prop := valuationNnrealSumDef_4 → AuxNs419
def auxDef_10448 : Prop := algHomSumDef → AuxNs180 → AuxNs5223 → valuationNnrealSumDef → valuationNnrealSumDef_4 → valuationNnrealSumDef_3
def auxDef_10078 : Prop := algHomSumDef → AuxNs180 → valuationNnrealSumDef → AuxNs419 → valuationNnrealDef_19
def auxDef_12630 : Prop := matrixDetExpDef
def auxDef_13316 : Prop := matrixDetExpDef → valuationNnrealDef_21

structure AuxNs263 : Prop where
  aux_sym_8556 : valuationNnrealDef_8
  poly : valuationNnrealDef_22
  aux_sym_8326 : valuationAlgHomNnrealDef_24
  aux_sym_962 : sumDef_3
  aux_sym_9095 : valuationTraceAlgHomDef
  aux_sym_470 : auxDef_14089
  aux_sym_8915 : polyDef_199
  aux_sym_8986 : algHomEvalSumDef_4
  aux_sym_3699 : AuxNs6470
  aux_sym_1537 : polyDef_195
  aux_sym_6901 : algHomSumDef
  traceForm : AuxNs180
  aux_sym_5589 : derivationLinearMapDef_4
  aux_sym_5556 : AuxNs5223
  aux_sym_1900 : valuationNnrealDef_26
  below : AuxNs1162
  aux_sym_9682 : valuationAlgHomNnrealDef_8
  aux_sym_939 : AuxNs5212
  aux_sym_2940 : valuationNnrealSumDef_3
  aux_sym_1841 : valuationNnrealDef_19
  pole : matrixDetExpDef
  aux_sym_6239 : valuationNnrealDef_21

end aux_sym_5167.AuxNs6225.Val
