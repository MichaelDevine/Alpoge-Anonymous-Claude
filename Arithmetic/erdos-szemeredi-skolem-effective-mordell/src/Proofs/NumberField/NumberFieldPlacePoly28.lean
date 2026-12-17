module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace87
public import Proofs.NumberField.NumberFieldPolyFinrank12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def polyEvalDef_30 {K : Type} [Field K] {n m : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (ι : Fin m → Fin n) (k : ℕ) : Fin m → K :=
  fun l => (P (ι l)).eval (k : K) * α (ι l) ^ k

def numberFieldPolyLogDef_3 {K : Type} [Field K] [NumberField K] {n : ℕ} (e : ℕ) (α : Fin n → K)
    (P : Fin n → Polynomial K) (k : ℕ) : ℝ :=
  aux_sym_6448 e α P + e * Real.log ((k : ℝ) + 1) + Real.log ((e : ℝ) + 1)

def numberFieldPlaceFinrankDef_66 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ w : InfinitePlace K,
        ∃ (h_step_14247 : InfinitePlace K → Fin m → Fin (m + 1)) (aux_sym_5389 : FinitePlace K → Fin m → Fin (m + 1)),
          AuxNs100 (auxDef_12414 m) T h_step_14247 aux_sym_5389 ∧
            (m : ℝ) * aux_decl_372 y + (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) * Real.log (placeISupDef_2 w y / w (∑ l, y l)) ≤
              placeFinrankLogDef_2 (auxDef_12414 m) T h_step_14247 aux_sym_5389 y

open Classical in
def numberFieldPlaceFinrankDef_82 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ v : FinitePlace K,
        ∃ (h_step_14247 : InfinitePlace K → Fin m → Fin (m + 1)) (aux_sym_5389 : FinitePlace K → Fin m → Fin (m + 1)),
          AuxNs100 (auxDef_12414 m) (insert v T) h_step_14247 aux_sym_5389 ∧
            (m : ℝ) * aux_decl_372 y + Real.log (placeISupDef v y / v (∑ l, y l)) / (Module.finrank ℚ K : ℝ) ≤
              placeFinrankLogDef_2 (auxDef_12414 m) (insert v T) h_step_14247 aux_sym_5389 y ∧
            Real.log (placeIdealFinsetDef (insert v T)) ≤
              Real.log (placeIdealFinsetDef T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def aux_sym_8627 (R : ℕ → ℕ → ℕ → ℕ) (n e d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun n' => R n' e d

def numberFieldPolyFinrankDef_39 : Prop :=
  ∀ R : ℕ → ℕ → ℕ → ℕ, auxDef_13679 R →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), auxDef_11405 α →
        (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
          ((aux_sym_8627 R n e d : ℝ) + 1) * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|) ≤ k →
          (∃ i, (P i).eval (k : K) ≠ 0) →
          ∃ (m : ℕ) (ι : Fin m → Fin n), Function.Injective ι ∧ (∀ l, (P (ι l)).eval (k : K) ≠ 0) ∧
            (∀ i, (P i).eval (k : K) ≠ 0 → ∃ l, ι l = i) ∧
            ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, polyEvalDef_30 α P ι k l ∧
            (∀ l, polyEvalDef_30 α P ι k l ≠ 0) ∧ ∑ l, polyEvalDef_30 α P ι k l ≠ 0 ∧
            finsetSumDef_128 (Fin.cons (-(∑ l, polyEvalDef_30 α P ι k l)) (polyEvalDef_30 α P ι k) : Fin (m + 1) → K)

def numberFieldPlacePolyDef_4 : Prop :=
  ∀ aux_sym_9065 : ℕ → ℕ, numberFieldFinrankDef_6 aux_sym_9065 →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d → 2 ≤ n →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), auxDef_11405 α →
        (∀ i, (P i).natDegree ≤ e) → ∀ (k m : ℕ) (ι : Fin m → Fin n), Function.Injective ι →
          (∀ l, (P (ι l)).eval (k : K) ≠ 0) →
          1 ≤ (aux_sym_9065 d : ℝ) * aux_decl_372 α ∧
          aux_decl_372 (polyEvalDef_30 α P ι k) ≤ k * aux_decl_372 α + m * numberFieldPolyLogDef_3 e α P k ∧
          (2 ≤ m → (k : ℝ) ≤ aux_sym_9065 d * (aux_decl_372 (polyEvalDef_30 α P ι k) + 2 * numberFieldPolyLogDef_3 e α P k)) ∧
          (∃ T : Finset (FinitePlace K),
            (∀ v : FinitePlace K, (∃ l l', v (polyEvalDef_30 α P ι k l) ≠ v (polyEvalDef_30 α P ι k l')) → v ∈ T) ∧
              Real.log (placeIdealFinsetDef T) ≤ 4 * d * m * numberFieldPolyLogDef_3 e α P k) ∧
          (∀ (w : InfinitePlace K) (l : Fin m),
            Real.exp (-(d * numberFieldPolyLogDef_3 e α P k)) ≤ w ((P (ι l)).eval (k : K))) ∧
          (∀ (v : FinitePlace K) (l : Fin m),
            Real.exp (-(d * numberFieldPolyLogDef_3 e α P k)) ≤ v ((P (ι l)).eval (k : K))) ∧
          0 ≤ numberFieldPolyLogDef_3 e α P k ∧
          numberFieldPolyLogDef_3 e α P k ≤
            (1 + e) * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1)

def auxDef_5379 (s c n e d t : ℕ) : ℕ :=
  (2 * (6 * c * (t + 1) * d * n ^ 3 * (1 + e)) + (6 * c * (t + 1) * d * n ^ 3 * e) ^ 2 + 1) +
    (2 * (c * s + 2 * c * (1 + e)) + (2 * c * e) ^ 2 + 1)

def logDef_114 : Prop :=
  ∀ (a s c n e d t m : ℕ) (k X E Y ha hy N : ℝ), auxDef_5379 s c n e d t ≤ a → (a : ℝ) * X ≤ k →
    1 ≤ d → 1 ≤ m → m ≤ n → 1 ≤ X → 0 ≤ E → 0 ≤ Y → E + Y ≤ (1 + e) * X + e * Real.log (k + 1) →
    1 ≤ (c : ℝ) * ha → hy ≤ k * ha + m * E → (2 ≤ m → k ≤ c * (hy + 2 * E)) → N ≤ 4 * d * m * (E + Y) →
      (2 ≤ m → (s : ℝ) * X < hy) ∧
        d * E + d * hy / (((4 * d * (t + 1) : ℕ) : ℝ) + 1) + (m.choose 2 : ℝ) * N ≤ 1 / ((t : ℝ) + 1) * k * ha

def finsetDef_217 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m => A m d (4 * d * (t + 1))

def auxDef_11447 (A R : ℕ → ℕ → ℕ → ℕ) (aux_sym_9065 : ℕ → ℕ) (n e d t : ℕ) : ℕ :=
  auxDef_5379 (finsetDef_217 A n d t) (aux_sym_9065 d) n e d t + aux_sym_8627 R n e d + 1

end aux_sym_5167.AuxNs191.AuxNs380
