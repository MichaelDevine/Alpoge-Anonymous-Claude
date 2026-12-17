module
public import Proofs.NumberField.NumberFieldPlaceFinrank11

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def aux_sym_8602 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := 1 + aux_sym_2782 L + Real.log |(discr K : ℝ)|

def placeFinrankLogDef_2 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (placeISupDef_2 w x / w (L (h_step_14247 w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (placeISupDef v x / v (L (aux_sym_5389 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)

def numberFieldPlaceFinrankDef_22 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → aux_decl_372 y ≤ A * aux_sym_8602 L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * aux_sym_8602 L < aux_decl_372 x →
      ∀ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R),
        AuxNs100 L T h_step_14247 aux_sym_5389 →
        placeFinrankLogDef_2 L T h_step_14247 aux_sym_5389 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * aux_decl_372 x +
          (n.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ))

def auxDef_1735 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldPlaceFinrankDef_22 n R d t A
def auxDef_11370 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → numberFieldPlaceFinrankDef_22 n R d t (A n R d t)
def computableDef_56 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_11370 fun n R d t => A (n, R, d, t)

def numberFieldPlaceFinrankDef_73 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → aux_decl_372 y ≤ B * (1 + aux_sym_2782 L) → y ⬝ᵥ x ≠ 0) → (A : ℝ) * aux_sym_8602 L < aux_decl_372 x →
      ∀ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R),
        AuxNs100 L T h_step_14247 aux_sym_5389 →
        placeFinrankLogDef_2 L T h_step_14247 aux_sym_5389 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * aux_decl_372 x +
          (n.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ))

def auxDef_1097 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldPlaceFinrankDef_73 n R d t A (B n)
def auxDef_10765 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → numberFieldPlaceFinrankDef_73 n R d t (A n R d t) (B n)
def computableDef_117 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    auxDef_10765 (fun n R d t => A (n, R, d, t)) B

def placeFinrankIdealDef_2 (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def finsetSumDef_128 (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def auxDef_12414 (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0

def numberFieldPlaceFinrankDef_65 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → finsetSumDef_128 x →
      (A : ℝ) * aux_sym_8602 (auxDef_12414 (K := K) n) < aux_decl_372 (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin (n + 1))
        (aux_sym_5389 : FinitePlace K → Fin n → Fin (n + 1)), AuxNs100 (auxDef_12414 n) T h_step_14247 aux_sym_5389 →
        placeFinrankLogDef_2 (auxDef_12414 n) T h_step_14247 aux_sym_5389 (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * aux_decl_372 (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ))

def auxDef_11343 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldPlaceFinrankDef_65 n d t A
def auxDef_9189 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → numberFieldPlaceFinrankDef_65 n d t (A n d t)
def computableDef_32 : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_9189 fun n d t => A (n, d, t)

def linIndepDef_4 {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)

def placeFinrankIdealDef {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)

def numberFieldFinrankDef_73 (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, linIndepDef_4 L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → aux_decl_372 y ≤ A * aux_sym_8602 L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * aux_sym_8602 L < aux_decl_372 x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * aux_decl_372 x ≤ placeFinrankIdealDef L x

def auxDef_12570 : Prop := ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldFinrankDef_73 n q d t A
def auxDef_376 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n q d t : ℕ, 2 ≤ n → numberFieldFinrankDef_73 n q d t (A n q d t)
def computableDef_13 : Prop := ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_376 fun n q d t => A (n, q, d, t)

def numberFieldFinrankLogDef_87 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → finsetSumDef_128 x →
      aux_decl_372 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * placeFinrankIdealDef_2 x + A * (1 + Real.log |(discr K : ℝ)|)

def auxDef_7248 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldFinrankLogDef_87 n d t A
def auxDef_7604 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → numberFieldFinrankLogDef_87 n d t (A n d t)
def computableDef_71 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_7604 fun n d t => A (n, d, t)

end aux_sym_5167.AuxNs191.AuxNs380
