module
public import Proofs.NumberField.NumberFieldPlaceFinrank11
public import Proofs.NumberField.NumberFieldPlaceFinrank41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def logDef_125 (α : Fin n → K) : ℝ := 1 + aux_sym_9179 α + Real.log |(discr K : ℝ)|

def auxDef_3491 (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : Fin n → F)
    (x : Fin n → ℤ), ∑ i, σ (α i) * (x i : ℂ) ≠ 0 →
      Real.exp (-((A : ℝ) * logDef_125 α)) * aux_sym_7327 x ^ (-((n : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖∑ i, σ (α i) * (x i : ℂ)‖

def auxDef_11375 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, auxDef_3491 n d t A
def auxDef_8820 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, auxDef_3491 n d t (A n d t)
def computableDef : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_8820 fun n d t => A (n, d, t)

def auxDef_2491 (r : ℝ) : ℝ := |r - round r|

def numberFieldFinrankLinIndepDef_5 (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℝ) (α : Fin n → F),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
      Real.exp (-((A : ℝ) * logDef_125 α)) ≤
        |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, auxDef_2491 (q * σ (α i))

def auxDef_12133 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, numberFieldFinrankLinIndepDef_5 n d t A
def auxDef_6362 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, numberFieldFinrankLinIndepDef_5 n d t (A n d t)
def computableDef_39 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_6362 fun n d t => A (n, d, t)

def numberFieldPolyFinrankDef_23 (k d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : F)
    (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ β : ℂ, Polynomial.aeval β P = 0 → β ≠ σ α →
      Real.exp (-((A : ℝ) * logDef_125 ![α])) *
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖σ α - β‖

def auxDef_7905 : Prop := ∀ k d t : ℕ, ∃ A : ℕ, numberFieldPolyFinrankDef_23 k d t A
def auxDef_7042 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ k d t : ℕ, numberFieldPolyFinrankDef_23 k d t (A k d t)
def computableDef_172 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_7042 fun k d t => A (k, d, t)

def placeFinsetDef_5 (T : Finset (FinitePlace K)) (x : K) : Prop := x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ T → v x = 1

def numberFieldPlaceFinrankDef_40 (n d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (T : Finset (FinitePlace K))
    (a x : Fin n → K), (∀ i, placeFinsetDef_5 T (x i)) → ∑ i, a i * x i = 1 →
      (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      aux_sym_9179 x ≤ A * (1 + aux_sym_9179 a + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T))

def auxDef_4506 : Prop := ∀ n d : ℕ, ∃ A : ℕ, numberFieldPlaceFinrankDef_40 n d A
def auxDef_8405 (A : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, numberFieldPlaceFinrankDef_40 n d (A n d)
def computableDef_184 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ auxDef_8405 fun n d => A (n, d)

def prodDef_16 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def finsetSumProdDef_6 (n A : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i ≠ 0) →
      ∀ i, |(a i : ℝ)| ≤ (2 * (prodDef_16 (∏ j, (a j).natAbs) : ℝ)) ^ A

def auxDef_1965 : Prop := ∀ n : ℕ, ∃ A : ℕ, finsetSumProdDef_6 n A
def auxDef_11225 (A : ℕ → ℕ) : Prop := ∀ n : ℕ, finsetSumProdDef_6 n (A n)
def computableDef_158 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ auxDef_11225 A

def intermediateFieldFinrankSubmoduleDef {r : ℕ} (μ : Fin r → K) : Prop :=
  ∀ (L : IntermediateField ℚ K) (c : K), c ≠ 0 → (∀ l ∈ L, c * l ∈ Submodule.span ℚ (Set.range μ)) →
    L = ⊥ ∨ (Module.finrank ℚ L = 2 ∧ ∀ φ : L →+* ℂ, ∃ l : L, φ l ≠ starRingEnd ℂ (φ l))

def numberFieldFinrankLinIndepDef_2 (r d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ μ : Fin r → 𝓞 K,
    LinearIndependent ℚ (fun j => (μ j : K)) → intermediateFieldFinrankSubmoduleDef (fun j => (μ j : K)) →
    ∀ (z : Fin r → ℤ) (m : ℤ), m ≠ 0 → Algebra.norm ℚ (∑ j, (z j : K) * μ j) = m →
      Real.log (aux_sym_7327 z) ≤
        A * (1 + aux_sym_9179 (fun j => (μ j : K)) + Real.log |(discr K : ℝ)| + Real.log |(m : ℝ)|)

def auxDef_7939 : Prop := ∀ r d : ℕ, ∃ A : ℕ, numberFieldFinrankLinIndepDef_2 r d A
def auxDef_2534 (A : ℕ → ℕ → ℕ) : Prop := ∀ r d : ℕ, numberFieldFinrankLinIndepDef_2 r d (A r d)
def computableDef_138 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ auxDef_2534 fun r d => A (r, d)

def aux_sym_6448 (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  aux_sym_9179 α + ∑ i, aux_sym_9179 (fun j : Fin (e + 1) => (P i).coeff j)

def auxDef_11405 (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1

def numberFieldPolyFinrankDef_19 (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    auxDef_11405 α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|)

def auxDef_7952 : Prop := ∀ n e d : ℕ, ∃ A : ℕ, numberFieldPolyFinrankDef_19 n e d A
def auxDef_13679 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, numberFieldPolyFinrankDef_19 n e d (A n e d)
def computableDef_64 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_13679 fun n e d => A (n, e, d)

def numberFieldPlacePolyDef_7 (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    auxDef_11405 α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
      (A : ℝ) * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|) ≤ k → ∀ (w : InfinitePlace K) (i : Fin n),
      (P i).eval (k : K) ≠ 0 →
      w (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * aux_decl_372 α) ≤ w (∑ j, (P j).eval (k : K) * α j ^ k)

def auxDef_757 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldPlacePolyDef_7 n e d t A
def auxDef_4331 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d t : ℕ, 2 ≤ n → numberFieldPlacePolyDef_7 n e d t (A n e d t)
def computableDef_159 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_4331 fun n e d t => A (n, e, d, t)

def numberFieldPlacePolyDef_9 (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    auxDef_11405 α → (∀ i, (P i).natDegree ≤ e) → ∀ (v : FinitePlace K) (k : ℕ),
      (A : ℝ) * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)| +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ k → ∀ i : Fin n,
      (P i).eval (k : K) ≠ 0 →
      v (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * aux_decl_372 α) ≤ v (∑ j, (P j).eval (k : K) * α j ^ k)

def auxDef_13869 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldPlacePolyDef_9 n e d t A
def auxDef_2389 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n e d t : ℕ, 2 ≤ n → numberFieldPlacePolyDef_9 n e d t (A n e d t)
def computableDef_82 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_2389 fun n e d t => A (n, e, d, t)

def numberFieldFinrankLogDef_30 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ a x : Fin (n + 1) → K, (∀ i, a i ≠ 0) → ∑ i, a i * x i = 0 →
      finsetSumDef_128 (fun i => a i * x i) →
      aux_decl_372 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * placeFinrankIdealDef_2 (fun i => a i * x i) +
        A * (1 + Real.log |(discr K : ℝ)| + aux_decl_372 a)

def auxDef_5912 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, numberFieldFinrankLogDef_30 n d t A
def auxDef_14126 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → numberFieldFinrankLogDef_30 n d t (A n d t)
def computableDef_90 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ auxDef_14126 fun n d t => A (n, d, t)

def intermediateFieldNumberFieldFinrankDef_34 (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ → Real.log |(discr F : ℝ)| ≤ C * (1 + aux_sym_9179 α)

def auxDef_909 : Prop := ∀ n d : ℕ, ∃ C : ℕ, intermediateFieldNumberFieldFinrankDef_34 n d C
def auxDef_13448 (C : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, intermediateFieldNumberFieldFinrankDef_34 n d (C n d)
def computableDef_118 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ auxDef_13448 fun n d => C (n, d)

end aux_sym_5167.AuxNs191.AuxNs380
