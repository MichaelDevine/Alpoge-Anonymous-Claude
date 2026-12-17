import Proofs.NumberField.NumberFieldMatrixTrace12
import Proofs.Norm.NormExpLog2
set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.Le
theorem aux_sym_53 {j R : ℕ} {α β : Type} [Fintype α] [Fintype β] (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (Module.finrank ℚ (Matrix α β ℚ)) :=
  (h.mul h').aux_sym_224 (by rw [Module.finrank_matrix, Module.finrank_self, mul_one])
end aux_sym_3620.Le
namespace aux_sym_2832
open aux_sym_3620
def aux_sym_2723 (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j R c ∧ AuxNs4753 c f
namespace aux_sym_2723
variable {j k R a : ℕ} {f h : ℕ → ℕ}
theorem const (x : Le j R a) : aux_sym_2723 j R fun _ => a := ⟨a, x, AuxNs4753.const a⟩
theorem aux_decl_6 : aux_sym_2723 j R fun x => x := ⟨1, Le.aux_sym_373, AuxNs4753.aux_decl_6⟩
theorem mul (x : aux_sym_2723 j R f) (y : aux_sym_2723 j R h) : aux_sym_2723 (j + 1) R fun N => f N * h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, a.add c, b.mul d⟩
theorem add (x : aux_sym_2723 j R f) (y : aux_sym_2723 j R h) : aux_sym_2723 (j + 2) R fun N => f N + h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, (a.add c).add Le.aux_sym_373, b.add d⟩
theorem pow (x : aux_sym_2723 j R f) (y : Le j R a) : aux_sym_2723 (j + 1) R fun N => f N ^ a :=
  let ⟨_, b, c⟩ := x; ⟨_, b.mul y, c.pow a⟩
theorem aux_sym_249 (hR : aux_sym_6058 R) (x : aux_sym_2723 99 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ N, f N ≤ (N + 2) ^ c :=
  let ⟨c, a, b⟩ := x; ⟨c, aux_sym_302 hR a, b⟩
theorem aux_lem_29 (hR : aux_sym_6058 R) (x : aux_sym_2723 98 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, a, h⟩ := x
  refine ⟨2 * c, aux_sym_302 hR (Le.mul Le.aux_sym_373 a), fun X aux_sym_2679 => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one aux_sym_2679]) c
end aux_sym_2723
end aux_sym_2832
section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex NumberField
open aux_sym_2859 (aux_sym_2758 aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_8435 auxDef_13887 aux_sym_8482 aux_sym_5497 Dual)
def matrixSubmoduleCardDef_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → ∃ c : ℝ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g,
  aux_sym_4578 E J θ → auxDef_13887 g E θ → g ≤ Fintype.card ι → aux_sym_9507 (aux_decl_224 E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ aux_sym_9507 (aux_decl_224 E θ M P)) ∧ (∀ a, aux_sym_529 a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → aux_sym_9507 (aux_decl_224 E θ N P) ∧
      complexDef_631 (aux_decl_224 E θ N P) ≤ complexDef_631 (aux_decl_224 E θ M P) + c * (complexDef_631 (aux_decl_224 E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |complexDef_631 (aux_decl_224 E θ M (P + Q)) + complexDef_631 (aux_decl_224 E θ M (P - Q)) - 2 * complexDef_631 (aux_decl_224 E θ M P) - 2 * complexDef_631 (aux_decl_224 E θ M Q)| ≤
        c * (complexDef_631 (aux_decl_224 E θ M 0) + 1)
def auxDef_10561 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def numberFieldFinrankDef_94 : Prop := ∃ c : ℕ, c ≤ 5 ∧ ∀ (k : AuxStruct297) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
end aux_sym_2832.aux_sym_7288
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_2758 aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_7951 Std auxDef_13887 aux_sym_8482 IsRat aux_sym_3395 aux_sym_4062 aux_decl_845 aux_sym_270)
def numberFieldMatrixFinrankDef_8 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : AuxStruct297) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), aux_sym_4578 E J θ → 0 < N' → 1 ≤ η → 60 * R * aux_sym_1914 E J w ≤ 1 →
  (∀ σ, aux_sym_4831 k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), matrixComplexDef_29 E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → aux_sym_9507 (aux_decl_224 E θ N ((t : ℝ) • w)) ∧ complexDef_631 (aux_decl_224 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖aux_sym_1065 E (aux_sym_53 N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * aux_sym_1065 E (aux_sym_53 N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + aux_sym_529 (N' • a)) = 0
def numberFieldMatrixFinrankDef_15 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g
  (k : AuxStruct297) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), aux_sym_4578 E J θ → auxDef_13887 g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → aux_sym_9507 (aux_decl_224 E θ M 0) → complexDef_631 (aux_decl_224 E θ M 0) ≤ X →
  (∀ j, aux_sym_9507 (aux_decl_224 E θ M (vᵀ j)) ∧ complexDef_631 (aux_decl_224 E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖aux_decl_224 E θ M P a‖) → matrixComplexDef_193 E θ k v → AuxNs297 v ((X + 2) ^ c)
def numberFieldFinrankComplexDef_2 : Prop := ∀ r : ℕ, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ (k : AuxStruct297) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, aux_sym_9078.ex (z j) ∈ k ∧ complexDef_631 ![1, aux_sym_9078.ex (z j)] ≤ X) → AuxNs297 (replicateRow Unit z) ((X + 2) ^ c)
def matrixSubmoduleCardDef : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ m c : ℕ, m ≤ aux_sym_3620.E 2 R₀ ∧
  c ≤ aux_sym_3620.E 2 R₀ ∧ ∀ (E : Matrix ι ι ℤ) J (X : ℝ), aux_sym_7951 E J → Std E →
  0 ≤ X → aux_sym_270 (aux_decl_845 J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, AuxNs199 E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ aux_sym_3395 (aux_sym_4933 (A l)) ∈ aux_decl_845 J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      aux_decl_845 J ⊆ Submodule.span ℚ (Set.range fun l => aux_sym_3395 (aux_sym_4933 (A l)))
def auxDef_4532 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : AuxStruct297) [NumberField k]
  (w : ι → ℝ) (N : ℕ), aux_sym_4578 E J θ → 0 < N → (∀ σ, aux_sym_4831 k σ → ∃ u b, matrixComplexDef_29 E θ N σ u w b) → ∃ k' : AuxStruct297,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ aux_sym_9152 k' (aux_decl_224 E θ N w)
def matrixSubmoduleComplexDef_4 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card m ≤ R₀ → Fintype.card n ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    AuxNs4273 U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ aux_sym_9204 K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0
end aux_sym_2832.aux_sym_2594
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_decl_224 aux_sym_10014 aux_sym_9860 auxDef_1879 finrankDef_41 auxDef_6 aux_sym_10769 aux_sym_10678 auxDef_3761)
open aux_sym_9078.aux_sym_7320 (AuxStruct101 AuxNs211 AuxNs85)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def normExpDef_5 (g M b : ℕ) : Prop := ∀ τ : aux_sym_3628 g, AuxNs143 (1 / N.aux_sym_27 g) τ → ∀ y,
  Real.exp (-(b * (1 + sumDef_219 τ))) ≤ ‖aux_sym_347 M τ y‖ ∧ ‖aux_sym_347 M τ y‖ ≤ b
def aux_sym_2152 (g M b : ℕ) : Prop := aux_sym_3620.aux_sym_8606 g M b ∧ normExpDef_5 g M b ∧ aux_sym_6662.AuxStruct77 g M ∧ aux_sym_6662.AuxStruct77 g (M ^ 2)
def finrankDef_31 : Prop := ∀ g M R₀, aux_sym_3620.aux_sym_8606 g M R₀ → ∃ e : ℕ, e ≤ aux_sym_3620.E 15 R₀ ∧
  ∀ (τ : aux_sym_3628 g) k η, AuxNs143 (1 / N.aux_sym_27 g) τ → AuxStruct101 M k τ → AuxNs211 M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |aux_sym_822 τ i j| ≤ P) ∧ sumDef_219 τ ≤ P ∧ aux_sym_2859.aux_sym_270 (aux_sym_2859.aux_decl_845 (-aux_sym_822 τ)) P ∧ ∃ 𝔩, AuxNs85 𝔩 τ ∧ aux_sym_2859.aux_sym_270 (aux_sym_7320.aux_sym_212 𝔩) P
def auxDef_5569 : Prop := ∀ g M, aux_sym_6662.AuxStruct77 g M → aux_sym_6662.AuxStruct77 g (M ^ 2) → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → M ≤ R₀ → ∃ C : ℕ, C ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (τ : aux_sym_3628 g) k, AuxStruct101 M k τ → ∃ k₁ : AuxStruct297, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : aux_sym_2832.aux_sym_8656 g r ℝ) k', k₁ ≤ k' →
    (∀ j, aux_sym_9152 k' (aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M (vᵀ j))) → matrixComplexDef_193 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) k' v
def auxDef_12000 : Prop := ∀ g r m, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧
  ∀ τ ∈ aux_sym_5808 g, ∀ (v : aux_sym_2832.aux_sym_8656 g r ℝ) (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ aux_sym_345 (ψ l) ∈ aux_sym_2859.aux_decl_845 (-aux_sym_822 τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  aux_sym_2859.aux_decl_845 (-aux_sym_822 τ) ⊆ Submodule.span ℚ (Set.range fun l => aux_sym_345 (ψ l)) →
  AuxNs297 (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (aux_sym_345 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ AuxNs4273 U ((X + 2) ^ c) ∧
    submoduleSumDef_5 τ v (aux_sym_8277 q v₀) U
def auxDef_2493 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧
  ∀ (U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (X : ℕ), AuxNs4273 U X → ∃ χ : Fin (r * r) → AuxNs4330 r ℤ,
  (∀ l, AuxNs2332 (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : aux_sym_3628 r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    AuxNs297 (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : AuxNs4330 r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ AuxNs4273 L ((Y + 2) ^ c) ∧ traceSubmoduleComplexDef_3 s U (aux_sym_8277 q s₀) L
def submoduleDef_99 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧
  ∀ (𝔩 𝔢 : Submodule ℚ (AuxNs196 g ℚ)) (U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ) (s₀ : AuxNs4330 r ℤ) (𝔥 : Lie (g + r)), AuxNs4273 𝔩 X → AuxNs4273 𝔢 X → AuxNs4273 U X → AuxNs4273 L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q' s₀) * A *
    (aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q' s₀))⁻¹ = aux_sym_241 c a v S ∧ aux_sym_2941 a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  AuxNs4273 𝔥.toSubmodule ((X + 2) ^ c)
def auxDef_6336 : Prop := ∀ g M b, aux_sym_2152 g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ e : ℕ, e ≤ aux_sym_3620.E 16 R₀ ∧
  ∀ (T : aux_sym_3628 (g + r)) k (X : ℕ), auxDef_12497 (1 / N.aux_sym_27 g) T → finrankDef_28 M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ) (U : _), AuxNs85 𝔩 (aux_sym_358 T) ∧ aux_sym_2859.aux_sym_270 (aux_sym_7320.aux_sym_212 𝔩) ((X + 2) ^ e) ∧
    aux_sym_2859.aux_sym_270 (aux_sym_2859.aux_decl_845 (-aux_sym_822 (aux_sym_358 T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    AuxNs4273 U ((X + 2) ^ e) ∧ submoduleSumDef_5 (aux_sym_358 T) (aux_sym_4028 T) (aux_sym_8277 q v₀) U
def numberFieldFinrankDef_103 : Prop := ∀ g M b, aux_sym_2152 g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 17 R₀ ∧
  ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, aux_sym_7288.aux_sym_7939 M T k y →
    ∃ N : ℕ, aux_sym_1601 (aux_sym_10014 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + aux_sym_7288.ht y + 2) ^ c
end aux_sym_2832.aux_sym_2594
end
