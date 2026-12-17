import Proofs.Galois.GaloisNumberFieldMatrix31
import Proofs.NumberField.NumberFieldMvpolyMatrix131
import Proofs.General.AuxDefs7

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_decl_224 aux_sym_10014 aux_sym_9860 auxDef_1879 finrankDef_41 auxDef_6 aux_sym_10769 aux_sym_10678 auxDef_3761)
open aux_sym_9078.aux_sym_7320 (AuxStruct101 AuxNs211 AuxNs85)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def finrankDef_28 (M : ℕ) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) (X : ℝ) : Prop := T ∈ aux_sym_10858 g r ∧ FiniteDimensional ℚ k ∧ aux_sym_7288.aux_sym_9820 M ∈ k ∧
  aux_sym_9152 k (co M T) ∧ Module.finrank ℚ k ≤ X ∧ complexDef_631 (aux_sym_638 (co M T)) ≤ X
def aux_sym_2124 (T : aux_sym_3628 (g + r)) (x : aux_sym_6975 g → ℝ) (m : Fin r → ℤ) : ℂ :=
  aux_sym_117 (aux_sym_358 T) x (aux_sym_4028 T *ᵥ aux_sym_2859.aux_sym_529 m) * ex (((fun j => (m j : ℂ)) ⬝ᵥ aux_sym_9323 T *ᵥ fun j => (m j : ℂ)) / 2)
def aux_sym_8277 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def aux_decl_399 (T : aux_sym_3628 (g + r)) (v₀ : aux_sym_2832.aux_sym_8656 g r ℚ) : aux_sym_3628 r := aux_sym_9323 T + aux_sym_267 ((2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 v₀) (aux_sym_4028 T))
def AuxNs2332 (χ : AuxNs4330 r ℤ) (U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) : Prop :=
  χ.IsSymm ∧ ∀ w ∈ U, ∀ w' ∈ U, (χ.map Int.cast * aux_sym_6869 w w').trace = 0
def submoduleSumDef_5 (τ : aux_sym_3628 g) (v : aux_sym_2832.aux_sym_8656 g r ℝ) (v₀ : aux_sym_2832.aux_sym_8656 g r ℚ) (U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) : Prop :=
  (∀ a ∈ aux_sym_9078.aux_decl_364 τ, ∀ w ∈ U, a * w ∈ U) ∧ v + aux_sym_4062 v₀ ∈ aux_sym_9204 ℝ U ∧ ∀ φ : Fin r → AuxNs196 g ℚ, (∀ j, φ j ∈ aux_sym_2859.aux_decl_845 (-aux_sym_822 τ)) →
    (∃ b : aux_sym_6975 g → ℚ, ∑ j, toR (φ j) *ᵥ vᵀ j = fun i => (b i : ℝ)) → ∀ w ∈ U, ∑ j, φ j *ᵥ wᵀ j = 0
def traceSubmoduleComplexDef_3 (s : aux_sym_3628 r) (U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (s₀ : AuxNs4330 r ℚ) (L : Sub r) : Prop := s₀.IsSymm ∧ aux_sym_9860 L ∧
  (∀ w ∈ U, ∀ w' ∈ U, aux_sym_6869 w w' ∈ L) ∧ s + aux_sym_267 (aux_sym_4062 s₀) ∈ aux_sym_9204 ℂ L ∧ ∀ χ, AuxNs2332 χ U →
    (∃ b : ℚ, (χ.map (Int.cast : ℤ → ℂ) * s).trace = (b : ℂ)) → ∀ S ∈ L, (χ.map Int.cast * S).trace = 0

def finrankDef_54 : Prop := ∀ g (c : ℝ), 0 < c → AuxNs1460 fun M => ∃ e : ℕ, ∀ (τ : aux_sym_3628 g) k η, AuxNs143 c τ → AuxStruct101 M k τ → AuxNs211 M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |aux_sym_822 τ i j| ≤ P) ∧ sumDef_219 τ ≤ P ∧ aux_sym_2859.aux_sym_270 (aux_sym_2859.aux_decl_845 (-aux_sym_822 τ)) P ∧ ∃ 𝔩, AuxNs85 𝔩 τ ∧ aux_sym_2859.aux_sym_270 (aux_sym_7320.aux_sym_212 𝔩) P
def auxDef_144 : Prop := ∀ g, AuxNs1460 fun M => ∃ C : ℕ, ∀ (τ : aux_sym_3628 g) k, AuxStruct101 M k τ → ∃ k₁ : AuxStruct297, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : aux_sym_2832.aux_sym_8656 g r ℝ) k', k₁ ≤ k' →
    (∀ j, aux_sym_9152 k' (aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M (vᵀ j))) → matrixComplexDef_193 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) k' v
def aux_sym_5841 : Prop := ∀ g, ∃ e : ℕ, ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ aux_sym_10858 g r, ∀ c₀, aux_sym_9136 M (aux_sym_358 T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : aux_sym_6975 g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![aux_sym_2124 T (aux_sym_2859.aux_sym_53 N x) m / aux_sym_9136 M (aux_sym_358 T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * aux_sym_638 (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def auxDef_2726 : Prop := ∀ g, AuxNs1460 fun M => ∀ r, 0 < r → ∀ T ∈ aux_sym_10858 g r, ∀ (k : AuxStruct297) σ, aux_sym_7288.aux_sym_9820 M ∈ k → aux_sym_9152 k (co M T) → aux_sym_4831 k σ →
  ∃ u, RingHomComplexStruct2 σ T T u
def numberFieldFinrankFinsetDef_15 : Prop := ∀ g r M, 0 < M → ∃ c : ℕ, ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, aux_sym_4831 k σ → ∃ u, RingHomComplexStruct2 σ T T u) → ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, aux_sym_2124 T (aux_sym_2859.aux_sym_53 N x) m / aux_sym_9136 M (aux_sym_358 T) c₀ ∈ k'
def traceFinrankDef_2 : Prop := ∀ g, AuxNs1460 fun M => ∀ r, ∃ c : ℕ, ∀ (T : aux_sym_3628 (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, finrankDef_28 M T k X →
  0 < q → q ≤ Y → AuxNs4273 U Y → (∀ w ∈ U, aux_sym_822 (aux_sym_358 T) * aux_sym_4062 w ∈ aux_sym_9204 ℝ U) → aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀) ∈ aux_sym_9204 ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : AuxNs4330 r ℤ, AuxNs2332 χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * aux_decl_399 T (aux_sym_8277 q v₀)).trace)
  ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    complexDef_631 ![1, β] ≤ (Y + 2) ^ c * (complexDef_631 (aux_sym_638 (co M T)) + 1)
def AuxNs335 : Prop := ∀ g r m, ∃ c : ℕ, ∀ τ ∈ aux_sym_5808 g, ∀ (v : aux_sym_2832.aux_sym_8656 g r ℝ) (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ aux_sym_345 (ψ l) ∈ aux_sym_2859.aux_decl_845 (-aux_sym_822 τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  aux_sym_2859.aux_decl_845 (-aux_sym_822 τ) ⊆ Submodule.span ℚ (Set.range fun l => aux_sym_345 (ψ l)) →
  AuxNs297 (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (aux_sym_345 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ AuxNs4273 U ((X + 2) ^ c) ∧
    submoduleSumDef_5 τ v (aux_sym_8277 q v₀) U
def aux_sym_2246 : Prop := ∀ g r, ∃ c : ℕ, ∀ (U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (X : ℕ), AuxNs4273 U X → ∃ χ : Fin (r * r) → AuxNs4330 r ℤ,
  (∀ l, AuxNs2332 (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : aux_sym_3628 r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    AuxNs297 (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : AuxNs4330 r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ AuxNs4273 L ((Y + 2) ^ c) ∧ traceSubmoduleComplexDef_3 s U (aux_sym_8277 q s₀) L
def auxDef_5177 : Prop := ∀ g r, ∀ T ∈ aux_sym_10858 g r, ∀ v₀ U s₀ L, submoduleSumDef_5 (aux_sym_358 T) (aux_sym_4028 T) v₀ U → traceSubmoduleComplexDef_3 (aux_decl_399 T v₀) U s₀ L →
  aux_sym_8668 (aux_sym_175 1 v₀ s₀) (aux_sym_2832.aux_decl_364 T) (mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) U L)
def aux_sym_5865 : Prop := ∀ g r (τ : aux_sym_3628 g) 𝔩 (U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) L, AuxNs85 𝔩 τ → AuxNs2322 (aux_sym_9078.aux_decl_364 τ) U L → ∀ A,
  A ∈ (mk true (aux_sym_9078.aux_decl_364 τ) U L).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | auxDef_2505 A} ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L,
    A = aux_sym_241 c a v S ∧ aux_sym_2941 a ∧ (∃ b ∈ 𝔩, a - b ∈ aux_sym_2859.aux_decl_845 (-aux_sym_822 τ)) ∧ ∀ w ∈ U, a * w ∈ U
def submoduleDef_125 : Prop := ∀ g r, ∃ c : ℕ, ∀ (𝔩 𝔢 : Submodule ℚ (AuxNs196 g ℚ)) (U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ) (s₀ : AuxNs4330 r ℤ) (𝔥 : Lie (g + r)), AuxNs4273 𝔩 X → AuxNs4273 𝔢 X → AuxNs4273 U X → AuxNs4273 L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q' s₀) * A *
    (aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q' s₀))⁻¹ = aux_sym_241 c a v S ∧ aux_sym_2941 a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  AuxNs4273 𝔥.toSubmodule ((X + 2) ^ c)
def aux_sym_604 : Prop := ∀ g (c : ℝ), 0 < c → AuxNs1460 fun M => ∀ r, ∃ e : ℕ, ∀ (T : aux_sym_3628 (g + r)) k (X : ℕ), auxDef_12497 c T → finrankDef_28 M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ) (U : _), AuxNs85 𝔩 (aux_sym_358 T) ∧ aux_sym_2859.aux_sym_270 (aux_sym_7320.aux_sym_212 𝔩) ((X + 2) ^ e) ∧
    aux_sym_2859.aux_sym_270 (aux_sym_2859.aux_decl_845 (-aux_sym_822 (aux_sym_358 T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    AuxNs4273 U ((X + 2) ^ e) ∧ submoduleSumDef_5 (aux_sym_358 T) (aux_sym_4028 T) (aux_sym_8277 q v₀) U

structure Ext : Prop where
  fr : aux_sym_7320.Frame
  aux_sym_2616 : aux_sym_2859.aux_sym_10335
  aux_sym_1912 : aux_sym_2859.aux_sym_5345
  aux_sym_2765 : auxDef_11792 ∧ auxDef_12460 ∧ auxDef_13014 ∧ auxDef_11251 ∧ finrankComplexIInfDef ∧ auxDef_8349 ∧ finrankComplexDef_5
  aux_sym_9096 : submoduleSumDef_6
  b : auxDef_11671 ∧ aux_sym_10729 ∧ auxDef_9967 ∧ auxDef_1748 ∧ aux_sym_7922 ∧ aux_sym_5553
  aux_sym_7594 : auxDef_5661 ∧ matrixRingHomComplexDef_8 ∧ auxDef_2911
def auxDef_7860 : Prop := Ext → finrankDef_54
def auxDef_12371 : Prop := Ext → auxDef_144
def auxDef_12466 : Prop := Ext → aux_sym_10769 → auxDef_5618 → aux_sym_5841
def auxDef_11239 : Prop := Ext → auxDef_2726
def auxDef_5494 : Prop := Ext → numberFieldFinrankFinsetDef_15
def auxDef_1569 : Prop := Ext → auxDef_6 → AuxNs474 → aux_sym_6067 → auxDef_9991 → aux_sym_5841 → auxDef_2726 → numberFieldFinrankFinsetDef_15 → traceFinrankDef_2
def auxDef_735 : Prop := Ext → auxDef_6 → AuxNs474 → aux_sym_10678 → aux_sym_6067 → AuxNs4059 → AuxNs189 → finrankDef_59 → aux_sym_10087 → finrankDef_54 → auxDef_144 → AuxNs335 → aux_sym_604
def auxDef_10745 : Prop := Ext → auxDef_6 → AuxNs474 → numberFieldFinrankComplexDef_7 → traceFinrankDef_2 → aux_sym_2246 → auxDef_5177 → aux_sym_5865 → submoduleDef_125 → aux_sym_604 → auxDef_1879
def auxDef_6193 : Prop := Ext → aux_sym_5865 → finrankDef_41

end aux_sym_2832.aux_sym_2594
