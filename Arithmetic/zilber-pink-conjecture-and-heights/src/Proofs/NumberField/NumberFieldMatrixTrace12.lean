import Proofs.General.CardOptionLe
import Proofs.Matrix.MatrixTraceFinrank15
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open aux_sym_9078
def AuxStruct77 (g M : ℕ) : Prop := ∃ c 𝒯, aux_sym_2832.aux_sym_8606 g M c 𝒯
def auxDef_4536 : Prop := ∀ g R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ aux_sym_3620.E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ)
end aux_sym_2832.aux_sym_6662
section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def aux_sym_6662.submoduleCardSumDef_2 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
end aux_sym_2832
end
section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex NumberField
open aux_sym_2859 (aux_sym_2758 aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_8435 auxDef_13887 aux_sym_8482 aux_sym_5497 Dual)
def sumDef_161 : Prop := ∃ e : ℕ, e ≤ 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), aux_sym_9112 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
end aux_sym_2832.aux_sym_7288
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_decl_224 aux_sym_10014 aux_sym_9860 auxDef_1879 finrankDef_41 auxDef_6 aux_sym_10769 aux_sym_10678 auxDef_3761)
open aux_sym_9078.aux_sym_7320 (AuxStruct101 AuxNs211 AuxNs85)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def sumDef_145 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ e : ℕ, e ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ aux_sym_10858 g r, ∀ c₀, aux_sym_9136 M (aux_sym_358 T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : aux_sym_6975 g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![aux_sym_2124 T (aux_sym_2859.aux_sym_53 N x) m / aux_sym_9136 M (aux_sym_358 T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * aux_sym_638 (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def numberFieldFinrankFinsetDef_21 : Prop := ∀ g r M, 0 < M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, aux_sym_4831 k σ → ∃ u, RingHomComplexStruct2 σ T T u) → ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, aux_sym_2124 T (aux_sym_2859.aux_sym_53 N x) m / aux_sym_9136 M (aux_sym_358 T) c₀ ∈ k'
def traceFinrankDef : Prop := ∀ g, ∀ M, aux_sym_6662.AuxStruct77 g M → ∀ r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (T : aux_sym_3628 (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, finrankDef_28 M T k X →
  0 < q → q ≤ Y → AuxNs4273 U Y → (∀ w ∈ U, aux_sym_822 (aux_sym_358 T) * aux_sym_4062 w ∈ aux_sym_9204 ℝ U) → aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀) ∈ aux_sym_9204 ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : AuxNs4330 r ℤ, AuxNs2332 χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * aux_decl_399 T (aux_sym_8277 q v₀)).trace)
  ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    complexDef_631 ![1, β] ≤ (Y + 2) ^ c * (complexDef_631 (aux_sym_638 (co M T)) + 1)
end aux_sym_2832.aux_sym_2594
end
section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_13032 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
def auxDef_12811 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (X : ℕ) (ε : AuxNs196 g ℚ), aux_sym_10453 X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, aux_sym_10453 ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : aux_sym_6975 g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def auxDef_14220 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧
  ∀ (α : AuxNs196 (g + r) ℚ) D, aux_decl_405 α → aux_sym_10647 D α → ∃ γ, AuxNs3229 γ ∧ aux_sym_10453 ((D + 2) ^ c) (aux_sym_345 γ.1 * α)
def auxDef_3982 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 7 R₀ ∧
  ∀ (α α' : AuxNs196 (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', aux_decl_405 α → aux_decl_405 α' → aux_sym_10647 D α →
  aux_sym_10647 D α' → aux_sym_9860 𝔲 → auxDef_11161 𝔲 Y T T' → auxDef_11161 𝔲 ((D + Y + 2) ^ c) (complexDef_601 α T) (complexDef_601 α' T')
def traceDef_5 : Prop := ∀ r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 4 R₀ ∧
  ∀ (L : Sub r) (Y : ℕ), aux_sym_9860 L → AuxNs4273 L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → AuxNs4330 r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : AuxNs4330 r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ aux_sym_9204 K L
def submoduleDef_77 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ τ ∈ aux_sym_5808 g, ∀ (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (Y : ℕ), AuxNs4273 B Y →
  (∀ w ∈ B, aux_sym_822 τ * aux_sym_4062 w ∈ aux_sym_9204 ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ AuxNs61 τ D P ∧ ∀ w, w ∈ B ↔ aux_sym_4831 D P w
def matrixSubmoduleDef_10 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 11 R₀ ∧
  ∀ τ ∈ aux_sym_5808 g, ∀ D (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ), AuxNs61 τ D P →
  ∃ (γ : aux_sym_5458 g) (𝔨 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)), aux_sym_9078.aux_sym_7570 𝔨 (aux_sym_47 γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    AuxNs4273 𝔨.toSubmodule ((D + 2) ^ c) ∧ AuxNs4273 B ((D + 2) ^ c) ∧ ∀ w : aux_sym_2832.aux_sym_8656 g r ℚ, aux_sym_345 γ.1 * w ∈ B ↔ aux_sym_4831 D P w
def auxDef_14266 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 12 R₀ ∧
  ∀ σ (T T' : aux_sym_3628 (g + r)) u (Y : ℕ) 𝔨 B L, RingHomComplexStruct2 σ T T' u → submoduleDef_97 Y 𝔨 B L →
  aux_sym_2832.aux_sym_7570 (mk true 𝔨 B L) T → ∃ β D h_step_22272 B', aux_decl_405 β ∧ aux_sym_10647 D β ∧ D ≤ (Y + 2) ^ c ∧ submoduleDef_97 ((Y + 2) ^ c) h_step_22272 B' L ∧
    aux_sym_2832.aux_sym_7570 (mk true h_step_22272 B' L) (complexDef_601 β T')
def auxDef_1620 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ X : ℝ, ∀ T ∈ aux_sym_10858 g r, auxDef_13032 X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ auxDef_8117 Y (h ▸ T : aux_sym_3628 ((g₀ + g₁) + r))
def auxDef_8880 : Prop := ∀ g, ∀ M, aux_sym_6662.AuxStruct77 g M → ∀ r (T : aux_sym_3628 (g + r)) k σ, aux_sym_3755 M T k → aux_sym_2594.aux_sym_4831 k σ → ∃ u, RingHomComplexStruct2 σ T T u
def finrankDef_35 : Prop := ∀ g, ∀ M, aux_sym_6662.AuxStruct77 g M → ∀ r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (T : aux_sym_3628 (g + r)) k α D, aux_sym_3755 M T k → aux_decl_405 α → aux_sym_10647 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ aux_sym_3755 M (complexDef_601 α T) k' ∧
    complexDef_631 (co M (complexDef_601 α T)) ≤ (D + 2) ^ c * (complexDef_631 (co M T) + 1)
def finrankComplexDef_3 : Prop := ∀ g₁, ∀ M, aux_sym_6662.AuxStruct77 g₁ M → ∀ g₀ r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g₀ ≤ R₀ → g₁ ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧
  ∀ T₀ ∈ aux_sym_10858 g₀ r, ∀ T₁ ∈ aux_sym_10858 g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  aux_sym_3755 M (aux_sym_4711 T₀ T₁) k → submoduleDef_97 Y 𝔨 B L → aux_sym_9078.aux_sym_7570 𝔨 (aux_sym_358 T₁) → aux_sym_4028 T₁ ∈ aux_sym_9204 ℝ B → ∃ (S : aux_sym_3628 r) (k' : AuxStruct297), S.IsSymm ∧
    aux_sym_9323 T₁ - S ∈ aux_sym_9204 ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ aux_sym_3755 M (T₀ + aux_sym_161 g₀ S) k' ∧
    complexDef_631 (co M (T₀ + aux_sym_161 g₀ S)) ≤ (Y + 2) ^ c * (complexDef_631 (co M (aux_sym_4711 T₀ T₁)) + 1)
end aux_sym_2832.aux_sym_6662
end
section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 complexExpDef_3 aux_sym_907 aux_sym_81 aux_sym_68 AuxStruct302 AuxNs457 auxDef_9977 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
def numberFieldFinrankRingHomDef_15 : Prop := ∀ g, ∀ M, (∀ a ≤ g, aux_sym_6662.AuxStruct77 a M) → ∀ r, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 14 R₀ ∧
  ∀ (X : ℝ) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, 2 ≤ X →
  aux_sym_7939 M T k y → auxDef_13032 X T → ∃ g₀ < g, ∃ (T₀ : aux_sym_3628 (g₀ + r)) (aux_sym_2540 : Sub r) (k₀ : AuxStruct297) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ aux_sym_7939 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ aux_sym_9860 aux_sym_2540 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' h_step_15948 𝔲 (Y : ℝ), aux_sym_9860 𝔲 → σ (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M → F.AuxNs39 (aux_sym_10858 g r) (aux_sym_2832.co M) σ T T' →
      F.AuxNs39 (aux_sym_10858 g₀ r) (aux_sym_2832.co M) σ T₀ h_step_15948 → auxDef_11161 (𝔲 ⊔ aux_sym_2540) Y h_step_15948 T₀ → auxDef_11161 𝔲 ((X + Y) ^ c) T' T
end aux_sym_2832.aux_sym_7288
end
