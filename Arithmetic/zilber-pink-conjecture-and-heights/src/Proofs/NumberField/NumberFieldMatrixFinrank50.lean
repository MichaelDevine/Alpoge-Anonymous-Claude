import Proofs.NumberField.NumberFieldDerivationMvpoly66
import Proofs.MvPolynomial.MvpolyMatrixDet215

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H Matrix
open Module (finrank)
open Height (logHeight₁)
def complexCardDef_3 : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℂ) (f : ℕ → ℕ) (s : ℕ), aux_sym_6058 s → (∀ n, aux_sym_3620.aux_sym_8248 3 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, AuxNs893.H.aux_sym_6412 x ∅ ∅ (aux_sym_3620.aux_sym_8248 1 (f^[i] s)) (f^[i + 1] s) I p
def auxDef_9219 : Prop := ∀ (k : AuxStruct297) [NumberField k] (s R : ℕ) (w : Fin s → k) (z : k), aux_sym_6058 R → s ≤ R → AuxNs4661 R w z →
  logHeight₁ z ≤ A 1 R * (∑ a, logHeight₁ (w a) + finrank ℚ k)
def auxDef_4029 : Prop := AuxNs893.H.numberFieldPlaceMvpolyDef_36 (aux_sym_3620.aux_sym_8248 20) → auxDef_9219 → complexDef_104 → auxDef_6252 → auxDef_6351 → mvpolyPolyComplexDef_24 → auxDef_1254 → derivationMvpolyCardDef → complexDef_655
section
variable (D : AuxStruct54) (R b : ℕ)
def auxDef_6640 : Prop := ∀ q ≤ R, 0 < q → ∀ α, aux_sym_8996 D q α → ∃ γ ∈ D.aux_sym_5807 3, AuxNs4330 b (aux_sym_5088 γ * α)
def auxDef_9996 : Prop := ∀ q ≤ R, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ), M + a ≤ b ∧ 𝒜 0 = 1 ∧ AuxNs5727 M 𝒜 ∧ (∀ i, AuxNs4330 b (𝒜 i)) ∧
  ∀ α, aux_sym_8996 D q α → ∃ i, ∃ δ ∈ D.aux_sym_5807 3, α = aux_sym_5088 δ * 𝒜 i
variable {D}
def numberFieldFinrankDef_84 (C : D.AuxNs171) (c : ℕ) : Prop := ∀ y (k : AuxStruct297) [NumberField k] (r : ℝ), C.AuxStruct101 k y → aux_sym_644 C k y r →
  C.AuxNs211 k y ((finrank ℚ k + 2) ^ c * (r + 1))
end
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_8739 := aux_sym_3388.AuxNs1431 F auxDef_6640
def auxDef_5734 := aux_sym_3388.AuxNs1431 F auxDef_9996
def auxDef_3848 : Prop := ∀ D R, aux_sym_2788 D R → ∃ c, aux_decl_639 (S.C D) c F (F R)
def auxDef_7254 : Prop := ∀ D R, aux_sym_2788 D R → numberFieldFinrankDef_84 (S.C D) (F R)
def auxDef_7551 : Prop := ∀ F, AuxStruct114 F → aux_sym_4729.auxDef_12687 F → aux_sym_3388.auxDef_13782 F → auxDef_8739 (aux_sym_8270 F)
def auxDef_8710 : Prop := ∀ F, AuxStruct114 F → auxDef_8739 F → auxDef_5734 (aux_sym_8270 F)
def auxDef_707 : Prop := ∀ F S, AuxStruct114 F → AuxNs3439 F S → aux_sym_4729.auxDef_12687 F → aux_sym_3388.auxDef_10560 F → aux_sym_3388.auxDef_11976 F → aux_sym_3388.auxDef_11439 F → aux_sym_3388.auxDef_1268 F S → aux_sym_3388.auxDef_5346 F S → aux_sym_3388.auxDef_9166 F S →
  auxDef_5734 F → auxDef_3848 (aux_sym_8270 F) S
def auxDef_13635 : Prop := aux_sym_7072 → ∀ F S, AuxStruct114 F → auxDef_3848 F S → auxDef_7254 (aux_sym_8270 (aux_sym_17 (aux_sym_8270 F))) S
end aux_sym_4729.Z
