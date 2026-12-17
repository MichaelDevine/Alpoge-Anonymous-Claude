import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly111

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54

def aux_decl_230 {n : ℕ} (F : Type) [Field F] [CharZero F] (a : aux_sym_3583 n ℚ) : aux_sym_3583 n F := fun i => (a i : F)
def auxDef_11078 {n : ℕ} (F : Type) [Field F] [CharZero F] (U : aux_sym_5898 n) : Submodule F (aux_sym_3583 n F) :=
  Submodule.span F ((fun x i => (x i : F)) '' (U : Set (aux_sym_3583 n ℚ)))
def auxDef_12477 : Prop := ∀ (D : AuxStruct54), ∀ y ∈ D.X, ∀ d δ (F : Type) [Field F] [CharZero F], AuxNs6498.aux_sym_10430 D D d δ → AuxNs6498.aux_sym_79 δ y = y →
  AuxNs2435 D.L (δ.map (Rat.cast : ℚ → F)) → (∀ m : ℕ, 0 < m → ∀ a b, δ ^ m *ᵥ a = a → δ ^ m *ᵥ b = b → ad D.L ℚ a *ᵥ b = 0) →
  ∃ 𝔱, AuxNs6081 D 𝔱 y ∧ ∀ m : ℕ, 0 < m → (∀ a, δ ^ m *ᵥ a = a ↔ a ∈ 𝔱) ∧ ∀ x, ∃ a ∈ 𝔱, ∃ z, x = a + (δ ^ m - 1) *ᵥ z
def subringDef_7 : Prop := ∀ n l (H : aux_sym_7836.AuxNs4060 n l), aux_sym_5566.Std H → ∀ (F : Type) [Field F] [CharZero F], ∀ t ∈ aux_sym_5566.T H (⊤ : Subring F),
  (∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → t i i ^ m ≠ 1) → ∀ g ∈ aux_sym_5566.G H ⊤ (⊤ : Subring F), g * t = t * g → g ∈ aux_sym_5566.T H ⊤
def auxDef_5186 : Prop := ∀ (D : AuxStruct54) 𝔱 x, AuxNs6081 D 𝔱 x → ∃ t ∈ 𝔱, ∀ (F : Type) [Field F] [CharZero F] (g : aux_sym_5046 D.n F), Lie.AuxNs120 D.L g →
  (∀ a ∈ 𝔱, g *ᵥ aux_decl_230 F a = aux_decl_230 F a) → g ∈ Algebra.adjoin F {ad D.L F (aux_decl_230 F t)}
def auxDef_12510 : Prop := ∀ (D : AuxStruct54) U y 𝔱 x ρ, D.aux_sym_7570 U y → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → AuxNs6081 D 𝔱 x → AuxNs742 D 𝔱 ρ →
  (∀ m : ℕ, 0 < m → ∀ a, ρ ^ m *ᵥ a = a → a ∈ 𝔱) → ∀ (F : Type) [Field F] [CharZero F] (a g : aux_sym_5046 D.n F), Lie.AuxNs120 D.L a →
  ρ.map Rat.cast * a = a * g → (∀ z ∈ U, g *ᵥ aux_decl_230 F z ∈ auxDef_11078 F U) → ∀ z ∈ 𝔱, a⁻¹ *ᵥ aux_decl_230 F z ∈ auxDef_11078 F U
def auxDef_12765 : Prop := ∀ (D : AuxStruct54) (F : Type) [Field F] [CharZero F] (g A : aux_sym_5046 D.n F) (h : aux_sym_3583 D.n F), AuxNs2435 D.L g → aux_sym_8373 (ad D.L F h) →
  (∀ b b', ad D.L F h *ᵥ b = 0 → ad D.L F h *ᵥ b' = 0 → ad D.L F b *ᵥ b' = 0) → ad D.L F h * A = 0 →
  (∀ v, (g - 1) ^ D.n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) → ∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L F a *ᵥ b = 0
def primeNormDef : Prop := ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime] (g : aux_sym_5046 D.n ℚ_[l]), 2 < l → Lie.AuxNs120 D.L g →
  (∀ i j, ‖(g - 1) i j‖ ≤ ‖(l : ℚ_[l])‖ ∧ ‖g⁻¹ i j‖ ≤ 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[l] {g} ∧
    ∀ z, ad D.L _ a *ᵥ z = 0 ↔ g *ᵥ z = z
def auxDef_6238 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y u U, C.AuxNs1714 σ y y u → D.aux_sym_7570 U y → AuxNs339 u U U

end aux_sym_6671.aux_sym_4504
