import Proofs.Matrix.MatrixDetTraceDefs
import Proofs.Matrix.MatrixDetTrace6

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671

variable {n : ℕ}

def aux_decl_221 (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def aux_sym_8744 (L : MatrixSumStruct n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) :=
  {x | ad L R (aux_decl_221 R w) *ᵥ x = (k : R) • x}

structure aux_sym_2482 (n : ℕ) where
  L : MatrixSumStruct n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : ad L ℚ w * (ad L ℚ w - 1) * (ad L ℚ w - 2) = 0
  aux_sym_5619 : ∀ x ∈ aux_sym_8744 L w ℚ 0, x ⬝ᵥ aux_sym_9261 L ℚ *ᵥ w = 0 → ∀ s ∈ aux_sym_8744 L w ℚ 2, ad L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ aux_sym_8744 L w ℚ 2

variable (D : aux_sym_2482 n)

def AuxNs94 (J : Fin n → ℝ) : Prop :=
  J ∈ aux_sym_8744 D.L D.w ℝ 0 ∧
  (∀ x ∈ aux_sym_8744 D.L D.w ℝ 0, (ad D.L ℝ J ^ 3) *ᵥ x = -(ad D.L ℝ J *ᵥ x) ∧ (x ≠ 0 → x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_decl_221 ℝ D.w = 0 →
    x ⬝ᵥ (aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ aux_sym_8744 D.L D.w ℝ 1, ((4 : ℝ) • ad D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ aux_sym_8744 D.L D.w ℝ 2, ad D.L ℝ J *ᵥ s = 0

def aux_sym_8060 : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, AuxNs94 D J ∧ v ∈ aux_sym_8744 D.L D.w ℝ 1 ∧ s ∈ aux_sym_8744 D.L D.w ℂ 2 ∧
    μ = ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def aux_sym_94 : Set (Fin n → ℂ) := connectedComponentIn (aux_sym_8060 D) μ₀

def aux_sym_3558 : ℕ := n - (ad D.L ℂ μ₀ + 1).rank

abbrev aux_sym_2504 := Fin n → Fin (aux_sym_3558 D μ₀) → ℂ

def AuxNs564 (μ : Fin n → ℂ) (B : aux_sym_2504 D μ₀) : Prop :=
  μ ∈ aux_sym_94 D μ₀ ∧ (ad D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧ (Matrix.of B).rank = aux_sym_3558 D μ₀

def auxDef_4889 (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * ad D.L ℝ x = ad D.L ℝ (a *ᵥ x) * a) ∧ (∀ s ∈ aux_sym_8744 D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' aux_sym_94 D μ₀ = aux_sym_94 D μ₀

def AuxNs326 (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, auxDef_4889 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, auxDef_4889 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure AuxNs2025 (k : ℕ) (χ : Fin n → ℚ) (f : aux_sym_2504 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, AuxNs564 D μ₀ μ B}
  wt : ∀ μ B, AuxNs564 D μ₀ μ B → ∀ g : Matrix (Fin (aux_sym_3558 D μ₀)) (Fin (aux_sym_3558 D μ₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, AuxNs564 D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ aux_sym_8744 D.L D.w ℂ 2, ∀ μ B, AuxNs564 D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = aux_sym_2832.aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, AuxNs564 D μ₀ μ B → ∃ C : ℝ, ∀ a, auxDef_4889 D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def aux_sym_4531 : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → aux_sym_2504 D μ₀ → ℂ),
    (∀ χ ∈ s, AuxNs2025 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, AuxNs564 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def Eqv (μ μ' : Fin n → ℂ) : Prop := ∃ γ ∈ Γ, ∃ s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (Fin n → ℚ)),
  μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad D.L ℂ s)) *ᵥ μ

def aux_sym_108 (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ aux_sym_94 D μ₀ | μ ∈ aux_sym_2832.submoduleDef_84 ℂ (U : Set (Fin n → ℚ))}

def AuxNs5216 (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (aux_sym_108 D μ₀ U).Nonempty ∧ S = aux_sym_2832.aux_decl_443 (Eqv D Γ) (aux_sym_108 D μ₀ U)

def auxDef_11364 : Prop :=
  ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ aux_sym_8060 D → AuxNs326 D μ₀ Γ →
    aux_sym_2832.AuxNs6434 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) (AuxNs5216 D μ₀ Γ) (Eqv D Γ) (aux_sym_3558 D μ₀ - Module.finrank ℚ D.u)

end AuxNs1671
