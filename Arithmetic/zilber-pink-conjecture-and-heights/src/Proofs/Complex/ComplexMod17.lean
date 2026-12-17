import Proofs.NumberField.NumberFieldMvpolyMatrix127
import Proofs.Matrix.MatrixComplexNormLe5

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.R
open aux_sym_6671 aux_sym_6671.H aux_sym_4729 aux_sym_4729.AuxNs4961
open aux_sym_4729.H (aux_sym_1382 aux_sym_3535 auxDef_11365)
variable (S : aux_sym_10109) (D : AuxStruct54)
def auxDef_9877 := aux_sym_2926 fun h : AuxNs1671.primeDef_188 => h D
def auxDef_12266 (c₀ : ℕ) (d : Type) [Fintype d] := aux_sym_2926 fun h : AuxNs1671.R.auxDef_11478 => h D c₀ d
def auxDef_13753 := aux_sym_2926 fun h : AuxNs1671.numberFieldDef_88 S => h D
variable {D} (C : D.AuxNs171) (ζ : ℂ)
def auxDef_3564 (m n : ℕ) := aux_sym_2926 fun h : AuxNs1671.R.aux_sym_3085 ∧ aux_sym_2361 C ζ ∧ H.AuxNs6837 C => h.1 D C ζ h.2.1 m n h.2.2
def auxDef_6982 (m₀ m c₁ : ℕ) := aux_sym_2926 fun h : AuxNs1671.R.auxDef_6581 ∧ aux_sym_2361 C ζ ∧ H.AuxNs6837 C ∧ H.auxDef_11379 C ζ m₀ ∧ auxDef_2716 C =>
  h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2.1 h.2.2.2.2
def auxDef_5795 (t : Bool) (m₀ : ℕ) := aux_sym_3268 fun h : AuxNs1671.R.AuxNs2056 t ∧ aux_sym_2361 C ζ => h.1 D C ζ h.2 m₀
def auxDef_4500 : Prop := ∀ D R c₀ (d : Type) [Fintype d], aux_sym_1382 D R → c₀ ≤ R → ∃ c ≤ A 200 R, auxDef_12266 D c₀ d c
def auxDef_11346 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) ζ R m n, aux_sym_3535 R C ζ → m ≤ R → n ≤ R → ∃ c ≤ A 260 R, auxDef_3564 C ζ m n c
def auxDef_12792 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) ζ R m₀ m c₁, aux_sym_3535 R C ζ → auxDef_2716 C → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, auxDef_11365 C ζ m₀ c) →
  ∃ c ≤ A 320 R, auxDef_6982 C ζ m₀ m c₁ c
def auxDef_6252 (t : Bool) : Prop := auxDef_8836 fun _ C ζ => ∀ m₀ R, AuxNs2420.aux_sym_3535 C ζ R → m₀ ≤ R → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ auxDef_5795 C ζ t m₀ m c
def auxDef_4405 : Prop := ∀ (S : aux_sym_10109) D ζ R m₀, aux_sym_3535 R (S.C D) ζ → auxDef_2716 (S.C D) → m₀ ≤ R → (∃ c ≤ R, auxDef_11365 (S.C D) ζ m₀ c) →
  ∃ c ≤ A 360 R, auxDef_13753 S D c
end AuxNs5875.R
