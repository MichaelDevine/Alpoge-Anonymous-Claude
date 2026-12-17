import Proofs.NumberField.NumberFieldMatrixDet6
import Proofs.NumberField.NumberFieldMatrixFinrank24
import Proofs.Matrix.MatrixDetTrace2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj Module Matrix
open aux_sym_9078.aux_sym_7320 (AuxStruct297)

def AuxNs4840 {K : aux_decl_563} (χ : AuxNs181 K → aux_sym_6885) : Prop :=
  ∀ s (N : ℕ+) (ζ : aux_sym_335), ζ ^ (N : ℕ) = 1 → s ζ = ζ ^ ((χ s).1 N).val
abbrev aux_sym_5977 {K : aux_decl_563} {A B : AuxNs6036 K} {g g' : ℕ} (Φ : aux_sym_2504 A g) (Φ' : aux_sym_2504 B g') : Prop :=
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)

def auxDef_6581 : Prop := aux_sym_384 fun {K} _ A _ => ∀ e g (Φ : aux_sym_2504 A g) X Y, Real e Φ → (X + 1) ^ (4 * g ^ 2 + 1) ≤ Y →
  (∀ (B : AuxNs6036 K) (Φ' : aux_sym_2504 B B.aux_decl_432), B.aux_decl_432 = A.aux_decl_432 → Real e Φ' → AuxNs199 Φ.L Φ'.L ⊤ X) → AuxNs471 Y A
def auxDef_3581 : Prop := aux_sym_384 fun A B => ∀ g g' (Φ : aux_sym_2504 A g) (Φ' : aux_sym_2504 B g') X, aux_sym_5977 Φ Φ' →
  (aux_sym_5977 Φ' Φ → aux_sym_5977 Φ Φ → aux_sym_3136 Φ.L Φ'.L X → auxDef_218 X A B) ∧ (AuxNs5258 X A B → AuxNs56 X A B)
def AuxNs1939 : Prop := matrixDef_159 → matrixComplexDef_191 → numberFieldFinrankFinsetDef_10 → numberFieldFinrankFinsetDef_8
def numberFieldDef_39 : Prop := ∀ (K : aux_decl_563) [NumberField K], ∃ χ, AuxNs4840 χ ∧
  ∀ (A : AuxNs6036 K) e g (Φ : aux_sym_2504 A g), Real e Φ → aux_sym_7951 χ Φ.L
def auxDef_5186 : Prop := aux_sym_384 fun {K} _ A _ => ∀ e g (Φ : aux_sym_2504 A g) χ E (u : _ →+ Additive (A.AuxStruct13 (e.comp (algebraMap K _)))),
  Real e Φ → AuxNs4840 χ → AuxNs262 χ Φ.L E → complex_deriv_aux u → ∃ P, AuxNs146 u.ker P Φ.L.j ∧ auxDef_9782 u P E
def auxDef_13882 : Prop := aux_sym_384 fun {K} _ A _ => ∀ e g (Φ : aux_sym_2504 A g) Δ, Real e Φ → aux_decl_1001 Φ.L Δ → ∃ k : AuxStruct297, FiniteDimensional ℚ k ∧
  finrank ℚ k ≤ finrank ℚ K * Δ.index ∧ ∀ s : AuxNs181 K, (∀ x, e x ∈ k → s x = x) → s ∈ Δ
def ringHomDef_165 : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* aux_sym_335) (G : auxDef_13863 F) (t : aux_sym_2849 α (aux_sym_7939 i G))
  U, aux_decl_886 t → Dual t t U → auxDef_13552 G ℤ → ∀ a ∈ U, ∃ k : ℤ, a = k • 1
def auxDef_8209 : Prop := aux_sym_384 fun A _ => ∀ g (Φ : aux_sym_2504 A g) M X, g = 1 → 0 < M → M ≤ X → AuxNs5727 Φ.L M → AuxStruct7 Φ.L X → matrixZmodCardDef X A
def auxDef_9883 : Prop := ∀ R X m, aux_sym_3620.aux_sym_6058 R → (∀ n ≤ R, (X + 1) ^ (n ^ 2 + 1) ≤ aux_sym_9569 1 R X) ∧ X * X ^ 4 ≤ aux_sym_9569 1 R X ∧
  aux_sym_3620.E 1 R * X * X ≤ aux_sym_9569 2 R X ∧ aux_sym_3620.E 1 R * X ≤ aux_sym_9569 2 R X ∧
    aux_sym_9569 60 R ((aux_sym_3620.E 1 R * X * (X * m)) ^ 2) ≤ (aux_sym_3620.E 1 R * X * X * m + 2) ^ aux_sym_3620.E 61 R

end aux_sym_9716
