import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.NumberField.NumberFieldPadicMvpolyLe
import Proofs.MvPolynomial.MvpolyPolyMatrix246
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4961
open aux_sym_6671 aux_sym_3065
open aux_sym_6671.Top (auxDef_13952 AuxNs3660)
open aux_sym_10278 (AuxNs363)
def aux_sym_2926 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def aux_sym_3268 {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
def aux_decl_819 {X : Prop} {α β γ : Type} {P : α → β → γ → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : aux_sym_10109) (D D' : AuxStruct54) (U₀ : aux_sym_5898 D.n) (h_step_45381 : aux_sym_5898 D'.n) (n f R : ℕ)

def auxDef_963 := aux_sym_2926 fun h : E.aux_sym_8136 => h
def auxDef_10167 := aux_sym_2926 fun h : aux_sym_9078.aux_sym_6091.auxDef_2625 => h
def auxDef_10054 := aux_sym_2926 fun h => aux_sym_2639.AuxNs3977.aux_lem_31456 h n
def complexDef_350 : Prop := ∀ n (ε : aux_sym_5046 n ℂ), aux_sym_2926 (fun h => B.mvpoly_complex_ne_zero_lem_13 h ε) (2 * n ^ 2)
def auxDef_574 := aux_sym_3268 fun h : aux_sym_2639.auxDef_3853 S ∧ auxDef_13952 D => h.1 D h.2
def auxDef_11365 := aux_sym_2926 fun h : aux_sym_2902.aux_sym_5618 => h D
def auxDef_2196 (r₀ : ℕ) [Fact r₀.Prime] := aux_decl_819 fun h : AuxNs2424.auxDef_591 S ∧ auxDef_13952 D ∧ 2 < r₀ => h.1 D h.2.1 r₀ h.2.2
def primeDef_32 (r₀ : ℕ) [Fact r₀.Prime] := aux_sym_3268 fun h : aux_sym_4504.auxDef_12506 S ∧ aux_sym_3416 ∧ auxDef_13952 D ∧ Lie.AuxNs46 D.L ∧ 2 < r₀ => h.1 h.2.1 D h.2.2.1 h.2.2.2.1 r₀ h.2.2.2.2
def auxDef_1026 (C : ℕ) : Prop := ∀ x ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∀ U N, D.aux_sym_5787 U (aux_sym_47 γ x) → D.AuxNs313 U N →
  ∃ v, D.AuxNs244 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ)
def aux_sym_1601 : Prop := D.n ≤ R ∧ ∀ i j k, (D.L.c i j k).natAbs ≤ R
def auxDef_150 : Prop := aux_sym_6058 R ∧ (∃ c ≤ R, auxDef_963 c) ∧ ∃ c ≤ R, auxDef_10167 c
structure AuxStruct101 : Prop where
  aux_sym_10991 : AuxNs3660 D U₀
  sz : aux_sym_1601 D R
  aux_sym_5355 : (S.C D).r 3 ≤ R ∧ aux_sym_1701 R ((S.C D).ζ 3)
  aux_sym_5212 : ∃ c ≤ R, ∃ n ≤ R, auxDef_574 S D c n
  aux_sym_3262 : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ aux_sym_4713 U₀ → AuxNs2521.aux_sym_10453 D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, aux_sym_1701 R ζ ∧ auxDef_2196 S D r₀ c c' ζ) ∧ (AuxNs363 D → ∃ c, ∃ c' ≤ R, primeDef_32 S D r₀ c c')
def auxDef_3907 : Prop := AuxNs363 D ∧ (∃ c ≤ R, auxDef_11365 D c) ∧ (∃ C ≤ R, auxDef_1026 D C) ∧ ∃ c ≤ R, auxDef_10054 (1 + D.n + D.n) c

def auxDef_13440 := aux_sym_2926 fun h : E.auxDef_5558 => h n
def primeDef_178 (l : ℕ) [Fact l.Prime] := aux_sym_2926 fun h : E.matrixLinearMapSubgroupDef => h n l
def auxDef_4725 := aux_sym_2926 fun h : aux_sym_6929.auxDef_2625 => h n
def auxDef_4548 := aux_sym_2926 fun h : E.numberFieldFinrankLogDef_52 S => h D
def auxDef_2140 := aux_sym_2926 fun h : E.auxDef_1748 S => h D
def auxDef_648 := aux_sym_2926 fun h : auxDef_1838 => h
def primeDef_82 (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) := aux_sym_2926 fun h : mvpolyMatrixRingHomDef_6 => h κ l d s
def auxDef_5888 := aux_sym_2926 fun h : auxDef_3310 S ∧ auxDef_13952 D ∧ auxDef_13952 D' => h.1 D D' h.2.1 h.2.2
def auxDef_10694 := aux_sym_2926 fun h : complexDef_482 => h D
def auxDef_4389 := aux_decl_819 fun h : finrankComplexLogDef S ∧ AuxNs3660 D U₀ => h.1 D U₀ h.2
def auxDef_2381 := aux_sym_2926 fun h : auxDef_3040 => h D
def auxDef_12718 := aux_sym_2926 fun h : aux_sym_8992 => h D
def auxDef_2248 := aux_sym_3268 fun h : auxDef_7493 S ∧ AuxNs3660 D U₀ ∧ AuxNs363 D => h.1 D U₀ h.2.1 h.2.2
def auxDef_2133 := aux_sym_2926 fun h : AuxNs406 => h n
def auxDef_8190 := aux_sym_2926 fun h : aux_sym_9778 => h D
def auxDef_6844 := aux_sym_2926 fun h : aux_sym_8900 => h D
def auxDef_1835 := aux_sym_2926 fun h : aux_sym_3065.auxDef_13518 S => h D
def auxDef_543 := aux_sym_2926 fun h : aux_sym_3065.auxDef_2625 S => h f D
def auxDef_12931 := aux_sym_2926 fun h : auxDef_12822 S => h D' D

def auxDef_11189 := aux_sym_2926 fun h : aux_sym_2639.aux_sym_6736 S ∧ AuxNs3660 D U₀ => h.1 D U₀ h.2
def auxDef_1725 := aux_sym_2926 fun h : aux_sym_2639.auxDef_4043 S ∧ AuxNs3660 D U₀ ∧ AuxNs363 D ∧ AuxNs3660 D' h_step_45381 => h.1 f D U₀ D' h_step_45381 h.2.1 h.2.2.1 h.2.2.2
def auxDef_1819 : Prop := ∀ D U₀ R, auxDef_150 R → AuxStruct101 S D U₀ R → ∃ c ≤ A 300 R, auxDef_11189 S D U₀ c
def auxDef_13647 : Prop := ∀ D D' U₀ h_step_45381 f R, auxDef_150 R → AuxStruct101 S D U₀ R → auxDef_3907 D R → AuxStruct101 S D' h_step_45381 R → f ≤ R → ∃ c ≤ A 300 R, auxDef_1725 S D D' U₀ h_step_45381 f c
def auxDef_1184 : Prop := F.aux_sym_3085 → F.aux_sym_3740 → F.AuxNs5713 → F.aux_sym_11004 → auxDef_12687 → auxDef_1901 → aux_sym_2902.aux_sym_5618 → AuxNs2424.auxDef_6416 → aux_sym_9078.aux_sym_6091.auxDef_3853 → complexDef_350 →
  ∀ S, aux_sym_2639.Ext S → aux_sym_2639.primeDef_49 S → aux_sym_2639.finrankSubmoduleLinearMapDef_2 → auxDef_1819 S ∧ auxDef_13647 S
end aux_sym_4729.AuxNs4961
