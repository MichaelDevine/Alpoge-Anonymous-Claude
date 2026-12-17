import Proofs.Complex.ComplexCard
import Proofs.Complex.PrimeComplex2
import Proofs.Complex.PrimeComplex3
import Proofs.General.AuxLemmas1477
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
import Proofs.IntermediateField.IntermediateFieldMatrixTrace2
import Proofs.Galois.GaloisIntermediateFieldMatrix
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix10
import Proofs.MvPolynomial.MvpolyMatrixTrace7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs619
open aux_sym_6671 AuxNs4961
open aux_sym_6671.Top (AuxNs3660)
open aux_sym_9078 (aux_sym_6975)
variable (S : aux_sym_10109) (D : AuxStruct54) (U₀ : aux_sym_5898 D.n) (g R : ℕ)

def auxDef_6674 := aux_sym_2926 fun h : E.auxDef_9023 S => h D
def auxDef_9741 : Prop := (∃ c ≤ R, auxDef_6674 S D c) ∧ (∃ c ≤ R, auxDef_4548 S D c) ∧ (∃ c ≤ R, auxDef_2140 S D c) ∧ (∃ c ≤ R, auxDef_648 c) ∧
  ∃ c ≤ R, primeDef_82 (Fin D.n) 3 (2 * D.n ^ 2) 1 c
def auxDef_13896 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := aux_sym_2926 fun h : aux_sym_9078.aux_sym_7618 ∧ 0 < c => h.1 κ c h.2
structure aux_sym_4990 : Prop where
  io : Fintype.card (aux_sym_6975 g) ≤ R
  aux_sym_5807 : ∃ M ≤ R, 0 < M ∧ 12 ∣ M ∧ (∃ c 𝒯, aux_sym_9078.Base g M c 𝒯) ∧ aux_sym_9078.ringHomComplexDef_52 g M ∧
    ∃ a ≤ R, ∃ b ≤ R, aux_sym_3268 (fun h : aux_sym_9078.subfieldComplexDef_12 ⊥ M (aux_sym_9078.aux_sym_5808 g) => h) a b
  aux_sym_407 : ∃ e ≤ R, aux_sym_2926 (fun h : aux_sym_9078.auxDef_9569 => h g) e
  red : ∃ c₀ c₁ c₂ C : ℝ, aux_sym_2926 (fun h : aux_sym_9078.auxDef_12687 => h g) c₀ ∧ aux_sym_2926 (fun h : aux_sym_9078.aux_sym_448 ∧ 0 < c₀ => h.1 g c₀ h.2) c₁ ∧
    aux_sym_2926 (fun h : aux_sym_9078.AuxNs238 ∧ 0 < c₁ => h.1 (aux_sym_6975 g) c₁ h.2) c₂ ∧ auxDef_13896 (aux_sym_6975 g × aux_sym_6975 g) (min c₁ c₂ ^ 2) C ∧ C ≤ R
def auxDef_2420 : Prop := ∀ g R, aux_sym_6058 R → g ≤ R → aux_sym_4990 g (A 9 R)

def auxDef_7109 := aux_sym_2926 fun h : Top.auxDef_6147 S ∧ AuxNs3660 D U₀ => h.1 D U₀ h.2
def auxDef_6147 (F : ℕ → ℕ) : Prop := ∀ D U₀ R, aux_sym_6058 R → AuxStruct101 S D U₀ R → auxDef_9741 S D R → ∃ c ≤ F R, auxDef_7109 S D U₀ c
structure aux_sym_4940 : Prop where
  aux_sym_4870 : aux_sym_9078.F.ringHomSubfieldComplexDef_3 ∧ aux_sym_9078.AuxNs382 ∧ aux_sym_9078.AuxNs459 ∧ aux_sym_9078.aux_sym_1764 ∧ aux_sym_9078.aux_sym_3740 ∧ aux_sym_9078.aux_sym_10759 ∧ aux_sym_9078.AuxNs5713 ∧ aux_sym_9078.AuxNs5361 ∧ aux_sym_9078.aux_sym_11004 ∧ aux_sym_9078.aux_sym_9301 ∧ aux_sym_9078.auxDef_369 ∧ aux_sym_9078.auxDef_7294 ∧ aux_sym_9078.auxDef_798 ∧
    aux_sym_9078.aux_sym_7320.auxDef_7556 ∧ aux_sym_2859.auxDef_11752 ∧ aux_sym_2859.aux_sym_5369
  xs : F.aux_sym_3740 ∧ F.AuxNs5713 ∧ auxDef_2904 ∧ auxDef_10135 ∧ aux_sym_2902.auxDef_10222 ∧ aux_sym_2902.aux_sym_3388 ∧ aux_sym_4958.auxDef_11765 ∧ aux_sym_3199.auxDef_1551 S ∧ aux_sym_3199.aux_sym_8992 S
  e : aux_sym_3065.mvpolyMatrixRingHomDef_6 ∧ aux_sym_2639.mvpolyMatrixAevalDef ∧ aux_sym_3065.auxDef_146 ∧ (E.aux_sym_8136 → aux_sym_3065.auxDef_1838) ∧ aux_sym_3065.numberFieldFinrankDef_77 ∧ aux_sym_3065.primeDef_80 ∧ aux_sym_2639.auxDef_13449 ∧ aux_sym_3065.submoduleComplexFinsetDef_5 ∧ aux_sym_3065.complexDef_482 ∧ aux_sym_3065.auxDef_1862 ∧ aux_sym_2639.Ext S
def auxDef_4015 : Prop := K.auxDef_9620 → complexDef_350 → auxDef_2420 → ∀ S, aux_sym_4940 S → ∀ F, AuxStruct114 F → aux_sym_7725.AuxNs488 F → auxDef_6147 S (aux_sym_8270 F)
end aux_sym_4729.AuxNs619
