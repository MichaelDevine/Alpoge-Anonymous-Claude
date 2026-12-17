import Proofs.IntermediateField.IntermediateFieldMatrixComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.Complex.DetComplexLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly151
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly43
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly54
import Proofs.MvPolynomial.MvpolyMatrixTrace6
import Proofs.MvPolynomial.MvpolyMatrixSubgroup3
import Proofs.MvPolynomial.MvpolyMatrixSubgroup

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.H
open aux_sym_6671 aux_sym_6671.H aux_sym_6671.aux_sym_4730 AuxNs4961
variable (S : aux_sym_10109) (D : AuxStruct54) (R : ℕ)
def Le (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A j R, P c

def auxDef_2270 := aux_sym_2926 fun h : auxDef_8825 => h D
structure aux_sym_1382 : Prop where
  aux_sym_7269 : aux_sym_6058 R
  sz : AuxNs4961.aux_sym_1601 D R
  aux_sym_3129 : ‖D.y₀‖ ≤ R
  co : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ R
  us : ∃ c ≤ R, auxDef_2270 D c
def auxDef_3109 := aux_sym_2926 fun h : aux_sym_2883 => h D
def auxDef_9814 := aux_sym_2926 fun h : auxDef_12405 => h D
def auxDef_9881 (n : ℕ) := aux_sym_2926 fun h : auxDef_144 => h n
def auxDef_2323 := aux_sym_2926 fun h : AuxNs2308 => h D
def auxDef_7555 := aux_sym_2926 fun h : auxDef_11421 => h D
def auxDef_963 := aux_sym_2926 fun h : aux_sym_4730.aux_sym_8136 => h D
def auxDef_11606 (c₀ : ℕ) := aux_sym_2926 fun h : aux_sym_7279 => h D c₀
def auxDef_12266 (c₀ : ℕ) (d : Type) [Fintype d] := aux_sym_2926 fun h : auxDef_11478 => h D c₀ d
def aux_sym_10825 : Prop := ∀ D R c₀, aux_sym_1382 D R → c₀ ≤ R → Le R 120 (auxDef_3109 D) ∧ Le R 120 (auxDef_9814 D) ∧ Le R 120 (auxDef_9881 D.n) ∧ Le R 120 (auxDef_2323 D) ∧
  Le R 120 (auxDef_7555 D) ∧ Le R 120 (auxDef_963 D) ∧ Le R 120 (auxDef_11606 D c₀)
def auxDef_4819 : Prop := N.aux_sym_8136 → N.auxDef_11238 → F.aux_sym_3085 → F.aux_sym_3740 → F.aux_sym_10759 → F.AuxNs5713 → aux_sym_9078.aux_sym_6091.aux_sym_8464 → aux_sym_9078.aux_sym_6091.submoduleLinIndepCardDef → aux_sym_10825
def auxDef_4500 : Prop := ∀ D R c₀ (d : Type) [Fintype d], aux_sym_1382 D R → c₀ ≤ R → Le R 200 (auxDef_12266 D c₀ d)
def auxDef_11621 : Prop := aux_sym_298.auxDef_1825 → aux_sym_9078.aux_sym_6091.mvpolyComplexDistDef_8 → aux_sym_9078.aux_sym_6091.auxDef_4554 → aux_sym_9078.aux_sym_6091.auxDef_3543 → auxDef_4949 → aux_sym_10825 → auxDef_4500

section
variable {D} (C : D.AuxNs171) (ζ : ℂ)
def auxDef_6905 := aux_sym_2926 fun h : aux_sym_9774 => h D C
def auxDef_11365 (m : ℕ) := aux_sym_2926 fun h : auxDef_11379 C ζ m => h
def auxDef_924 : Prop := ∀ c₀, ∃ 𝓔, (∀ f ∈ 𝓔, aux_sym_9078.aux_sym_3096.aux_sym_4958 f R (2 ^ R)) ∧ aux_sym_2926 (fun h : mvpolyFinsetOptionDef_7 ∧ aux_sym_2361 C ζ => h.1 D C ζ h.2 c₀) 𝓔
structure aux_sym_3535 : Prop where
  aux_sym_9322 : aux_sym_1382 D R
  aux_sym_9820 : aux_sym_2361 C ζ
  aux_sym_7755 : AuxNs2420.aux_sym_3535 C ζ R
  aux_sym_2765 : ∃ b ≤ R, auxDef_6905 C (b : ℕ)
  aux_sym_6827 : ∃ c ≤ R, aux_sym_4729.AuxNs6837 C c
  eqn : auxDef_924 R C ζ
def auxDef_3564 (m n : ℕ) := aux_sym_2926 fun h : aux_sym_3085 ∧ aux_sym_2361 C ζ ∧ H.AuxNs6837 C => h.1 D C ζ h.2.1 m n h.2.2
def auxDef_6982 (m₀ m c₁ : ℕ) := aux_sym_2926 fun h : auxDef_6581 ∧ aux_sym_2361 C ζ ∧ H.AuxNs6837 C ∧ auxDef_11379 C ζ m₀ => h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2
def auxDef_11379 : Prop := ∃ ζ, aux_sym_1701 R ζ ∧ aux_sym_2361 C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, auxDef_11365 C ζ m c
end
def auxDef_7212 := aux_sym_2926 fun h : aux_sym_7072 S => h D
def auxDef_13753 := aux_sym_2926 fun h : numberFieldFinrankLogDef_56 S => h D
def auxDef_11346 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) ζ R m n, aux_sym_3535 R C ζ → m ≤ R → n ≤ R → Le R 260 (auxDef_3564 C ζ m n)
def auxDef_11581 : Prop := aux_sym_298.auxDef_11976 → aux_sym_298.aux_sym_9017 → aux_sym_9078.aux_sym_5475.AuxNs195 → aux_sym_298.auxDef_13623 → aux_sym_298.auxDef_11752 → aux_sym_298.auxDef_1825 → aux_sym_9078.aux_sym_3096.aux_sym_918 → aux_sym_9078.aux_sym_3096.aux_sym_5587 → aux_sym_9078.aux_sym_3096.auxDef_10730 → aux_sym_2859.aux_sym_4354 → aux_sym_9078.aux_sym_6091.auxDef_10561 →
  aux_sym_9078.aux_sym_6091.mvpolyPolyRingHomDef_14 → aux_sym_9078.aux_sym_6091.auxDef_13882 → finrankComplexDef_7 → auxDef_12418 → aevalDef_7 → AuxNs5132 → subgroupPrimeDef_4 → aux_sym_9078.aux_sym_6091.mvpolyCardDef_18 → aux_sym_9078.aux_sym_6091.complexDef_549 → aux_sym_9078.aux_sym_6091.mvpolyComplexDef_15 → aux_sym_9078.aux_sym_6091.subgroupDef_57 → aux_sym_9078.aux_sym_6091.iUnionDef_8 → auxDef_4500 → auxDef_11346
def auxDef_12792 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) ζ R m₀ m c₁, aux_sym_3535 R C ζ → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, auxDef_11365 C ζ m₀ c) →
  Le R 320 (auxDef_6982 C ζ m₀ m c₁)
def auxDef_12563 : Prop := aux_sym_9078.aux_sym_3096.mvpolyRingHomAevalDef_8 → aux_sym_9078.aux_sym_3096.intermediateFieldMvpolyFinrankDef_3 → aux_sym_9078.aux_sym_3096.auxDef_13006 → aux_sym_9078.aux_sym_6091.auxDef_10561 → aux_sym_9078.aux_sym_6091.auxDef_9282 → aux_sym_9078.aux_sym_6091.auxDef_663 → aux_sym_9078.aux_sym_6091.numberFieldFinrankRingHomDef_47 → intermediateFieldRingHomAlgHomDef_4 → auxDef_5028 → aux_sym_9078.F.auxDef_11238 →
  auxDef_11346 → auxDef_12792
def auxDef_4151 : Prop := ∀ (S : aux_sym_10109) D ζ R m₀, aux_sym_3535 R (S.C D) ζ → auxDef_2716 (S.C D) → m₀ ≤ R → (∃ c ≤ R, auxDef_11365 (S.C D) ζ m₀ c) → Le R 360 (auxDef_13753 S D)
def auxDef_11616 : Prop := F.aux_sym_3740 → aux_sym_9078.aux_sym_6091.auxDef_3853 → auxDef_12792 → AuxNs2420.AuxNs2056 true → AuxNs2420.AuxNs2056 false → auxDef_4151
def auxDef_5481 : Prop := ∀ (S : aux_sym_10109) D R, aux_sym_6058 R → (∃ c ≤ R, auxDef_7212 S D c) → (∃ c ≤ R, auxDef_13753 S D c) → AuxNs4246 (S.C D) (A 9 R)
def auxDef_6526 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) R, aux_sym_6058 R → C.r 3 + 2 ≤ R → AuxNs2420.mvpolyComplexEvalDef_33 C R → auxDef_11379 R C →
  ∃ ζ, aux_sym_1701 (A 20 R) ζ ∧ aux_sym_2361 C ζ ∧ auxDef_924 (A 20 R) C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, auxDef_11365 C ζ m c

structure AuxStruct101 : Prop where
  aux_sym_9322 : aux_sym_1382 D R
  r : (S.C D).r 3 + 2 ≤ R
  cl : AuxNs2420.mvpolyComplexEvalDef_33 (S.C D) R
  aux_sym_2765 : ∃ b ≤ R, auxDef_6905 (S.C D) (b : ℕ)
  aux_sym_6827 : ∃ c ≤ R, aux_sym_4729.AuxNs6837 (S.C D) c
  sz : ∃ c ≤ R, auxDef_7212 S D c
  aux_sym_10448 : auxDef_11379 R (S.C D)
def auxDef_9219 : Prop := ∀ S D R, AuxStruct101 S D R → AuxNs4246 (S.C D) (A 400 R)
def auxDef_3133 : Prop := (∀ (S : aux_sym_10109) D, auxDef_2716 (S.C D)) → auxDef_6526 → auxDef_4151 → auxDef_5481 → auxDef_9219
end aux_sym_4729.H
