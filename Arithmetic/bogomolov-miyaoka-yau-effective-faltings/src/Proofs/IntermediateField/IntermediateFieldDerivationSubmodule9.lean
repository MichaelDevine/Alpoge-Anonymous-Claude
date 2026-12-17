module
public import Proofs.IntermediateField.IntermediateFieldValuationFinrank7
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq23
public import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomIff

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
variable (k) in
def auxDef_12956 (x : F) : Prop := Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

omit [IsAlgClosed k] [aux_sym_6047 k F] in
variable (k) in
open Classical in
def aux_sym_1376 (x : F) : Derivation k F F :=
  if h : ∃ d : Derivation k F F, d x = 1 then h.choose else 0

variable (k) in
def auxDef_1521 (x : F) (P : aux_sym_360 k F) : ℤ := P.aux_sym_61 (aux_sym_1376 k P.u x)

variable (k) in
open Classical in
def aux_sym_10661 (x : F) : aux_sym_4569 k F :=
  if h : (Function.support fun P : aux_sym_360 k F => auxDef_1521 k x P).Finite then Finsupp.ofSupportFinite _ h
  else 0

variable (k) in
def submoduleDef_147 (x : F) (n : ℕ) : Submodule k F := aux_sym_2217 ((n : ℤ) • aux_sym_10661 k x)

end AuxNs4718
