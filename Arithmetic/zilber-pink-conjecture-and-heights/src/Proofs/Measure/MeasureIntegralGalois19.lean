module
public import Proofs.Galois.GaloisNumberFieldMatrix39
public import Proofs.Measure.MeasurePolyMatrixDefs5
public import Mathlib.NumberTheory.NumberField.House

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem aux_lem_6289 : h.W.IsDense :=
  ⟨fun κ _ => Set.eq_univ_of_forall fun S ε hε => h.dense κ S ε hε, ⟨2, two_ne_zero, by norm_num⟩⟩

def aux_decl_136 (y : h.W.M.F) : ℝ := -∫ a, h.auxDef_6549 (y.step a)

structure IsRat (y : h.W.M.F) (R B : ℝ) : Prop where
  fin : h.AuxNs1526 y
  mean : y.aux_sym_181 = 0
  range : aux_sym_1256.aux_sym_740 y R
  ht : h.aux_decl_136 y ≤ B

def aux_sym_49 (x : h.W.M.F) (R B e : ℝ) : Prop := ∃ y, h.IsRat y R B ∧ dist y x ≤ e

end Ext

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

structure AuxNs3 where
  supp : Finset (aux_sym_360 L)
  n : ∀ p : aux_sym_360 L, (h.aux_sym_195 p).T.toAuxStruct262.X
  aux_sym_10069 : ∀ p, (h.aux_sym_195 p).aux_sym_10069 (n p) = 0

def aux_sym_7532 (ν : h.AuxNs3) (y : h.W.M.F) : ℝ :=
  h.aux_decl_136 y - ∑ p ∈ ν.supp, h.logCardDef_9 p * (h.aux_sym_195 p).b y (ν.n p)

structure AuxNs4061 (k : ℕ) extends aux_sym_10033.AuxStruct29 h.W.M k where
  aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  cast : ∀ v, g v = toF (aux_sym_9587 v)
  one : ∀ v, (aux_sym_9587 v).det = 1
  fin : ∀ v, h.AuxNs1526 (z v)
  H : ℕ
  one_le : 1 ≤ H
  bound : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ H

def AuxNs4061.AuxNs3959 {h : AuxStruct6 L} {k : ℕ} (E : h.AuxNs4061 k) (p : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k) : Prop :=
  (∀ v, E'.g v = (E.aux_sym_9587 v).map p.1.ι) ∧ (∀ v, E'.z v = h.auxDef_6224 p (E.z v)) ∧ E'.R = E.R

end AuxStruct6

end aux_sym_9833.Field
