import Proofs.Norm.TraceNorm2
import Proofs.MvPolynomial.MvpolyMatrixDetDefs11
import Proofs.NumberField.NumberFieldMvpolyPoly117
import Proofs.NumberField.NumberFieldPlaceMvpoly129
import Proofs.NumberField.NumberFieldPlaceMvpoly128
import Proofs.General.AuxLemmas1307

namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

structure AuxStruct194 : Prop where
  aux_sym_8186 : auxDef_8382
  height : AuxNs3273 aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3
  root : AuxNs3273 aux_sym_5167.V.aux_sym_7037.AuxNs5666.AuxNs1919
  kernel : AuxNs3273 AuxNs4380
  inverse : AuxNs3273 AuxNs3634
  parameters : auxDef_6250
  factor : auxDef_11090
  generator : AuxNs1966
  model : auxDef_6690

variable (s : AuxStruct194) (a : ℕ)
include s

theorem aux_lem_15423 {P : (ℕ → ℕ) → Prop} (h : AuxNs3273 P) (j : ℕ) : P (aux_sym_217 a (j + 1)) :=
  h a _ _ (aux_lem_22057 s.aux_sym_8186 j.succ_pos)

theorem aux_lem_12761 (j : ℕ) : AuxNs5243 a (aux_sym_217 a (j + 2)) :=
  s.parameters a _ _ (aux_lem_22057 (i := 1) s.aux_sym_8186 (by omega)) (aux_lem_15423 s a s.kernel 0)

theorem aux_lem_6590 : AuxNs321 a (aux_sym_217 a 3) :=
  s.generator a _ _ (aux_lem_22057 (i := 2) s.aux_sym_8186) (aux_lem_15423 s a s.height 1)
      (aux_lem_12761 s a 0)
    (s.factor a _ _ (aux_lem_22057 (i := 1) s.aux_sym_8186) (aux_lem_15423 s a s.root 0)
        (aux_lem_15423 s a s.height 0))

theorem aux_lem_24392 (lift : AuxNs3157.AuxNs47.intermediateFieldMvpolyAlgHomDef)
    (free : aux_sym_4781.AuxNs6735.auxDef_8132)
    (covers : aux_sym_4781.AuxNs6735.mvpolyPolyDef_6) : AuxNs5983 (aux_sym_217 a 4) (numberFieldMvpolyFinsetDef_5 a) := fun _ h =>
  s.model lift free covers a _ _ (aux_lem_27591 s.aux_sym_8186 h) (aux_lem_15423 s a s.height 2)
      (aux_lem_12761 s a 1)
    (aux_lem_6590 s a) (aux_lem_15423 s a s.inverse 2)

end aux_sym_4781.aux_sym_9190.AuxNs896
