import Proofs.Norm.TraceNorm
import Proofs.NumberField.NumberFieldMvpolyPolyDefs
import Proofs.NumberField.NumberFieldPlaceMvpoly51

namespace aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_7037

structure AuxStruct194 : Prop where
  aux_sym_8186 : auxDef_8382
  height : AuxNs3273 numberFieldSumDef_3
  root : AuxNs3273 AuxNs5666.AuxNs1919
  kernel : AuxNs3273 AuxNs4380
  inverse : AuxNs3273 AuxNs3634
  parameters : auxDef_6250
  factor : auxDef_11090
  generator : AuxNs1966
  model : auxDef_6690

structure AuxStruct225 : Prop where
  linear : AuxNs333.AuxNs3754
  relation : AuxNs333.AuxNs5583
  zeros : AuxNs333.auxDef_4709
  rank : AuxNs333.auxDef_5096
  small : AuxNs333.auxDef_4901
  transfer : AuxNs333.auxDef_4231
  degree : auxDef_4381
  witness : auxDef_7773
  aux_sym_7596 : auxDef_11373
  traces : numberFieldFinrankAlgHomDef_29
  aux_sym_8886 : AuxNs6676
  fields : AuxNs4486

structure AuxStruct254 : Prop where
  tangent : AuxNs3273 mvpolyCardDef_13
  next : auxDef_4566
  aux_sym_426 : AuxNs4883
  fld_2939 : AuxNs3412
  aux_sym_5421 : AuxNs4308
  aux_sym_2624 : mvpolyCardSumDef_2
  aux_sym_9480 : auxDef_13710
  frames : AuxNs4605
  aux_sym_10853 : auxDef_4912

variable (s : AuxStruct194) (a : ℕ)
include s

theorem aux_lem_15423 {P : (ℕ → ℕ) → Prop} (h : AuxNs3273 P) (j : ℕ) : P (aux_sym_217 a (j + 1)) :=
  h a _ _ (aux_lem_22057 s.aux_sym_8186 j.succ_pos)

theorem aux_lem_12761 (j : ℕ) : AuxNs5243 a (aux_sym_217 a (j + 2)) :=
  s.parameters a _ _ (aux_lem_22057 (i := 1) s.aux_sym_8186 (by omega)) (aux_lem_15423 s a s.kernel 0)

theorem aux_lem_6590 : AuxNs321 a (aux_sym_217 a 3) :=
  s.generator a _ _ (aux_lem_22057 (i := 2) s.aux_sym_8186) (aux_lem_15423 s a s.height 1) (aux_lem_12761 s a 0)
    (s.factor a _ _ (aux_lem_22057 (i := 1) s.aux_sym_8186) (aux_lem_15423 s a s.root 0) (aux_lem_15423 s a s.height 0))

theorem aux_lem_24392 (lift : AuxNs1934.AuxNs47.intermediateFieldMvpolyAlgHomDef) (free : AuxNs6735.auxDef_8132)
    (covers : AuxNs6735.mvpolyPolyDef_6) : AuxNs5983 (aux_sym_217 a 4) (numberFieldMvpolyFinsetDef_5 a) := fun _ h =>
  s.model lift free covers a _ _ (aux_lem_27591 s.aux_sym_8186 h) (aux_lem_15423 s a s.height 2) (aux_lem_12761 s a 1)
    (aux_lem_6590 s a) (aux_lem_15423 s a s.inverse 2)

theorem aux_lem_25842 (t : AuxStruct225) (lift : AuxNs1934.AuxNs47.intermediateFieldMvpolyAlgHomDef) (minpoly : AuxNs32.mvpolyPolyCoeffDef_6)
    (place : AuxNs5957.intermediateFieldSubalgebraDef_3) (aux_sym_6266 : AuxNs5957.intermediateFieldDerivationDef_9) (ext : AuxNs5957.intermediateFieldDerivationDef_13) :
    AuxNs5910 a (aux_sym_217 a 9) fun g => 2 ^ aux_sym_217 a 9 g :=
  have rank := t.rank (t.zeros t.linear t.relation)
  have aux_sym_7596 := t.aux_sym_7596 a _ _ (aux_lem_22057 (i := 0) (j := 4) s.aux_sym_8186)
  t.fields (t.transfer rank) (t.small rank) t.traces a _ _ (aux_lem_22057 (i := 4) s.aux_sym_8186)
    (t.aux_sym_8886 lift a _ _ (aux_lem_22057 (i := 3) s.aux_sym_8186) (aux_lem_15423 s a s.height 2) (aux_lem_12761 s a 1)
      (aux_lem_6590 s a) (aux_lem_15423 s a s.inverse 2))
    (t.witness place aux_sym_6266 ext a _ _ (aux_lem_22057 (i := 1) s.aux_sym_8186)
      (t.degree t.linear minpoly a _ _ (aux_lem_22057 (i := 0) s.aux_sym_8186))) aux_sym_7596.1 aux_sym_7596.2

theorem aux_lem_2947 (u : AuxStruct254) (cut : AuxNs279.AuxNs200) (aux_sym_5528 : aux_sym_6479.AuxNs370.placeIdealDef_3)
    (rankOne : aux_sym_6479.aux_sym_340.AuxNs4491) (le : AuxNs296.numberFieldSumDef_6) (gate : ∀ a, mvpolyCardSumDef a (aux_sym_217 a 9))
    (normal : ∀ a, AuxNs5910 a (aux_sym_217 a 9) fun g => 2 ^ aux_sym_217 a 9 g) : auxDef_10475 ∧ auxDef_14047 :=
  have frames := u.frames s.aux_sym_8186 le s.height u.tangent (u.aux_sym_5421 aux_sym_5528 rankOne) u.aux_sym_2624 u.aux_sym_9480 fun a =>
    u.fld_2939 a (aux_sym_217 a 9) (aux_lem_22057 (j := 10) s.aux_sym_8186).1 (normal a) (gate a)
      (u.next cut a _ _ (aux_lem_22057 (i := 0) s.aux_sym_8186))
      (u.aux_sym_426 a _ _ (aux_lem_22057 (i := 2) s.aux_sym_8186) (aux_lem_15423 s a s.root 1) (aux_lem_12761 s a 0))
  ⟨frames, u.aux_sym_10853 frames⟩

end aux_sym_5167.V.AuxNs391
