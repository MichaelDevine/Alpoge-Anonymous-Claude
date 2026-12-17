import Proofs.WittVector.WittNumberFieldPlaceDefs7
import Proofs.WittVector.WittMvpolyMatrix83
import Proofs.Finset.LogFinsetCard27
import Proofs.NumberField.NumberFieldMvpoly11

namespace aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207

def auxDef_1277 : Prop := aux_sym_6479.cardDef_135 AuxStruct12 (AuxNs6095.auxDef_10945 AuxNs6095.auxDef_3990) → cardDef_132 aux_sym_10515 →
  AuxNs3273 cardDef_79
def auxDef_7573 : Prop := AuxNs272.wittPrimeCoeffDef_6 → aux_sym_9444.AuxNs5078 → ∀ a G G', AuxNs57 a G G' → mvpolyPrimeSumDef_5 a G'

def aux_sym_217 (a i : ℕ) : ℕ → ℕ := (aux_sym_6031 a)^[9 ^ i]

variable {a i j : ℕ}

theorem aux_lem_27591 (aux_sym_8186 : auxDef_8382) {G : ℕ → ℕ} (h : ∀ b, aux_sym_217 a (i + 1) b ≤ G b) : AuxNs57 a (aux_sym_217 a i) G :=
  ((aux_sym_8186 a).2.2 _ (aux_sym_8186 a).1).2.2.2 i G h

theorem aux_lem_22057 (aux_sym_8186 : auxDef_8382) (h : i < j := by norm_num) : AuxNs57 a (aux_sym_217 a i) (aux_sym_217 a j) :=
  aux_lem_27591 aux_sym_8186 fun b => ((aux_sym_8186 a).2.2 _ (aux_sym_8186 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure AuxStruct55 : Prop where
  aux_sym_8186 : auxDef_8382
  aux_sym_1741 : auxDef_4221
  aux_sym_10276 : AuxNs4522
  aux_sym_2185 : auxDef_1277
  wide : auxDef_6718
  aux_sym_7389 : auxDef_7955
  aux_sym_8214 : AuxNs3315
  aux_sym_1762 : auxDef_1733
  root : auxDef_4267
  trace : auxDef_12803
  aux_sym_9318 : auxDef_8818
  cover : auxDef_6908
  aux_sym_723 : auxDef_7573
  aux_sym_9165 : AuxNs2726
  vanishing : wittPrimeDef_13
  components : AuxNs4726
  one : auxDef_5835
  norm : AuxNs4816
  taylor : auxDef_2209
  family : auxDef_6049
  fld_2183 : AuxNs3273 wittPrimeOptionDef_2
  formula : auxDef_4715

theorem aux_lem_14260 (s : AuxStruct55)
    (aux_sym_2185 : aux_sym_6479.cardDef_135 AuxStruct12 (AuxNs6095.auxDef_10945 AuxNs6095.auxDef_3990)) (pass : cardDef_132 aux_sym_10515)
    (clear : AuxNs272.wittPrimeCoeffDef_6) (elim : aux_sym_9444.AuxNs5078) (lifts : mvpolyIdealDef_8) (sizes : aux_sym_286.numberFieldPlaceSumDef) (a : ℕ) :
    AuxNs5983 (aux_sym_217 a 7) (numberFieldPlaceFinrankDef_51 a) := by
  have up : ∀ i j, i < j → AuxNs57 a (aux_sym_217 a i) (aux_sym_217 a j) := fun _ _ h => aux_lem_22057 s.aux_sym_8186 h
  have leaf : ∀ {P}, AuxNs3273 P → ∀ j, P (aux_sym_217 a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have aux_sym_6938 : ∀ b Q, aux_sym_217 a 2 (b + Q) ≤ (Q + 2) ^ aux_sym_217 a 2 b := fun b Q => by
    have := s.aux_sym_1741 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.aux_sym_2185 aux_sym_2185 pass) 0)
  have st := s.aux_sym_7389 a _ _ (up 2 3 (by norm_num)) aux_sym_6938 wi (leaf s.aux_sym_10276.algebra 1) (leaf s.aux_sym_10276.short 1)
    (leaf s.aux_sym_10276.aux_sym_2069 1)
  have aux_sym_9440 := s.aux_sym_8214 a _ _ (up 3 4 (by norm_num)) (leaf s.aux_sym_10276.aux_sym_4487 2) (leaf s.aux_sym_10276.aux_sym_2069 2) st
  have aux_sym_5026 := s.aux_sym_1762 a _ _ (up 4 5 (by norm_num)) aux_sym_9440 (leaf s.aux_sym_10276.merge 3) (leaf s.aux_sym_10276.aux_sym_2690 3)
    (leaf s.aux_sym_10276.input 3) (leaf s.aux_sym_10276.aux_sym_2069 3) (leaf s.aux_sym_10276.height 3)
  have aux_sym_8154 := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.aux_sym_9318 a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) aux_sym_8154)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.aux_sym_10276.weights 4) (leaf s.aux_sym_10276.base 4) de aux_sym_5026
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.aux_sym_9165 a _ _ (up 1 3 (by norm_num)) aux_sym_8154)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.aux_sym_9165 a _ _ (up 1 2 (by norm_num)) aux_sym_8154))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.aux_sym_10276.aux_sym_5997 0))
    (s.aux_sym_723 clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (aux_lem_27591 s.aux_sym_8186 h) fa (leaf s.fld_2183 5) pr

theorem aux_lem_12132 (initial : primeDef_129) (linear : sumDef_148) (aux_sym_10066 : AuxNs6727)
    (aux_sym_5997 : auxDef_2939) (h_step_53515 : auxDef_7407) (aux_sym_1397 : auxDef_6161) (order : auxDef_7761)
    (aux_sym_7565 : auxDef_9636) (tensor : auxDef_3950) : AuxNs4966 ∧ AuxNs4217 :=
  ⟨h_step_53515 (aux_sym_5997 linear),
    tensor (aux_sym_1397 linear initial) (order linear initial (aux_sym_5997 linear)) aux_sym_10066 (aux_sym_7565 linear initial)⟩

end aux_sym_5167.V.AuxNs391
