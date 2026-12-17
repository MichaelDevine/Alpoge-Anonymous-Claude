module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.ZMod.ZmodExpLogLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.ZmodFilterNs2

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

def split (n k : ℕ) (x : ZMod (2 ^ k)) : ZMod (2 ^ n) × ZMod (2 ^ (k - n)) :=
  ((x.val : ZMod (2 ^ n)), ((x.val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n))))

theorem aux_bijective_lem_5 {n k : ℕ} (hn : n ≤ k) : Function.Bijective (split n k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, ?_⟩
  · simp only [split, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : x.val % 2 ^ n = y.val % 2 ^ n := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    have e2 : x.val / 2 ^ n = y.val / 2 ^ n := by
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (aux_sym_9833.lt_of_zmod_lem_8 hn x), ZMod.val_natCast_of_lt (aux_sym_9833.lt_of_zmod_lem_8 hn y)]
        at h3
    apply ZMod.val_injective
    rw [← Nat.div_add_mod x.val (2 ^ n), ← Nat.div_add_mod y.val (2 ^ n), e1, e2]
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add, Nat.add_sub_cancel' hn]

theorem aux_lem_9246 {n k : ℕ} (hn : n ≤ k) {B : aux_sym_1797 → ZMod (2 ^ k)} (hB : AuxNs2909 B) :
    AuxNs2909 (aux_sym_352 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) :=
  AuxNs2796.aux_lem_29502 hB (aux_bijective_lem_5 hn)

theorem of_zmod_lem_167 {K : Type} [Field K] (W : AuxStruct53 K) {n k : ℕ} (hn : n ≤ k) (B : aux_sym_1797 → ZMod (2 ^ k)) :
    aux_sym_9505 W (aux_sym_352 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) =
      aux_sym_9505 W B := by
  refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => (aux_bijective_lem_5 hn).1 h)
  show split n k (B ω) = split n k (B ω')
  rw [h]

end aux_sym_10207.Filter.ZmodFilterNs2
