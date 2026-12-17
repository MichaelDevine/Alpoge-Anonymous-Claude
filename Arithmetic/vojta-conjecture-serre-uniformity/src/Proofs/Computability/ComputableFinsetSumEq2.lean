module
public import Proofs.NumberField.NumberFieldPlaceMvpoly28

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037

namespace AuxNs6147

private theorem finset_sum_eq_lem_77 (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_finset_mem_lem_6 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [finset_sum_eq_lem_77]
  have aux_sym_5024 : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + h p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (hh.comp (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec Computable.id (Computable.const 0) aux_sym_5024

private theorem computable_lem_262 {B aux_sym_10515 : ℕ → ℕ} (hB : Computable B) (hs : Computable aux_sym_10515) :
    Computable (finsetSumDef_54 B aux_sym_10515) := by
  have hp : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have ht : Computable fun j => (B (aux_sym_10515 j) + 1) * (aux_sym_10515 j + 1) :=
    Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp (hB.comp hs) (Computable.const 1))
      (Primrec.nat_add.to_comp.comp hs (Computable.const 1))
  exact Primrec.nat_add.to_comp.comp hp
    ((computable_finset_mem_lem_6 ht).comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)))

private theorem computable_lem_639 (hj : computableDef_3) {G : ℕ → ℕ} (hG : Computable G) (n : ℕ) :
    Computable (aux_sym_1727^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact hj _ ih

end AuxNs6147

open AuxNs6147 in
theorem aux_lem_10148 : AuxNs6147 := by
  intro hj B aux_sym_10515 hB hs aux_sym_3246
  have aux_sym_6589 : Computable (auxDef_3659 B aux_sym_10515) := computable_lem_639 hj (computable_lem_262 hB hs) 7
  exact ⟨aux_sym_6589, auxDef_3659 B aux_sym_10515, auxDef_4561 (auxDef_3659 B aux_sym_10515), aux_sym_6589,
    aux_sym_6589.comp₂ Primrec.nat_add.to_comp, aux_sym_3246.2.1⟩

end aux_sym_5167.V.aux_sym_7037
