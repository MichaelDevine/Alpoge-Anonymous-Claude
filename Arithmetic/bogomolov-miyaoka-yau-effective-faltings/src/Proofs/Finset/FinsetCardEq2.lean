import Proofs.General.AuxLemmas912

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.FinsetCardNs8

theorem finset_card_eq_lem_33 (δ : ℕ) :
    ((Finset.range δ).sigma fun k => Finset.Ioo 0 k).card = aux_sym_2928 δ := by
  rw [Finset.card_sigma, aux_sym_2928]
  simp only [Nat.card_Ioo]
  induction δ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.choose_succ_succ' (n + 1) 1]
      simp
      omega

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.FinsetCardNs8
