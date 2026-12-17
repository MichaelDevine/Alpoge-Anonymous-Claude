module
public import Proofs.WittVector.WittNumberFieldMvpoly23
public import Proofs.MvPolynomial.MvpolyComputableCard

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_5167.aux_sym_349

def auxDef_8119 (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  auxDef_2581 s (aux_sym_2417 (auxDef_3824 s q t)) (kf (auxDef_3824 s q t)) d q t

def auxDef_7021 (cF : ℕ → ℕ → ℕ → ℕ) (B aux_sym_10515 : ℕ → ℕ) (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  auxDef_26 cF s (aux_sym_2417 (auxDef_3824 s q t)) d q t (B (aux_sym_10515 (auxDef_8119 s aux_sym_2417 kf d q t)))
    ((B (aux_sym_10515 (auxDef_8119 s aux_sym_2417 kf d q t)) + 1) * aux_sym_10515 (auxDef_8119 s aux_sym_2417 kf d q t))

theorem aux_lem_5833 (q : ℕ) (δ A : ℝ) : numberFieldMvpolyFinrankDef_88 0 q δ A :=
  fun _ _ _ h => absurd h Module.finrank_pos.ne'

theorem aux_lem_1374 {cF : ℕ → ℕ → ℕ → ℕ} {B aux_sym_10515 aux_sym_2417 kf : ℕ → ℕ} {s q : ℕ} (hG : AuxNs1830) (hF : numberFieldFinrankDef_95 cF)
    (hA : primeProdDef_3) (hR : AuxNs5376) (hS : AuxNs4279) (hB : cardDef_25 B) (hO : cardDef_132 aux_sym_10515) (hc : auxDef_4770 q s aux_sym_2417 kf)
    (hq : 3 ≤ q) (d t : ℕ) : numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1)) (auxDef_7021 cF B aux_sym_10515 s aux_sym_2417 kf d q t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact aux_lem_5833 _ _ _
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ := hS s (aux_sym_2417 (auxDef_3824 s q t)) (kf (auxDef_3824 s q t)) d q t hd hq
  refine hG cF hF hA hR s _ _ d q t _ _ hd hq (hc _) ?_
  unfold auxDef_8119
  generalize auxDef_2581 s (aux_sym_2417 (auxDef_3824 s q t)) (kf (auxDef_3824 s q t)) d q t = k at h1 h2 h3 h4 h5 ⊢
  have hs := hO.1 k
  have h_step_3248 : k ≤ aux_sym_10515 k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [show d ≤ k by omega])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h5.trans h_step_3248) (h4.trans h_step_3248))

end aux_sym_5167.AuxNs477
