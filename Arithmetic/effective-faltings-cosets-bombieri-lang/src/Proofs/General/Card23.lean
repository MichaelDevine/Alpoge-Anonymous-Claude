import Proofs.MvPolynomial.MvpolyNnrealCard2
import Proofs.General.AuxLemmas244
import Proofs.General.AuxLemmas560
import Proofs.General.AuxLemmas62
import Proofs.General.AuxLemmas416

namespace aux_sym_5167.AuxStruct14
open E aux_sym_349

theorem aux_decl_864 : auxDef_6727 := by
  intro B hB d t
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact aux_sym_7083 _ _
  refine aux_sym_229 F.auxDef_4394 F.aux_lem_26390 A.aux_lem_28115 AuxNs306.aux_decl_149 _ _ d t _ _ hd (AuxNs306.aux_lem_12198 (aux_sym_9989 AuxNs306.aux_decl_149 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_374 AuxNs306.aux_decl_149 (aux_sym_9989 AuxNs306.aux_decl_149 d t) (AuxNs306.auxDef_1065 (aux_sym_9989 AuxNs306.aux_decl_149 d t))
    (AuxNs306.auxDef_11609 (aux_sym_9989 AuxNs306.aux_decl_149 d t)) hd (aux_le_lem_6752 d t)
  have hcard : Fintype.card (AuxStruct24 (aux_sym_9056 d t)) = 17 + 3 * aux_sym_9056 d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ aux_sym_16 d t := fun c hc =>
    le_trans (Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))) (le_max_left _ _)
  show wittNumberFieldMvpolyDef_16 d (AuxStruct24 (aux_sym_9056 d t)) (Fin 7) (AuxNs306.auxDef_1065 (aux_sym_9989 AuxNs306.aux_decl_149 d t) + 1) (d + 1)
    (aux_sym_5822 d (aux_sym_9056 d t) AuxNs306.aux_decl_149 (aux_sym_9989 AuxNs306.aux_decl_149 d t) (AuxNs306.auxDef_1065 (aux_sym_9989 AuxNs306.aux_decl_149 d t)) (AuxNs306.auxDef_11609 (aux_sym_9989 AuxNs306.aux_decl_149 d t)))
    (B (aux_sym_16 d t) (aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) AuxNs306.aux_decl_149 (aux_sym_9989 AuxNs306.aux_decl_149 d t) (AuxNs306.auxDef_1065 (aux_sym_9989 AuxNs306.aux_decl_149 d t))
      (AuxNs306.auxDef_11609 (aux_sym_9989 AuxNs306.aux_decl_149 d t)))))
    ((B (aux_sym_16 d t) (aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) AuxNs306.aux_decl_149 (aux_sym_9989 AuxNs306.aux_decl_149 d t) (AuxNs306.auxDef_1065 (aux_sym_9989 AuxNs306.aux_decl_149 d t))
      (AuxNs306.auxDef_11609 (aux_sym_9989 AuxNs306.aux_decl_149 d t)))) + 1) *
      aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) AuxNs306.aux_decl_149 (aux_sym_9989 AuxNs306.aux_decl_149 d t) (AuxNs306.auxDef_1065 (aux_sym_9989 AuxNs306.aux_decl_149 d t)) (AuxNs306.auxDef_11609 (aux_sym_9989 AuxNs306.aux_decl_149 d t))))
  generalize aux_sym_5822 d (aux_sym_9056 d t) AuxNs306.aux_decl_149 (aux_sym_9989 AuxNs306.aux_decl_149 d t) (AuxNs306.auxDef_1065 (aux_sym_9989 AuxNs306.aux_decl_149 d t)) (AuxNs306.auxDef_11609 (aux_sym_9989 AuxNs306.aux_decl_149 d t)) = k
    at h1 h2 h3 h4 ⊢
  have hs := aux_lem_2367.1 k
  have h_step_3248 : k ≤ aux_sym_10515 k := le_trans (by nlinarith) hs
  have hle : aux_sym_16 d t ≤ aux_sym_10515 k := by
    refine max_le ?_ (h4.trans h_step_3248)
    rw [← hcard]
    calc Fintype.card (AuxStruct24 (aux_sym_9056 d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ aux_sym_10515 k := hs
  exact aux_lem_2367.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (aux_sym_16 d t) (aux_sym_10515 k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_max_left _ _)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _))
      (Nat.succ_pos _) (le_max_right _ _) (le_trans (by omega) (hmul 2 (by norm_num))) hle)

end aux_sym_5167.AuxStruct14
