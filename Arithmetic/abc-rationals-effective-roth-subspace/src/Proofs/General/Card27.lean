import Proofs.Finset.LogFinsetCard25
import Proofs.MvPolynomial.MvpolySubmodulePrimeMem9
import Proofs.NumberField.NumberFieldMvpolyNormLe2
import Proofs.NumberField.NumberFieldPlaceFinrankExists3
import Proofs.General.AuxLemmas1335

namespace aux_sym_5167.AuxNs6095
open AuxNs2379

def auxDef_6295 (d t : ℕ) : ℕ := (17 + 3 * aux_sym_349.aux_sym_9056 d t ^ 2) * d
def auxDef_13322 (d t : ℕ) : ℕ := aux_sym_4781.AuxNs4956.auxDef_10304 (auxDef_12660 4 auxDef_9730 auxDef_14221 d t)
def auxDef_3927 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (auxDef_6295 d t) (d + 1) (auxDef_9730 (aux_sym_349.aux_sym_9989 4 d t) + 1) (auxDef_13322 d t)
def auxDef_4400 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  aux_sym_349.aux_sym_5446 aux_sym_4781.AuxNs3872.auxDef_4765 d t (auxDef_3927 B d t) ((auxDef_3927 B d t + 1) * auxDef_13322 d t)

def auxDef_5251 : Prop := ∀ d t : ℕ, auxDef_4400 (auxDef_10945 auxDef_3990) d t ≤ aux_sym_4157.aux_sym_8097 2 (2500 * 2 ^ d * (t + 2))

theorem aux_lem_9218 (hc : auxDef_8966 4 auxDef_9730 auxDef_14221) {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : aux_sym_6479.cardDef_135 AuxStruct12 B)
    (d t : ℕ) : aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (auxDef_4400 B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact aux_sym_7083 _ _
  refine aux_sym_349.aux_sym_229 aux_sym_4781.AuxNs3872.auxDef_4765 aux_sym_4781.AuxNs3872.aux_lem_28064 aux_sym_4781.AuxNs2318.aux_lem_28115 4 _ _ d t _ _ hd (hc (aux_sym_349.aux_sym_9989 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_374 4 (aux_sym_349.aux_sym_9989 4 d t) (auxDef_9730 (aux_sym_349.aux_sym_9989 4 d t)) (auxDef_14221 (aux_sym_349.aux_sym_9989 4 d t)) hd (aux_le_lem_6752 d t)
  have hcard : Fintype.card (aux_sym_349.AuxStruct24 (aux_sym_349.aux_sym_9056 d t)) = 17 + 3 * aux_sym_349.aux_sym_9056 d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ auxDef_6295 d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ auxDef_6295 d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold auxDef_3927 auxDef_13322 auxDef_12660
  generalize aux_sym_349.aux_sym_5822 d (aux_sym_349.aux_sym_9056 d t) 4 (aux_sym_349.aux_sym_9989 4 d t) (auxDef_9730 (aux_sym_349.aux_sym_9989 4 d t)) (auxDef_14221 (aux_sym_349.aux_sym_9989 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := aux_sym_4781.AuxNs4956.aux_lem_21518.1 k
  have h_step_3248 : k ≤ aux_sym_4781.AuxNs4956.auxDef_10304 k := le_trans (by nlinarith) hs
  have hle : auxDef_6295 d t ≤ aux_sym_4781.AuxNs4956.auxDef_10304 k := by
    unfold auxDef_6295
    rw [← hcard]
    calc Fintype.card (aux_sym_349.AuxStruct24 (aux_sym_349.aux_sym_9056 d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ aux_sym_4781.AuxNs4956.auxDef_10304 k := hs
  exact aux_sym_4781.AuxNs4956.aux_lem_21518.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (auxDef_6295 d t) (aux_sym_4781.AuxNs4956.auxDef_10304 k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans h_step_3248) (h3.trans h_step_3248))

end aux_sym_5167.AuxNs6095
