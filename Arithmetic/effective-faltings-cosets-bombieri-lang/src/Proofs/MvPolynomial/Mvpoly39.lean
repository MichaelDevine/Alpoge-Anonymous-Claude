import Proofs.MvPolynomial.Mvpoly11
import Proofs.MvPolynomial.MvpolySubmodulePrime9
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe5

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

theorem aux_lem_28868 (h_step_22260 : AuxNs4567) (h_step_36222 : AuxNs6052) (h_step_48224 : AuxNs629) (h_step_49494 : AuxNs5599)
    (h_step_28045 : AuxNs854) (h_step_19127 : AuxNs4850) (h_step_37681 : AuxNs1871) (h_step_39765 : AuxNs1224) (h_step_33449 : AuxNs3484)
    (hInv : AuxNs3318) (h_step_36338 : AuxNs4905) (hRoot : AuxNs989) (h_step_16022 : AuxNs1106) (h_step_25660 : AuxNs2962)
    (h_step_54228 : AuxNs4758) (h_step_33728 : AuxNs4617) (h_step_50015 : mvpolySumDef) (h_step_17529 : AuxNs4563)
    (h_step_41544 : AuxNs1623) : primeProdDef_3 := by
  intro q s l m κ d r k hC hd hq hr hl hk p _ hp L τ hτ
  have hE : 1 ≤ auxDef_4798 d q s l m κ (d + 1) := by
    unfold auxDef_4798 auxDef_9390
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX : 0 < 100 * d * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by positivity)
  have hY : 0 < auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1) := by omega
  have hSB : aux_decl_644 d q r s l m κ =
      100 * d * q * r ^ 4 * (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1)) := rfl
  have aux_sym_4352 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * d * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * d * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ auxDef_4798 d q s l m κ (d + 1) := by
      unfold auxDef_4798 auxDef_9390
      have : 1 ≤ (8 * d) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1)) hX
    omega
  have cert : ∀ i, ∃ (h : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) h ∈
        wittSubmoduleDef_3 p (aux_sym_1256.aux_sym_7932 p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ :=
    fun i => hC p (aux_sym_1256.aux_sym_7932 p) (L.root i) (r ^ 2) (L.coeff_fld_2 i) aux_sym_4352 hκ
  choose h δ hh using cert
  refine ⟨finsetSumDef_119 d (auxDef_10147 q s l m) (auxDef_4798 d q s l m κ) δ, ?_⟩
  rw [← h_step_19127 (aux_sym_1256.aux_sym_7932 p) d r (auxDef_10147 q s l m) (auxDef_4798 d q s l m κ) h δ]
  have h_step_3248 : 2 * (aux_decl_644 d q r s l m κ / 2) ≤ k := by omega
  refine aux_sym_5167.A.mem_of_submodule_lem_39 (F := fun j => aux_sym_2528 p (auxDef_654 d r m) (aux_sym_1256.aux_sym_7932 p)
    (mvpolyProdDef_7 (aux_sym_1256.aux_sym_7932 p) d r (auxDef_10147 q s l m) (auxDef_4798 d q s l m κ) h δ j)) hd h_step_3248 ?_ ?_ ?_
  · exact h_step_41544 hInv h_step_36338 hRoot h_step_16022 h_step_25660 h_step_54228 h_step_33728 h_step_50015
      (h_step_17529 hInv h_step_36338 hRoot h_step_16022 h_step_25660 h_step_54228 h_step_33728 h_step_50015) h_step_37681 h_step_39765 h_step_33449 h_step_22260 h_step_36222 q s l m κ d r k hd (by omega) hr hl hk p hp L h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1, (hh i).2.2.2⟩) τ hτ
  · intro j hj _
    exact h_step_49494 h_step_22260 h_step_36222 h_step_48224 q s l m κ d r k hd (by omega) hr hk p hp L h δ
      (fun i => ⟨(hh i).1, (hh i).2.1, (hh i).2.2.1⟩) j hj
  · intro j hj1 hj2
    obtain ⟨h1, h2⟩ := h_step_28045 q s l m κ d r hd (by omega) hr p (aux_sym_1256.aux_sym_7932 p) h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1⟩) τ hτ j hj1 hj2
    exact ⟨aux_sym_6919.2 fun a ha => le_trans (aux_sym_6919.1 h1 a ha) (by exact_mod_cast hk), h2⟩

end aux_sym_5167.AuxNs477.aux_sym_9507
