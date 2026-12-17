import Proofs.Finset.FinsetListOption

noncomputable section
namespace aux_sym_5167.E.AuxNs3967.aux_sym_8188
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)

theorem eval_le_lem_21 (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏] (val : aux_sym_6738 T → 𝔏) :
    (G.AuxStruct286.AuxStruct4 T.dep s (V := aux_sym_3628 T)).eval val ≤ (G.AuxStruct286.M T.dep s (V := aux_sym_3628 T)).eval val := by
  rw [G.AuxStruct286.AuxStruct4, aux_sym_7815.eval_eq_lem_21]
  exact inf_le_left

theorem eval_le_lem_10 (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏] (val : aux_sym_6738 T → 𝔏)
    (a : aux_sym_5167.AuxNs4792 T.ι (aux_sym_3628 T)) :
    (G.AuxStruct286.S T.dep s a).eval val ≤ (G.AuxStruct286.M T.dep s (V := aux_sym_3628 T)).eval val := by
  cases a <;>
  · rw [G.AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21]
    exact sup_le inf_le_left (eval_le_lem_21 T s val)

theorem aux_lem_10636 : evalDef_20 := by
  intro T s 𝔏 _ val b x
  rw [up, aux_sym_7815.eval_eq_lem_132]
  induction x with
  | atom a => exact eval_le_lem_10 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem eval_le_lem_5 (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏] (val : aux_sym_6738 T → 𝔏)
    (β : G.aux_sym_788 T.dep) :
    (G.AuxStruct286.aux_sym_1920 T.dep s β (V := aux_sym_3628 T)).eval val ≤ val ⟨(0 : aux_sym_3628 T), 0, Pi.single β 1, 0⟩ := by
  rw [G.AuxStruct286.aux_sym_1920, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_7815.eval_eq_lem_46]
  exact inf_le_right

theorem aux_lem_17978 : evalDef_9 := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.aux_sym_788 T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.AuxStruct286.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (aux_sym_7815.eval_iff_of_list_lem val).1
      (le_refl ((aux_sym_7815.listDef_6 (G.AuxStruct286.aux_sym_1920 T.dep s β₀ (V := aux_sym_3628 T)) (l.map (G.AuxStruct286.aux_sym_1920 T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (eval_le_lem_5 T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (eval_le_lem_5 T s val _)

end aux_sym_5167.E.AuxNs3967.aux_sym_8188
