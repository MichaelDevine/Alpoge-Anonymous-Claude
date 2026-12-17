import Proofs.Finset.FinsetListOption

noncomputable section
namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

variable {T : aux_sym_5167.AuxNs4834} {s : AuxStruct286} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem AuxNs1724.aux_le_lem_9046 (L : AuxNs1724 T s m dp w ε) {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules)
    {f : aux_sym_5167.AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.aux_sym_9982 r f S S' ≤ 0 := by
  have h0 : AuxStruct315.rel S S' = 0 := by simp [AuxStruct315.rel, inf_eq_left.mpr h]
  simpa [h0] using L.aux_sym_1447 r hr f hf S S'

theorem aux_lem_19554 : auxDef_10557 := by
  intro h_step_9421 _ h_step_39246 h_step_11312 h_step_1762 h_step_54138 h_step_32303 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.aux_sym_1412
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have h_step_2001 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : aux_sym_7815 (aux_sym_6738 T) := G.AuxStruct286.M T.dep s (V := aux_sym_3628 T)
  set O : aux_sym_7815 (aux_sym_6738 T) := G.AuxStruct286.AuxStruct4 T.dep s (V := aux_sym_3628 T)
  set Y : aux_sym_7815 (aux_sym_6738 T) := .atom (G.AuxStruct286.aux_sym_3679 T.dep s ((r.z, true) : aux_sym_3628 T) {f.ϖ} r.θ)
  set Y' : aux_sym_7815 (aux_sym_6738 T) := .atom (G.AuxStruct286.aux_sym_3679 T.dep s (0 : aux_sym_3628 T) {f.ϖ} (f.g + r.θ))
  have h_step_7981 : ((M ⊓ Y) ⊔ O).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T (some r.z) a) :=
    h_step_39246 T s m hH r.z {f.ϖ} r.θ ((h_step_32303 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have h_step_16159 : ((M ⊓ Y') ⊔ O).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T none a) :=
    h_step_11312 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((h_step_54138 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : aux_decl_877 (M ⊓ Y) + aux_decl_877 O ≤ w := by
    have h : aux_decl_877 (M ⊓ Y) + aux_decl_877 O ≤ 7 * m ^ 2 * 1 := h_step_1762 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have aux_sym_2887 : aux_decl_877 M + aux_decl_877 Y' ≤ w := by
    have h : aux_decl_877 M + aux_decl_877 Y' + aux_decl_877 O ≤ 7 * m ^ 2 * 1 :=
      h_step_1762 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have aux_sym_1244 := h_step_9421 T s m dp w ε L hε (some r.z) (M ⊓ Y) O h_step_7981.1 h_step_7981.2 sZ
  have aux_sym_3651 := h_step_9421 T s m dp w ε L hε none M Y' h_step_16159.1.1 h_step_16159.1.2 aux_sym_2887
  have con : L.aux_sym_9982 r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.aux_sym_3769 r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.aux_sym_1935 r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have aux_sym_7890 := L.aux_sym_7907 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have aux_sym_7706 := L.aux_sym_7907 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.aux_le_lem_9046 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.aux_le_lem_9046 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.aux_le_lem_9046 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.aux_le_lem_9046 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_45] at aux_sym_1244 aux_sym_3651 split meet
  have h_step_44696 : ε ≤ w * ε := by nlinarith
  show L.aux_sym_9982 r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

end aux_sym_5167.E.AuxNs3967
