import Proofs.Finset.FinsetListOption

noncomputable section
namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem aux_eq_zero_lem_989 {𝔏 : Type} [Lattice 𝔏] [AuxStruct315 𝔏] {a b : 𝔏} (hab : a ≤ b) : AuxStruct315.rel a b = 0 := by
  simp [AuxStruct315.rel, inf_eq_left.mpr hab]

theorem aux_lem_14196 : auxDef_13246 := by
  unfold auxDef_13246 auxDef_7660
  intro h_step_9421 h_step_23767 h_step_1921 _ h_step_1762 hRS hW h_step_50846 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aux_sym_6746 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, h_step_40765⟩ := hRS T hH.wf r hr
  obtain ⟨h_step_19603, h_step_15656⟩ := h_step_40765 f hf
  have h_step_33556 : aux_decl_877 f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have h_step_21640 := h_step_1921 T s m hH f.P h_step_19603
  have h_step_38972 := h_step_1921 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨h_step_15656, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have aux_sym_2965 : aux_decl_877 (up T s false f.P) + aux_decl_877 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := h_step_1762 T s m hH false f.P
    have h2 := h_step_1762 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : aux_decl_877 (aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ)) : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * aux_decl_877 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (h_step_33556.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * aux_decl_877 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.aux_sym_7907 r hr f hf S (P ⊓ O) K
  have e2 := L.aux_sym_1447 r hr f hf (P ⊓ O) K
  have h_step_1573 : P ⊓ O ≤ K := (h_step_50846 T s L.val r).2 f hf
  rw [aux_eq_zero_lem_989 h_step_1573, mul_zero] at e2
  have aux_sym_7858 := L.aux_sym_1935 r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have aux_sym_755 := L.aux_sym_7907 r hr f hf S aux_sym_6746 O
  have aux_sym_6595 := L.aux_sym_1447 r hr f hf S P
  have aux_sym_8197 := L.aux_sym_1447 r hr f hf S aux_sym_6746
  have h_step_33036 := h_step_23767 T s m dp w ε L hH hε hw r hr f hf
  have aux_sym_8291 := h_step_9421 T s m dp w ε L hε none _ _ h_step_21640 h_step_38972 aux_sym_2965
  change L.aux_sym_9982 r f S (P ⊓ O) ≤ L.aux_sym_9982 r f S P + L.aux_sym_9982 r f S O + L.io P O at aux_sym_7858
  change L.io P O ≤ 3 * w * ε at aux_sym_8291
  change L.aux_sym_9982 r f S K ≤ c * (AuxStruct315.rel S P + AuxStruct315.rel S aux_sym_6746) + 10 * w * ε
  rw [mul_add]
  linarith

end aux_sym_5167.E.AuxNs3967
