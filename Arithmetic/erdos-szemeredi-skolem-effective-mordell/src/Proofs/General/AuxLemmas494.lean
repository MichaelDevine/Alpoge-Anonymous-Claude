import Proofs.General.AuxLemmas83
import Proofs.NumberField.NumberFieldMatrixFinrank7

namespace aux_sym_5167.AuxNs2305.AuxNs3063
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs6654 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2305.AuxNs6858 aux_sym_5167.AuxNs2305.AuxNs3864
open aux_sym_5167.AuxNs2305.AuxNs2522 AuxNs4304
open scoped Nat

noncomputable def aux_sym_217 (g n : ℕ) : ℕ :=
  8 * auxDef_3827 auxDef_11843 (8 * g) n * (auxDef_13025 (8 * g) * auxDef_13025 (8 * g))

theorem aux_sym_1705 (g n : ℕ) : 0 < aux_sym_217 g n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (aux_lem_31460 _ n).1) (Nat.mul_pos (aux_lem_29513 _).1 (aux_lem_29513 _).1)

theorem aux_lem_17591 : AuxNs585 (fun g => auxDef_13025 g * auxDef_13025 g) fun g M => auxDef_12840 g M :=
  (aux_lem_29628 (aux_lem_17475 aux_sym_6007.aux_sym_3533 aux_sym_6007.aux_sym_3263 aux_sym_6007.form aux_sym_683 aux_lem_24929
    (aux_lem_8126 aux_sym_6007.aux_sym_3533 aux_sym_683) (aux_lem_26881 aux_sym_6007.aux_sym_4612 (aux_lem_2315 aux_sym_683)))
    aux_lem_1611 aux_lem_30098 _ _ _ _ _ aux_lem_29513 (fun g => (aux_lem_29513 g).1) fun g M hM hd =>
      aux_lem_19140 g M hM ((aux_lem_29513 g).2 M hM hd).2.2.2.2.1).mono log_le_lem_149

theorem aux_le_lem_2545 {H : ℕ → ℕ} (h : aux_sym_8606 H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ)
    {R : ℕ → ℕ → ℕ} (hR : R g n = 8 * M₁ (8 * g) n *
      (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g) * (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g)))) :
    auxDef_1349 R C₁ g n d + (N (8 * g) (R g n) * (δ (8 * g) (R g n))! ^ (6 * (8 * g)) +
      16 * (2 * (8 * g + 1)!) ^ (8 * g)) + 1 ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.aux_le_lem_6 (h.aux_sym_266 hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  have hR' : R g n ≤ H^[30] (g + n + d) := by
    rw [hR]
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply two hM | apply aux_lem_2614 h h₁
      | apply aux_lem_2614 h h₂ | apply aux_lem_2614 h h₃ | apply h.aux_sym_351
  have hS : g + R g n + d ≤ H^[32] (g + n + d) :=
    h.aux_sym_266 (i := 31) (h.aux_sym_266 (i := 30) (h.up hg (by omega)) hR') (h.up hd (by omega))
  have hD : AuxNs5712.auxDef_743 (g + R g n + d) ≤ H^[100] (g + n + d) := by
    unfold AuxNs5712.auxDef_743
    repeat' with_reducible first
      | exact h.up hS (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
      | apply h.aux_sym_32 | apply h.aux_le_lem_55
  unfold auxDef_1349 AuxNs5712.auxDef_7910
  generalize AuxNs5712.auxDef_743 (g + R g n + d) = D at hD
  generalize R g n = r at hR'
  clear hR hS
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply two hN | apply two hδ
    | apply aux_lem_2614 h hC | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_le_lem_4890 (g n d : ℕ) : auxDef_1349 aux_sym_217 (fun t => ack 23 (t + 5)) g n d +
    auxDef_12840 (8 * g) (aux_sym_217 g n) + 1 ≤ ack 28 (g + n + d + 5) := by
  have hN := aux_lem_24661
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (aux_le_lem_4464 (m := 25) (by omega) _)
  rw [Nat.add_comm _ 5]
  exact (aux_le_lem_10349 (m := 26) (by omega) (aux_le_lem_2545 (C₁ := fun t => ack 23 (t + 5)) (aux_lem_22480 (by omega))
    (fun g n => up (aux_le_lem_274 aux_le_lem_10669 g n) (by omega))
    (fun g M => up ((computable_le_lem_12.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (aux_lem_13401 g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) aux_lem_10070 aux_lem_20569
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (aux_lem_20569 g) (by omega)) (fun t => up le_rfl (by omega)) g n d rfl) (by omega)).trans
      (aux_le_lem_1409 27 5 _)

theorem aux_decl_512 : numberFieldMvpolyMatrixDef_47 ∧ numberFieldMvpolyMatrixDef_43 ∧ numberFieldMvpolyMatrixDef_40 :=
  ⟨aux_lem_17446 aux_lt_lem_1242.2 aux_lt_lem_1242.1 aux_lem_18856
      aux_lem_22357, aux_lem_17244 aux_lt_lem_1242.2 aux_lem_18856,
    aux_lem_17025 (aux_lem_1575 aux_lt_lem_1242.1 aux_lem_18856
      aux_lem_22357) aux_lem_17465 aux_lem_7125 aux_lem_5634
      aux_lem_27991 aux_lem_27617⟩

end aux_sym_5167.AuxNs2305.AuxNs3063
