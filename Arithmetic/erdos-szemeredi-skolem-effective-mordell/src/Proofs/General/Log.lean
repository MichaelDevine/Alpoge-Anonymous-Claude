import Proofs.General.AuxLemmas403
import Proofs.General.AuxLeLemmas39
import Proofs.General.LogDefs

namespace aux_sym_5167.AuxNs2305.AuxNs2522
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.AuxNs6654 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2305.AuxNs6858 aux_sym_5167.AuxNs2305.AuxNs3864 AuxNs4304
open scoped Nat

theorem aux_sym_6007 : AuxStruct341 := by
  have h_step_6393 := aux_lem_11528 aux_lem_15788 aux_lem_19742
  have h_step_877 : matrixDetComplexDef_26 := aux_lem_22753 AuxNs6580.aux_lem_19622
  have hU := aux_lem_29945 aux_lem_32067
  have hT := aux_lem_7517 hU
  exact ⟨aux_lem_21332, aux_lem_29652, aux_lem_23431,
    aux_lem_26737
      (aux_lem_31305 (aux_lem_31799 aux_lem_2968))
      (aux_lem_15473 (aux_lem_3777 aux_lem_2659 hT))
      (aux_lem_32586 (aux_lem_19759 hU) (aux_lem_18264
        (aux_lem_2809 hU aux_lem_2659 hT)))
      (aux_lem_15831 (aux_lem_25703 aux_lem_30644 hU)),
    aux_lem_5114 (aux_lem_17800 aux_lem_32920),
    aux_lem_18242 aux_lem_32920 aux_lem_15788 aux_lem_19742 h_step_877
      aux_lem_22357
      (aux_lem_13451 AuxNs6580.aux_lem_19622 aux_lem_11827 aux_lem_32424)
      aux_lem_8284 (aux_lem_6247 aux_lem_5634
        (fun _ => ⟨2, two_pos, fun _ hM hd => aux_lem_23289 hM (even_iff_two_dvd.mpr hd)⟩)
        aux_lem_15788 h_step_6393 h_step_877 (aux_lem_4865 aux_lem_15788 h_step_6393))
      aux_lem_11528 aux_lem_4865 aux_lem_5046 aux_lem_25052
      aux_lem_7735 aux_lem_615 aux_lem_7906,
    aux_lem_18381, aux_lem_1173, aux_lem_21234, aux_lem_24865,
    aux_lem_20547, aux_lem_28467⟩

noncomputable def auxDef_13025 : ℕ → ℕ :=
  auxDef_12842 auxDef_7617 auxDef_2937 auxDef_1384 (fun _ => 4) (fun _ => 12) auxDef_7943

theorem aux_lem_29513 : auxDef_6120 auxDef_13025 auxDef_13800 auxDef_5372 auxDef_11818 :=
  aux_lem_14582 (aux_lem_32414 computable_le_lem_12.1.1 computable_le_lem_12.1.2.1
    (B := auxDef_1384) aux_lem_3005 aux_lt_lem_981
    (aux_lt_lem_41 aux_lem_23386 AuxNs6580.aux_lem_19046) computable_le_lem_12.1.2.2)
    aux_lem_2232 aux_lt_lem_1204 fun _ _ hM hd => aux_lem_1341 hM hd

def auxDef_12840 (g M : ℕ) : ℕ := auxDef_13800 g M * (auxDef_5372 g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g

theorem log_le_lem_149 (g M : ℕ) : Real.log (auxDef_13800 g M * (auxDef_5372 g M)! ^ (6 * g) : ℕ) -
    Real.log ((2 * Real.pi) ^ g * √(auxDef_11818 g M)) ≤ auxDef_12840 g M := by
  have hA : (1 : ℝ) ≤ (16 * (2 * (g + 1)!) ^ g : ℕ) := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity))
  have hb : auxDef_11818 g M = ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ)⁻¹ := by
    rw [auxDef_11818, one_div_pow]; push_cast; field_simp
  rw [auxDef_12840, Nat.cast_add, hb]
  generalize ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ) = A at hA
  have h₁ := Real.log_nonneg (one_le_pow₀ (n := g) (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]))
  have h₂ := Real.log_le_self (zero_le_one.trans hA)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_inv]
  linarith [Real.log_le_self (Nat.cast_nonneg (auxDef_13800 g M * (auxDef_5372 g M)! ^ (6 * g)))]

theorem aux_lem_30357 (S : AuxNs4886.AuxNs5867) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : AuxNs6656.numberFieldMatrixFinrankDef_2 M₁ C₁)
    {C : ℕ → ℕ → ℕ → ℕ}
    (le : ∀ g n d, aux_sym_9884 M₁ (fun g => auxDef_13025 g * auxDef_13025 g) C₁ auxDef_12840 g n d ≤ C g n d) :
    aux_decl_789 ∧ AuxNs2072 C ∧ numberFieldRingHomAlgHomDef_6 C :=
  aux_lem_28438 aux_sym_6007 S hθ aux_lem_29513 (fun g M hM hd =>
    aux_lem_19140 g M hM ((aux_lem_29513 g).2 M hM hd).2.2.2.2.1) log_le_lem_149 le

theorem aux_le_lem_3407 {H : ℕ → ℕ} (h : aux_sym_8606 H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ) :
    aux_sym_9884 M₁ (fun g => L₁ g * L₂ g * L₃ g * (L₁ g * L₂ g * L₃ g)) (fun g n M d => C₁ (g + n + M + d))
      (fun g M => N g M * (δ g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g) g n d ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.aux_le_lem_6 (h.aux_sym_266 hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  unfold aux_sym_9884 auxDef_11521
  refine h.aux_sym_266 (i := 199) (h.aux_sym_266 (i := 198) ?_ (aux_lem_504 h (n := 100) 97 ?_ fun _ _ => ?_)) ?_
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply two hM | apply two hN
    | apply two hδ | apply aux_lem_2614 h h₁ | apply aux_lem_2614 h h₂ | apply aux_lem_2614 h h₃ | apply aux_lem_2614 h hC
    | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55 | beta_reduce

theorem aux_lem_10981 (S : AuxNs6656.AuxNs5867) (S' : AuxNs4886.AuxNs5867) {M₃ : ℕ → ℕ → ℕ} (hA : AuxNs6656.auxDef_125 M₃)
    (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) :
    aux_decl_789 ∧ (AuxNs2072 fun g n d => ack 28 (g + n + d + 5)) ∧ numberFieldRingHomAlgHomDef_6 fun g n d => ack 28 (g + n + d + 5) := by
  have hN := aux_lem_24661
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (aux_le_lem_4464 (m := 25) (by omega) _)
  refine aux_lem_30357 S' (aux_lem_8039 S hA) fun g n d => ?_
  rw [Nat.add_comm _ 5]
  exact (aux_le_lem_10349 (m := 26) (by omega) (aux_le_lem_3407 (C₁ := fun t => ack 23 (t + 5)) (aux_lem_22480 (by omega))
    (fun g n => up (aux_le_lem_274 hM g n) (by omega)) (fun g M => up ((computable_le_lem_12.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (aux_lem_13401 g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) aux_lem_10070 aux_lem_20569
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (aux_lem_20569 g) (by omega)) (fun t => up le_rfl (by omega)) g n d) (by omega)).trans
      (aux_le_lem_1409 27 5 _)

end aux_sym_5167.AuxNs2305.AuxNs2522
