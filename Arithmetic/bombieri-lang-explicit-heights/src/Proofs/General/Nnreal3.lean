import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem aux_lem_6372 : auxDef_2028 := by
  intro aux_sym_8572 aux_sym_798 aux_sym_5381 A d n ι _ _ K dep τ a hK _ w x b hx h_step_14260 hD
  have aux_sym_9774 := aux_sym_798 K hK
  have aux_sym_10087 := aux_sym_5381 K hK (AuxStruct196 dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_step_30786, hComp⟩ := aux_sym_8572.aux_sym_10485
  obtain ⟨h_step_36575, hL2, h_step_25146, h_step_4030⟩ := hK.aux_le_lem_3465
  set L : ℕ := ⌈K.aux_sym_5656 4⌉₊
  have hx1 : K.AuxNs1457 1 x := hx.1
  obtain ⟨hfin, aux_sym_9320, h_step_14152⟩ := hx1
  obtain ⟨hrf, h_step_32379, h_step_16192, hrn, -, c, hc1, aux_sym_514, h_step_26491⟩ :=
    aux_sym_8572.exact.aux_sym_9739 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.aux_sym_10069 hfin aux_sym_9320 h_step_25146
  set r := AuxNs1028.AuxNs6111.aux_sym_5108 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have aux_sym_4352 : K.AuxNs1457 2 r := by
    unfold aux_sym_190.AuxNs1457
    refine ⟨hrf, h_step_32379.mono (by omega), ?_⟩
    have h0 := hK.aux_lt_lem_780
    push_cast at h_step_14152 ⊢
    linarith
  have h_step_15018 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.fld_374.trans (Nat.le_self_pow (by norm_num) _))
  have h_step_8966 : K.aux_sym_7899 r := aux_sym_9774.mid 2 r aux_sym_4352 h_step_15018
  have h_step_6162 := aux_sym_10087.aux_sym_1785 a.F w x (K.aux_sym_5656 60) 100 1 hx
  have h_step_15399 := hComp K.S a.F x (K.aux_sym_5656 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (AuxNs6111.nnrealDef_176 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (AuxNs6111.of_nnreal_lem_246 _ _) (AuxNs6111.of_nnreal_lem_459 _ _) h_step_6162
  have hπ := hK.aux_sym_10912.1
  have hμ := hK.aux_le_lem_9047
  have h_step_33051 := hK.aux_le_lem_73 10
  have h_step_47814 : AuxNs96.auxDef_12039 K.S a.F r (K.aux_sym_5656 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    h_step_30786 K.S a.F r _ _ _ _ _ _ h_step_15399 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.aux_sym_5656 60) h_step_8966 (hK.aux_lt_lem_457 60).le h_step_47814
  have aux_sym_5952 := hK.aux_lt_lem_956
  have aux_sym_6910 := hK.aux_le_lem_6335
  have h_step_17263 : 0 ≤ K.lam * K.J := by positivity
  have aux_sym_1340 : (K.Q : ℝ) * K.aux_sym_5656 10 = K.aux_sym_5656 9 := hK.aux_eq_lem_13852 9
  have h_step_48599 : (K.Q : ℝ) ^ 11 * K.aux_sym_5656 60 = K.aux_sym_5656 49 := hK.aux_eq_lem_9808 (a := 11) (i := 49) (j := 60) rfl
  have aux_sym_8291 : K.aux_sym_5656 4 * K.aux_sym_5656 4 = K.aux_sym_5656 8 * K.lam := aux_sym_190.AuxNs2514.aux_eq_lem_7133 (K := K) 4 4
  have aux_sym_5592 := hK.aux_le_lem_760 (i := 9) (j := 40) (by norm_num)
  have h_step_46207 := hK.aux_le_lem_760 (i := 9) (j := 49) (by norm_num)
  have aux_sym_5558 := hK.aux_le_lem_760 (i := 8) (j := 9) (by norm_num)
  have aux_sym_2364 := hK.aux_lt_lem_457 4
  have h_step_6081 := hK.aux_lt_lem_457 10
  have h_step_21628 := hK.aux_lt_lem_457 40
  have t1 : K.aux_sym_5656 10 * K.J * aux_sym_2804 r.aux_sym_2728 ≤ K.aux_sym_5656 9 * (K.lam * K.J) := by
    calc K.aux_sym_5656 10 * K.J * aux_sym_2804 r.aux_sym_2728 ≤ K.aux_sym_5656 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans h_step_14260) (by positivity)
      _ = (K.Q * K.aux_sym_5656 10) * (K.lam * K.J) := by ring
      _ = K.aux_sym_5656 9 * (K.lam * K.J) := by rw [aux_sym_1340]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.aux_sym_5656 60 = K.aux_sym_5656 49 * (K.lam * K.J) := by
    rw [← h_step_48599]; ring
  have aux_sym_9222 : K.aux_sym_5656 40 * K.J ≤ K.aux_sym_5656 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left aux_sym_6910 (mul_nonneg h_step_21628.le aux_sym_5952.le)
    nlinarith
  have aux_sym_8421 : K.aux_sym_5656 49 * (K.lam * K.J) + K.aux_sym_5656 40 * (K.lam * K.J) ≤ K.aux_sym_5656 9 * (K.lam * K.J) :=
    by nlinarith
  have aux_sym_9739 : 4 * (K.aux_sym_5656 9 * (K.lam * K.J)) ≤ K.aux_sym_5656 8 * (K.lam * K.J) := by nlinarith
  have aux_sym_6355 : -logDef_120 d a.q a.Λ r + logDef_120 d a.q a.Λ x ≤ K.aux_sym_5656 8 * (K.lam * K.J) := by
    have hD' : logDef_120 d a.q a.Λ x ≤ 2 * (K.aux_sym_5656 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast aux_sym_514
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have h_step_22485 : (0 : ℝ) < L := by exact_mod_cast h_step_25146
    have h1 : (L : ℝ) * AuxNs3026 d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.aux_sym_5656 4 * K.J)) := mul_lt_mul_of_pos_left hlt h_step_22485
    have h2 : (L : ℝ) * (-(K.aux_sym_5656 4 * K.J)) ≤ K.aux_sym_5656 4 * (-(K.aux_sym_5656 4 * K.J)) :=
      mul_le_mul_of_nonpos_right h_step_36575 (by nlinarith)
    have h3 : K.aux_sym_5656 4 * (-(K.aux_sym_5656 4 * K.J)) = -(K.aux_sym_5656 8 * (K.lam * K.J)) := by
      rw [show K.aux_sym_5656 4 * (-(K.aux_sym_5656 4 * K.J)) = -((K.aux_sym_5656 4 * K.aux_sym_5656 4) * K.J) by ring, aux_sym_8291]; ring
    linarith

end aux_sym_5167.E.AuxStruct286
