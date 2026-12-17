import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

section
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aux_le_lem_7445 {K : aux_sym_190 d n} (hK : K.AuxNs2514) : K.aux_sym_10236 + K.S.aux_sym_8911 ≤ K.L := by
  have h1 := hK.aux_sym_9445.2.2.1
  have h2 := hK.aux_le_lem_17 hK.aux_lt_lem_956.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.aux_lt_lem_956.le (hK.aux_lt_lem_883 60).le
  show _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem aux_le_lem_6341 {K : aux_sym_190 d n} (hK : K.AuxNs2514) : K.L ≤ K.J :=
  div_le_self hK.aux_lt_lem_956.le (hK.aux_le_lem_73 13)

theorem of_nnreal_lem_243 {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.AuxNs2514) (aux_sym_1168 : AuxNs2081 K dep τ)
    (R : AuxNs62 K dep τ) (β : aux_sym_788 dep) (i : ℕ) (hi : i + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) :
    K.NnrealCardSumStruct2 R.Z (aux_decl_53 K dep) (aux_decl_713 K dep β (i + 1)) (aux_decl_713 K dep β i) (aux_sym_7430 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (aux_sym_1168.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1
  have aux_sym_8999 : i ≤ K.Q ^ 13 + 1 := (Nat.le_succ i).trans hi1
  refine ⟨R.aux_sym_662, fun δ => (aux_sym_1168.size δ).2, aux_sym_1168.card.1, ?_, ?_, R.aux_sym_4476.1, R.aux_sym_4476.2, ?_, aux_sym_1168.sum.2.1⟩
  · intro h
    have := (aux_sym_1168.aux_sym_10164 β β (i + 1) i hi1 aux_sym_8999 h).2
    omega
  · rw [aux_sym_1168.fld_2521 β i aux_sym_8999, aux_sym_1168.fld_2521 β (i + 1) hi1]
    have h1 := aux_le_lem_7445 hK
    have h2 := hK.aux_sym_9445.2.1
    push_cast
    linarith
  · have e1 : (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep β (i + 1), j)) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) (i + 1) :=
      funext fun j => aux_sym_1168.fld_2136 β (i + 1) j hi
    have e0 : (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep β i, j)) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) i :=
      funext fun j => aux_sym_1168.fld_2136 β i j (Nat.le_of_succ_le hi)
    rw [e1, e0]
    exact aux_sym_1168.aux_sym_10025 β i
end

theorem aux_lem_10275 : auxDef_3819 := by
  intro aux_sym_8572 aux_sym_9492 aux_sym_2777 aux_sym_9680 A d n ι _ _ K dep τ hK hS R aux_sym_9663 M h_step_54306 hM hMb
  obtain ⟨-, -, -, -, -, -, -, aux_sym_5135, aux_sym_7521, aux_sym_5815, aux_sym_3474, aux_sym_9544, -, aux_sym_3036, -⟩ := aux_sym_8572.aux_sym_5317
  obtain ⟨-, -, -, transfer, -⟩ := aux_sym_8572.rep
  have hN := hK.num
  have aux_sym_1168 := aux_sym_9492 K dep τ hN hS
  have aux_sym_2765 := aux_sym_2777 K hN
  have hμ := hN.aux_le_lem_9047
  have h_step_49494 := aux_sym_5815 K.S (Finset.univ : Finset (aux_sym_404 K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + aux_decl_53 K dep (aux_decl_713 K dep x.1 x.2) + K.aux_sym_10236 ≤ aux_decl_53 K dep (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → aux_sym_8306 (A := A) (q := P) R.Z ((A.pl P).aux_sym_344 ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1))
          (v (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (aux_decl_713 K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.aux_sym_5656 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 x.1)
      · exact aux_sym_5135 K.S _ _ _ _ (aux_sym_9680 K hK R.Z (aux_decl_53 K dep) _ _ (aux_sym_7430 K dep τ) R.yp
          (of_nnreal_lem_243 hN aux_sym_1168 R x.1 x.2 hx)) le_rfl fun P _ h _ => h
      · exact aux_sym_5135 K.S 0 _ _ _ (aux_sym_9544 K.S _ fun P _ h => absurd h hx) hμ fun P _ h => h
  have hy₀ : K.S.AuxNs1402 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    refine aux_sym_2765.low _ _ (aux_sym_2765.smul (K.Q ^ 24) 1 R.y₀ R.fld_1797.1) ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by have := hN.fld_374; omega) (by norm_num)
  have h_step_5210 := aux_sym_5815 K.S aux_sym_9663.toFinset K.S.aux_sym_5341
    (fun ω P => A.aux_sym_139 P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => aux_sym_5135 K.S _ _ _ _
      (transfer K.S _ _ hy₀ (aux_sym_2765.low 1 _ (R.fld_2 ω).1 (hN.aux_le_lem_971 60))) le_rfl fun P _ h => h.1
  have h_step_47231 := aux_sym_3036 K.S M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMb)
  have aux_sym_6767 := aux_sym_7521 K.S _ _ _ _ (aux_sym_7521 K.S _ _ _ _ h_step_49494 h_step_5210) h_step_47231
  have hU : ((Finset.univ : Finset (aux_sym_404 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast aux_sym_1168.card.2.1
  have h_step_4224 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.aux_le_lem_42 (show 1 ≤ 15 by norm_num)
  have hC : (aux_sym_9663.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le aux_sym_9663).trans h_step_54306) h_step_4224
  have h_step_45969 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hN.aux_le_lem_42 (show 1 ≤ 20 by norm_num)
  have h_step_38694 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right h_step_45969 hN.aux_lt_lem_956.le).trans hN.aux_le_lem_5942
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.aux_le_lem_3416]) hμ
  have h_step_32040 := mul_le_mul_of_nonneg_right hU hμ
  have h_step_8071 := mul_le_mul hC hN.aux_sym_5341.2.1 hN.aux_sym_5341.1 (hN.aux_lt_lem_883 15).le
  have h_step_40367 := mul_le_mul_of_nonneg_right (hN.aux_le_lem_2126 (show 15 < 60 by norm_num)) hμ
  have h_step_11976 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.aux_lt_lem_883 15).le hμ
  obtain ⟨q, hq, ⟨h_step_32101, h_step_4248⟩, h_step_44009, -⟩ := aux_sym_3474 K.S _ _ aux_sym_6767 (hN.card_lt_lem_9 (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.S.aux_sym_8911 := (K.S.hP q hq).2
  have h_step_49658 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have h_step_45742 := aux_le_lem_7445 hN
  have h_step_21020 := hN.aux_sym_9445.2.1
  have hzJ := hN.aux_sym_9445.2.2.1
  have h_step_3617 := aux_le_lem_6341 hN
  have hpos : 0 ≤ (K.L - K.aux_sym_10236) / Real.log (q : ℕ) := div_nonneg (by linarith) h_step_49658.le
  have hhi : (⌊(K.L - K.aux_sym_10236) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) ≤ K.L - K.aux_sym_10236 :=
    (le_div_iff₀ h_step_49658).1 (Nat.floor_le hpos)
  have hlo : K.L - K.aux_sym_10236 < ((⌊(K.L - K.aux_sym_10236) / Real.log (q : ℕ)⌋₊ : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ h_step_49658).1 (Nat.lt_floor_add_one _)
  have h_step_8699 : 0 < ⌊(K.L - K.aux_sym_10236) / Real.log (q : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_step_49658).2 (by linarith))
  refine ⟨q, ⌊(K.L - K.aux_sym_10236) / Real.log (q : ℕ)⌋₊, ⟨hq, h_step_8699, by linarith, hhi, fun β i hi => ?_⟩, h_step_44009,
    fun ω hω => h_step_4248 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (aux_sym_1168.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1)
  have aux_sym_3898 : (⌊(K.L - K.aux_sym_10236) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) + aux_decl_53 K dep (aux_decl_713 K dep β i) + K.aux_sym_10236 ≤
      aux_decl_53 K dep (aux_decl_713 K dep β (i + 1)) := by
    rw [aux_sym_1168.fld_2521 β i hi1.le, aux_sym_1168.fld_2521 β (i + 1) hi1]
    push_cast
    linarith
  exact h_step_32101 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ aux_sym_3898 (by linarith [hN.aux_sym_9445.1])

end aux_sym_5167.E.AuxStruct286
