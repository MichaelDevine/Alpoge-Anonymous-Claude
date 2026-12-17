import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs1157

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aux_le_lem_7445 {K : aux_sym_190 A n} (hK : K.AuxNs2514) : K.aux_sym_10236 + K.S.aux_sym_8911 ≤ K.L := by
  have h1 := hK.aux_sym_9445.2.2.1
  have h2 := hK.aux_le_lem_17 hK.aux_lt_lem_956.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.aux_lt_lem_956.le (hK.aux_lt_lem_883 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem aux_le_lem_6979 {K : aux_sym_190 A n} (hK : K.AuxNs2514) : 2 * K.aux_sym_10236 ≤ K.L := by
  have h1 := hK.aux_sym_9445.2.2.1
  have h2 := hK.aux_le_lem_17 hK.aux_lt_lem_956.le (show 13 < 60 by norm_num)
  have h3 := hK.aux_sym_9445.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.aux_lt_lem_956.le (hK.aux_lt_lem_883 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem aux_le_lem_6341 {K : aux_sym_190 A n} (hK : K.AuxNs2514) : K.L ≤ K.J :=
  div_le_self hK.aux_lt_lem_956.le (hK.aux_le_lem_73 13)

theorem aux_lem_20193 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (aux_sym_2765 : NnrealStruct3 K) {c : ℕ} (y : A.M.F)
    (hy : K.AuxNs1457 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.AuxNs1402 (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine aux_sym_2765.low _ _ (aux_sym_2765.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.fld_374; omega) (by omega)

theorem log_nnreal_le_lem_33 (aux_sym_9680 : AuxNs3586) {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.AuxNs2514) (aux_sym_2765 : FinsetCardStruct K.S) (aux_sym_1168 : AuxNs2081 K dep τ) (R : AuxNs62 K dep τ) (x : aux_sym_404 K dep) :
    K.S.AuxNs6603 K.μ fun P => (x.2 : ℕ) + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + aux_decl_53 K dep (aux_decl_713 K dep x.1 x.2) + K.aux_sym_10236 ≤
        aux_decl_53 K dep (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      aux_sym_8306 (X := A.X P.1) R.Z ((A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • R.yp))
        (aux_sym_805 (auxDef_2226 (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) (aux_decl_713 K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.aux_sym_5656 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (aux_sym_1168.aux_sym_9259 (G.aux_sym_788.aux_sym_73 x.1)).2.1
    have aux_sym_8999 : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have aux_sym_8036 : aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1) ≠ aux_decl_713 K dep x.1 x.2 := by
      intro h
      have := (aux_sym_1168.aux_sym_10164 _ _ _ _ hi1 aux_sym_8999 h).2
      omega
    have h_step_45076 : AuxNs75.int (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) = AuxNs75.int (aux_decl_713 K dep x.1 x.2) :=
      (aux_sym_1168.kind.1 _ _).trans (aux_sym_1168.kind.1 _ _).symm
    have aux_sym_3898 : aux_decl_53 K dep (aux_decl_713 K dep x.1 x.2) + 2 * K.aux_sym_10236 ≤
        aux_decl_53 K dep (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [aux_sym_1168.fld_2521 _ _ aux_sym_8999, aux_sym_1168.fld_2521 _ _ hi1]
      have := aux_le_lem_6979 hK
      push_cast
      linarith
    have e1 : (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1), j)) =
        aux_sym_6278 (G.aux_sym_788.aux_decl_404 x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => aux_sym_1168.fld_2136 _ _ j hx
    have e0 : (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep x.1 x.2, j)) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 x.1) x.2 :=
      funext fun j => aux_sym_1168.fld_2136 _ _ j (Nat.le_of_succ_le hx)
    have hint : aux_sym_437 (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact aux_sym_1168.aux_sym_10025 x.1 x.2
    exact aux_sym_2765.mono (aux_sym_9680 K hK R.Z (aux_decl_53 K dep) _ _ (aux_sym_7430 K dep τ) R.yp R.aux_sym_662
      (fun δ => (aux_sym_1168.size δ).2) aux_sym_1168.card.1 aux_sym_8036 h_step_45076 aux_sym_3898 R.aux_sym_4476.1 R.aux_sym_4476.2 hint) le_rfl
      fun P _ h _ => h
  · exact aux_sym_2765.mono (aux_sym_2765.of_forall (q := fun _ => True) fun _ _ => trivial) hK.aux_le_lem_9047
      fun _ _ _ h => absurd h hx

end AuxNs1157

open AuxNs1157 in
theorem aux_lem_10275 : auxDef_3819 := by
  intro aux_sym_4862 transfer aux_sym_9492 aux_sym_2777 aux_sym_9680 A n ι _ _ K dep τ hN hS R aux_sym_9663 M h_step_54306 hM hMb
  have aux_sym_2765 := aux_sym_4862 K.S
  have aux_sym_1168 := aux_sym_9492 K dep τ hN hS
  have mk := aux_sym_2777 K hN
  have hμ := hN.aux_le_lem_9047
  have h_step_17229 := hN.aux_sym_5341.1
  have h_step_32383 := hN.aux_le_lem_2325
  have h_step_49494 := aux_sym_2765.all (Finset.univ : Finset (aux_sym_404 K dep)) K.μ _
    fun x _ => log_nnreal_le_lem_33 aux_sym_9680 hN aux_sym_2765 aux_sym_1168 R x
  have h_step_41508 := aux_sym_2765.all (Finset.range K.j₀) (K.S.aux_sym_5341 + K.S.aux_sym_5341)
    (fun l P => A.B.aux_sym_139 P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.aux_sym_139 P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.aux_sym_5050.2.2 l (Finset.mem_range.1 hl).le).1
      have h_step_36991 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.fld_374; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have h_step_19032 := mk.low _ _ h_step_36991 (Nat.pow_le_pow_right hQ (by norm_num))
      exact aux_sym_2765.and
        (aux_sym_2765.mono (transfer K.S _ _ (aux_lem_20193 hN mk _ hU le_rfl) h_step_19032).2.2 le_rfl
          fun _ _ h => h.1)
        (aux_sym_2765.mono (transfer K.S _ _ (aux_lem_20193 hN mk _ h_step_36991 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.AuxNs1402 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.aux_sym_5050.2.2 0 (Nat.zero_le _)).1
    rw [R.aux_sym_5050.1] at h0
    exact aux_lem_20193 hN mk _ h0 (by norm_num)
  have h_step_5210 := aux_sym_2765.all aux_sym_9663.toFinset K.S.aux_sym_5341
    (fun ω P => A.B.aux_sym_139 P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => aux_sym_2765.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.fld_2411 ω).1 (hN.aux_le_lem_971 200))).2.2 le_rfl fun _ _ h => h.1
  have h_step_47231 := aux_sym_2765.depth M (K.Q * K.J) hM hMb
  have aux_sym_6767 := aux_sym_2765.and (aux_sym_2765.and (aux_sym_2765.and h_step_49494 h_step_41508) h_step_5210) h_step_47231
  have h_step_4224 := hN.aux_lt_lem_883 15
  have hU : ((Finset.univ : Finset (aux_sym_404 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast aux_sym_1168.card.2.1
  have h_step_8187 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.aux_le_lem_42 (show 1 ≤ 15 by norm_num)
  have h_step_21208 : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.aux_lt_lem_883 2]) (hN.aux_le_lem_2126 (show 2 < 15 by norm_num))
  have hC : (aux_sym_9663.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le aux_sym_9663).trans h_step_54306) h_step_8187
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have h_step_38694 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.aux_le_lem_42 (show 1 ≤ 20 by norm_num))
      hN.aux_lt_lem_956.le).trans hN.aux_le_lem_5942
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC h_step_32383 h_step_17229 h_step_4224.le
  have aux_sym_9222 : ((Finset.range K.j₀).card : ℝ) * (K.S.aux_sym_5341 + K.S.aux_sym_5341) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.aux_sym_5341 + K.S.aux_sym_5341)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.aux_lt_lem_883 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right h_step_21208 hμ
  have aux_sym_8421 : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.aux_le_lem_3416]) h_step_8187) hμ
  have h_step_40367 := mul_le_mul_of_nonneg_right (hN.aux_le_lem_2126 (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, h_step_1237⟩, hPc⟩, h_step_28935⟩ := aux_sym_2765.aux_sym_7923 aux_sym_6767 (hN.card_lt_lem_9 (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.aux_sym_8911 := (K.S.hP P hP).2
  have h_step_49658 : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have h_step_45742 := aux_le_lem_7445 hN
  have h_step_3617 := aux_le_lem_6341 hN
  have hzJ := hN.aux_sym_9445.2.2.1
  have hzs := hN.aux_sym_9445.1
  have hpos : 0 ≤ (K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) h_step_49658.le
  have hhi : (⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.aux_sym_10236 :=
    (le_div_iff₀ h_step_49658).1 (Nat.floor_le hpos)
  have hlo : K.L - K.aux_sym_10236 <
      ((⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ h_step_49658).1 (Nat.lt_floor_add_one _)
  have h_step_8699 : 0 < ⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_step_49658).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.aux_sym_3054 P hP).2, h_step_8699, by linarith, hhi, fun β i hi => ?_,
      fun l hl => h_step_1237 l (Finset.mem_range.2 hl)⟩, h_step_28935,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (aux_sym_1168.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1)
  have aux_sym_3898 : (⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      aux_decl_53 K dep (aux_decl_713 K dep β i) + K.aux_sym_10236 ≤ aux_decl_53 K dep (aux_decl_713 K dep β (i + 1)) := by
    rw [aux_sym_1168.fld_2521 β i hi1.le, aux_sym_1168.fld_2521 β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ aux_sym_3898 (by linarith)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
