module
public import Proofs.Measure.MeasureLogSqrtDefs2
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455.AuxNs2853
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs4777 aux_sym_10207.AuxNs5455

def aux_decl_994 (aux_sym_9065 aux_sym_2847 cS : ℕ) (c₁ : ℝ) : ℕ := 10 ^ 6 * (aux_sym_9065 + aux_sym_2847 + cS + ⌈c₁⌉₊ + 1)

structure LogStruct4 (aux_sym_9065 c : ℕ) (Θ : ℝ) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) (M : ℝ) (e e' : ℕ → ℕ) (G : ℕ)
    (N len : ℝ) : Prop where
  aux_sym_1209 : 10 ^ 9 ≤ Θ
  aux_sym_5686 : 10 ^ 5000 ≤ sc.T
  fld_748 : ∀ n ≤ c, Θ ^ n ≤ sc.T
  log_fld_2 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ
  T_pow : ∀ n ≤ c, sc.T ^ n ≤ h
  fld_2681 : 0 < η
  fld_1681 : η ≤ Θ ^ (-(c : ℝ))
  fld_2744 : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243))
  fld_987 : 2 ≤ M
  aux_sym_2731 : M * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)
  aux_sym_4482 : (m : ℝ) ^ 2 ≤ Θ
  aux_sym_9794 : N ≤ 2 * Θ
  aux_sym_596 : 0 ≤ len
  aux_sym_4947 : len ≤ N
  fld_2464 : 1 ≤ e 0
  aux_sym_3812 : ∀ s ≤ m, e 0 ≤ e s ∧ e s ≤ e' s
  fld_2820 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ
  aux_sym_4204 : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20 ≤ (aux_sym_3824 aux_sym_9065 Θ : ℝ)
  aux_sym_5500 : (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20)
  aux_sym_1946 : Θ ^ ((c : ℝ) / 2) ≤ aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ)
  aux_sym_5265 : aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ) ≤ sc.T
  fld_717 : 0 ≤ logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))
  fld_902 : logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ)) ≤ Θ ^ (-((c : ℝ) / 10))
  t_eq : (aux_decl_425 aux_sym_9065 h Θ : ℝ) = auxDef_2730 h Θ / aux_sym_3824 aux_sym_9065 Θ
  fld_360 : h / Θ ^ (4 * aux_sym_9065 + 10) ≤ (aux_decl_425 aux_sym_9065 h Θ : ℝ)
  aux_sym_3801 : (aux_decl_425 aux_sym_9065 h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * aux_sym_9065 + 10)

theorem card_sum_of_finset_lem (aux_sym_9065 c : ℕ) (hc : 10 ^ 6 * (aux_sym_9065 + 1) ≤ c) {Θ : ℝ} {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : LogCardStruct3 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s)) :
    LogStruct4 aux_sym_9065 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length := by
  classical
  have env := H.env
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := H.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (one_le_pow₀ (by norm_num)) hΘ
  have h_step_23845 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos h_step_36657
  have h_step_42797 : (20 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := env.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_8951
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_41210 : Θ ^ c ≤ sc.T := env.fld_1300
  have h_step_13241 : sc.T ^ c ≤ h := env.aux_sym_10381
  have aux_sym_8602 : 0 ≤ h := le_trans (pow_nonneg aux_sym_4786.le _) h_step_13241
  have hPc : Θ ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact h_step_41210
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have aux_sym_10160 : ((4 * aux_sym_9065 + 21 : ℕ) : ℝ) ≤ (c : ℝ) / 2 := by
    have h1 : ((10 ^ 6 * (aux_sym_9065 + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    have h2 : (0 : ℝ) ≤ aux_sym_9065 := Nat.cast_nonneg aux_sym_9065
    push_cast at h1 ⊢
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he0 : 1 ≤ e 0 := by
    have hf := H.floor
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_step_21979 : 0 < ((m : ℝ) + 1) * Real.log 5 := mul_pos (by positivity) h5
    have h_step_14040 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg hc0 h_step_8625
    rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
    · rw [h0] at hf
      push_cast at hf
      linarith
    · exact h0
  have he'0 : (1 : ℝ) ≤ e' 0 := by rw [H.aux_sym_3256]; exact_mod_cast he0
  have aux_sym_3668 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_step_54542 : (m : ℝ) ^ 2 ≤ Θ :=
    le_trans (le_mul_of_one_le_right (by positivity) he'0) (H.fld_2820 0 (Nat.zero_le _))
  have h_step_32013 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ := fun s hs =>
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) aux_sym_3668) (H.fld_2820 s hs)
  have hmono : ∀ s ≤ m, e 0 ≤ e s := by
    intro s hs
    induction s with
    | zero => exact le_rfl
    | succ k ih =>
      have hg := H.aux_sym_10411 k (by omega)
      exact le_trans (ih (by omega)) (by omega)
  have hS : (L.sum : ℝ) ≤ (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) := by
    have h1 : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), e' s :=
      hN.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => Nat.sub_le _ _))
    exact_mod_cast h1
  have hsum : (m : ℝ) * ((m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ)) ≤ ((m : ℝ) + 1) * Θ := by
    rw [← mul_assoc, Finset.mul_sum]
    calc ∑ s ∈ Finset.range (m + 1), (m : ℝ) * m * e' s
        ≤ ∑ _s ∈ Finset.range (m + 1), Θ := Finset.sum_le_sum fun s hs => by
          have h1 := H.fld_2820 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          nlinarith
      _ = ((m : ℝ) + 1) * Θ := by simp
  have hX : (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) ≤ 2 * Θ := by
    refine le_of_mul_le_mul_left (hsum.trans ?_) (by linarith : (0 : ℝ) < m)
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) h_step_23845.le]
  have h_step_25591 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * ((m : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_47157 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ := by
    have h1 := H.aux_sym_4805
    have h2 := H.lo_le
    have h3 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one sc.log_le_lem_561)
    linarith
  have ho₁ : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243)) := by
    have e1 : o₁ sc = sc.T ^ (-(1 / 243 : ℝ)) := by
      unfold o₁ aux_sym_7357.aux_decl_302; norm_num
    have e2 : Θ ^ (-((c : ℝ) / 243)) = (Θ ^ (c : ℝ)) ^ (-(1 / 243 : ℝ)) := by
      rw [← Real.rpow_mul h_step_23845.le]; congr 1; ring
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hPc (by norm_num)
  have hxe : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20 = Θ ^ (4 * aux_sym_9065 + 20) := by rw [← pow_mul, ← pow_add]
  have hx1 : (1 : ℝ) ≤ (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20 := by rw [hxe]; exact one_le_pow₀ h_step_36657
  have h_step_49722 : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20 ≤ (aux_sym_3824 aux_sym_9065 Θ : ℝ) := by unfold aux_sym_3824; exact Nat.le_ceil _
  have hkle : (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20) := by
    unfold aux_sym_3824; exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have aux_sym_6142 : (0 : ℝ) < aux_sym_3824 aux_sym_9065 Θ := lt_of_lt_of_le one_pos (hx1.trans h_step_49722)
  have hA2 : Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) = Θ ^ (c : ℝ) := by
    rw [← Real.rpow_add h_step_23845]; congr 1; ring
  have h_step_5159 : 2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ Θ ^ ((c : ℝ) / 2) := by
    calc 2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ 4 * Θ ^ (4 * aux_sym_9065 + 20) := by rw [← hxe]; linarith
      _ ≤ Θ * Θ ^ (4 * aux_sym_9065 + 20) := by gcongr; linarith
      _ = Θ ^ ((4 * aux_sym_9065 + 21 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, show 4 * aux_sym_9065 + 21 = (4 * aux_sym_9065      + 20) + 1 by ring, pow_succ]; ring
      _ ≤ Θ ^ ((c : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le          h_step_36657 aux_sym_10160
  have aux_sym_5952 : Θ ^ ((c : ℝ) / 2) ≤ aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ) := by
    unfold aux_sym_5761
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by linarith)]
      calc Θ ^ ((c : ℝ) / 2) * (2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ)) ≤ Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h_step_5159 (by positivity)
        _ = Θ ^ (c : ℝ) := hA2
        _ ≤ 2 ^ G := H.fld_2759
    · exact (Real.rpow_le_rpow_of_exponent_le h_step_36657 (by linarith)).trans hPc
  have h_step_35628 : 0 < aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ) := lt_of_lt_of_le (by positivity) aux_sym_5952
  have hϖ : logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ)) ≤ Θ ^ (-((c : ℝ) / 10)) := by
    generalize aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ) = J at aux_sym_5952 h_step_35628 ⊢
    unfold logSqrtDef_4
    have hs : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt h_step_35628.le
    have hs0 : 0 ≤ Real.sqrt J := Real.sqrt_nonneg J
    have aux_sym_5417 : Real.log J ≤ 2 * Real.sqrt J := by
      have h1 := Real.log_le_rpow_div h_step_35628.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h1
      linarith [show Real.sqrt J / (1 / 2) = 2 * Real.sqrt J by ring]
    have hsA : Θ ^ ((c : ℝ) / 4) ≤ Real.sqrt J := by
      have h1 := Real.sqrt_le_sqrt aux_sym_5952
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_step_23845.le] at h1
      have aux_sym_755 : (c : ℝ) / 4 = (c : ℝ) / 2 * (1 / 2) := by ring
      rw [aux_sym_755]; exact h1
    have hu0 : 0 ≤ Θ ^ (-((c : ℝ) / 10)) := by positivity
    have hu : (Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4) = Θ ^ ((c : ℝ) / 20) := by
      rw [sq, ← Real.rpow_add h_step_23845, ← Real.rpow_add h_step_23845]; congr 1; ring
    have h_step_41701 : (20 : ℝ) ≤ Θ ^ ((c : ℝ) / 20) := by
      have h1 : (1 : ℝ) ≤ (c : ℝ) / 20 := by
        have := aux_sym_10160; push_cast at this; linarith
      calc (20 : ℝ) ≤ Θ := h_step_42797
        _ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
        _ ≤ Θ ^ ((c : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le h_step_36657 h1
    have h_step_7688 : 10 * Real.log J ≤ (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by
      calc 10 * Real.log J ≤ 20 * Real.sqrt J := by linarith
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4)) * Real.sqrt J := by
          rw [hu]; exact mul_le_mul_of_nonneg_right h_step_41701 hs0
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Real.sqrt J) * Real.sqrt J := by gcongr
        _ = (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by rw [mul_assoc, hs]
    rw [Real.sqrt_le_left hu0, div_le_iff₀ h_step_35628]
    exact h_step_7688
  have h_step_41741 : 0 ≤ auxDef_2730 h Θ := by unfold auxDef_2730; positivity
  have ht : (aux_decl_425 aux_sym_9065 h Θ : ℝ) = auxDef_2730 h Θ / aux_sym_3824 aux_sym_9065 Θ := by
    show (((auxDef_2730 h Θ / aux_sym_3824 aux_sym_9065 Θ).toNNReal : ℝ≥0) : ℝ) = _
    exact Real.coe_toNNReal _ (div_nonneg h_step_41741 (Nat.cast_nonneg _))
  have hP : (0 : ℝ) < Θ ^ (4 * aux_sym_9065 + 10) := by positivity
  have hsplit : Θ ^ (4 * aux_sym_9065 + 20) = Θ ^ (4 * aux_sym_9065 + 10) * Θ ^ 10 := by ring
  have h_step_14367 : h / Θ ^ (4 * aux_sym_9065 + 10) ≤ (aux_decl_425 aux_sym_9065 h Θ : ℝ) := by
    rw [ht, div_le_div_iff₀ hP aux_sym_6142]
    unfold auxDef_2730
    calc h * (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ h * (2 * Θ ^ (4 * aux_sym_9065 + 20)) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left hkle aux_sym_8602
      _ = 2 * h * Θ ^ 10 * Θ ^ (4 * aux_sym_9065 + 10) := by rw [hsplit]; ring
  have h_step_37723 : (aux_decl_425 aux_sym_9065 h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * aux_sym_9065 + 10) := by
    rw [ht, div_le_div_iff₀ aux_sym_6142 hP]
    unfold auxDef_2730
    calc 2 * h * Θ ^ 10 * Θ ^ (4 * aux_sym_9065 + 10) = 2 * h * Θ ^ (4 * aux_sym_9065 + 20) := by rw [hsplit]; ring
      _ ≤ 2 * h * (aux_sym_3824 aux_sym_9065 Θ : ℝ) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left h_step_49722 (by positivity)
  exact
    { aux_sym_1209 := hΘ
      aux_sym_5686 := aux_sym_8951
      fld_748 := fun n hn => (pow_le_pow_right₀ h_step_36657 hn).trans h_step_41210
      log_fld_2 := h_step_47157
      T_pow := fun n hn => (pow_le_pow_right₀ aux_sym_9572 hn).trans h_step_13241
      fld_2681 := env.fld_2681
      fld_1681 := env.fld_1681
      fld_2744 := ho₁
      fld_987 := by
        rw [hcard]
        nlinarith [mul_nonneg (sub_nonneg.2 h_step_25591) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      aux_sym_2731 := by
        rw [hcard]
        have h1 := H.aux_sym_2731
        push_cast at h1
        linarith
      aux_sym_4482 := h_step_54542
      aux_sym_9794 := hS.trans hX
      aux_sym_596 := Nat.cast_nonneg _
      aux_sym_4947 := by exact_mod_cast List.length_le_sum_of_one_le L fun i hi => (hL i hi).1
      fld_2464 := he0
      aux_sym_3812 := fun s hs => ⟨hmono s hs, H.aux_sym_2272 s hs⟩
      fld_2820 := h_step_32013
      aux_sym_4204 := h_step_49722
      aux_sym_5500 := hkle
      aux_sym_1946 := aux_sym_5952
      aux_sym_5265 := by unfold aux_sym_5761; exact min_le_right _ _
      fld_717 := by unfold logSqrtDef_4; exact Real.sqrt_nonneg _
      fld_902 := hϖ
      t_eq := ht
      fld_360 := h_step_14367
      aux_sym_3801 := h_step_37723 }

end aux_sym_10207.AuxNs5455.AuxNs2853
