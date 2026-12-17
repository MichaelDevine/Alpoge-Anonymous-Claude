module

public import Proofs.General.ExpNnrealLe2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.Measure.MeasureGaloisNumberField77

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs3179

open aux_sym_9833

theorem exp_le_lem_23 : ∃ aux_sym_2291 : ℕ, ∀ aux_sym_5078 c : ℕ, (aux_sym_5078 + 1) * aux_sym_2291 ≤ c → 20 * (aux_sym_5078 + 2) ≤ c →
    ∀ (w : aux_sym_9833.AuxNs1686) {B x : ℝ} {sc sc' : AuxStruct286} {h : ℝ}, AuxStruct10 c B x sc h →
    sc'.ω = sc.ω → sc'.n = sc.n → sc'.T = sc.T → sc'.e = (sc.T ^ (aux_sym_5078 + 1))⁻¹ → sc'.τ = sc.τ →
    sc'.G = sc.G → sc'.lo = sc.lo → sc'.Y = sc.Y →
    ∀ {β₀ η : ℝ} {n N M : ℕ} (f : Fin N → ℤ → ℕ), 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η → η ≤ 1 / 50 →
    ((auxDef_7627 β₀ η : ℤ) : ℝ) ≤ sc.T → (∀ t, auxDef_10122 β₀ η n (f t)) → n ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (h * sc.T ^ (aux_sym_5078 + 1)) ^ aux_sym_2291 ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α : Fin N × Fin n × Fin M,
      w.AuxNs3805 sc' q (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) h η)) := by
  obtain ⟨aux_sym_2291, aux_sym_5952⟩ := aux_sym_10207.exp_le_lem_153
  refine ⟨aux_sym_2291, ?_⟩
  intro aux_sym_5078 c hc1 _ w B x sc sc' h hs hω hn hT he hτ hG hlo hY β₀ η n N M f h_step_45916 _ h_step_25833 h_step_21851 hK hW hnn
    q _ aux_sym_1386 aux_sym_5010
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_13241 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_23650 : (1 : ℝ) ≤ h := h_step_13241.trans hs.fld_2143
  have h_step_15598 : aux_sym_2291 ≤ c := le_trans (Nat.le_mul_of_pos_left aux_sym_2291 (Nat.succ_pos aux_sym_5078)) hc1
  have hTT' : sc.T ≤ sc.T ^ (aux_sym_5078 + 1) := le_self_pow₀ aux_sym_9572 (Nat.succ_ne_zero aux_sym_5078)
  have h_step_55308 : (sc.T ^ (aux_sym_5078 + 1)) ^ aux_sym_2291 ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ aux_sym_9572 hc1
  have h_step_3697 : 0 < (sc.T ^ (aux_sym_5078 + 1)) ^ aux_sym_2291 := pow_pos (pow_pos aux_sym_4786 _) _
  have h_step_45884 : (h * sc.T ^ (aux_sym_5078 + 1)) ^ aux_sym_2291 ≤ (h * sc.T) ^ c := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ h_step_23650 h_step_15598) h_step_55308 h_step_3697.le (pow_nonneg (by linarith) _)
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (aux_sym_5078 + 1)) ^ aux_sym_2291)⁻¹ := inv_anti₀ h_step_3697 h_step_55308
  have h_step_54094 : 0 ≤ auxDef_7627 β₀ η := by
    unfold auxDef_7627
    exact Int.ceil_nonneg (div_pos h_step_45916 h_step_25833).le
  have h_step_26 : (((auxDef_7627 β₀ η).toNat : ℕ) : ℝ) = ((auxDef_7627 β₀ η : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h_step_54094]
  have h_step_27655 : (((auxDef_7627 β₀ η).toNat : ℕ) : ℝ) * η ≤ 1 := by
    rw [h_step_26]
    have h1 : ((auxDef_7627 β₀ η : ℤ) : ℝ) < β₀ / η + 1 := by
      unfold auxDef_7627
      exact Int.ceil_lt_add_one _
    have h2 : (β₀ / η + 1) * η = β₀ + η := by
      rw [add_mul, div_mul_cancel₀ _ h_step_25833.ne', one_mul]
    have h3 := mul_lt_mul_of_pos_right h1 h_step_25833
    linarith
  let g : aux_sym_6503 := ⟨h, η, (auxDef_7627 β₀ η).toNat, by linarith, h_step_25833, h_step_21851⟩
  have h_step_36235 : aux_sym_4585 aux_sym_2291 sc' g (sc.T ^ (aux_sym_5078 + 1)) := by
    unfold aux_sym_4585
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (((auxDef_7627 β₀ η).toNat : ℕ) : ℝ) ≤ _
      rw [h_step_26]
      exact hK.trans hTT'
    · show Real.exp ((((auxDef_7627 β₀ η).toNat : ℕ) : ℝ) * η) ≤ _
      calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.2 h_step_27655
        _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ ≤ sc.T := by linarith [sc.aux_sym_5686]
        _ ≤ _ := hTT'
    · exact h_step_55308.trans hs.fld_2143
    · rw [hlo]
      exact h_step_45884.trans hs.aux_sym_4805
    · rw [hω]
      exact h_step_45884.trans hs.fld_1990
    · rw [hlo]
      exact hs.fld_1650
    · rw [hω, hlo]
      intro P hP
      obtain ⟨h1, h2⟩ := hs.thin P hP
      refine ⟨h1, h2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · rw [hY, hlo]
      exact hs.aux_sym_3345
  have hτ' : sc'.τ ≤ ((sc.T ^ (aux_sym_5078 + 1)) ^ aux_sym_2291)⁻¹ := by
    rw [hτ]
    have he0 := sc.aux_sym_1729
    have aux_sym_6653 : 0 ≤ sc.e / sc.T := div_nonneg he0.le aux_sym_4786.le
    have aux_sym_1538 : sc.e / sc.T ≤ sc.e := div_le_self he0.le aux_sym_9572
    have hi1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_step_13241
    have he1 := hs.aux_sym_2272
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ sc.e / sc.T := pow_le_of_le_one aux_sym_6653 (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  have h_step_1921 : ∀ α : Fin N × Fin n × Fin M,
      (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1).AuxNs149 sc'.n 0 (auxDef_7627 β₀ η) := by
    intro α
    obtain ⟨hle, hsupp⟩ := hW α.1
    refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
    · simp only [aux_sym_2427.aux_decl_583]
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · simp only [aux_sym_2427.aux_decl_583]
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    · simp only [aux_sym_2427.aux_decl_583]
      have := hle k
      rw [hn] at hj
      exact if_neg (by omega)
    · have hj : j < f α.1 k - α.2.1 := by
        by_contra hc
        exact aux_sym_8036 (by simp only [aux_sym_2427.aux_decl_583]; exact if_neg hc)
      have hf : f α.1 k ≠ 0 := by omega
      obtain ⟨h0, h1⟩ := hsupp k hf
      refine ⟨h0, ?_⟩
      have h2 : ((k : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ h_step_25833).2 h1
      have h3 : (((k + 1 : ℤ)) : ℝ) ≤ ((auxDef_7627 β₀ η : ℤ) : ℝ) := by
        push_cast
        unfold auxDef_7627
        exact h2.trans (Int.le_ceil _)
      have h4 : k + 1 ≤ auxDef_7627 β₀ η := by exact_mod_cast h3
      omega
  have hk : auxDef_7627 β₀ η ≤ (g.K : ℤ) := Int.self_le_toNat _
  have h_step_36723 : sc'.Y ^ sc'.n * (g.β * sc.T ^ (aux_sym_5078 + 1)) ^ aux_sym_2291 ≤ q := by
    rw [hY, hn]
    exact aux_sym_1386
  have h_step_45152 : (q : ℝ) ≤ Real.exp sc'.T := by
    rw [hT]
    exact aux_sym_5010
  exact aux_sym_5952 w sc' g (sc.T ^ (aux_sym_5078 + 1)) (by rw [hT]; exact hTT') (by rw [he]) h_step_36235
    (by rw [hG]; exact h_step_45884.trans hs.fld_2759) hτ' (by rw [hτ]; exact hs.fld_2017)
    (fun α : Fin N × Fin n × Fin M => aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) (auxDef_7627 β₀ η) h_step_1921 hk
    q h_step_36723 h_step_45152

end aux_sym_10207.AuxNs214.AuxNs3179
