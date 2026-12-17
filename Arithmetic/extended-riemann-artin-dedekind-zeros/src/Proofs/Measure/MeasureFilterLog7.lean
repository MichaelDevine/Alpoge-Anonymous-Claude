module

public import Proofs.Measure.MeasureExpLogLe7
public import Proofs.General.AuxLemmas1411
public import Proofs.Topology.TendstoEventuallyFilter4
public import Proofs.Topology.FilterLogSqrtEqZero
public import Proofs.Measure.MeasureLogSqrt22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxStruct21

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

theorem of_filter_lem_3 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) (hF : aux_sym_10207.Filter.expLogNnrealDef_2) :
    AuxNs4777.logFinsetCardDef_8 := by
  obtain ⟨h_step_6882, C₁, hA⟩ := log_sqrt_eq_zero_of_filter_lem hH hT hF
  obtain ⟨h_step_40905, C₃', h_step_30485, hB⟩ := log_sqrt_le_lem_13 hH
  refine ⟨max h_step_6882 h_step_40905, max C₁ (C₃' + 1), ?_⟩
  intro ce hce β₀ cp hβ₀ h_step_10314 hcp
  obtain ⟨h_step_9002, h_step_43565, h_step_54044⟩ := aux_le_lem_9756 hβ₀ h_step_10314
  have h_step_49034 : 0 < auxDef_8163 β₀ := by linarith
  obtain ⟨C, aux_sym_9197, hA1⟩ := hA ce (le_of_max_le_left hce) (auxDef_8163 β₀) cp h_step_49034 h_step_54044 hcp
  have h_step_36781 : 0 < cp ^ 2 / 4 := by positivity
  obtain ⟨aux_sym_10572, aux_sym_8794, hB1⟩ := hB ce (le_of_max_le_right hce) β₀ (cp ^ 2 / 4) C hβ₀ h_step_10314 h_step_36781 (by linarith)
  obtain ⟨cm, aux_sym_7610, h_step_42243⟩ := finset_sum_le_lem_55
  refine ⟨cm * β₀ ^ 4 * (cp ^ 2 / 4), cp ^ 2 / 4, aux_sym_10572, by positivity, h_step_36781, ?_⟩
  intro ϑ C' A'' cg aux_sym_4395
  obtain ⟨A₁, h₁, hA₁, hh₁, aux_sym_4104⟩ := hB1 ϑ C' A'' cg aux_sym_4395
  obtain ⟨A', h₀', h_step_32582, hA2⟩ := hA1 ϑ A₁ aux_sym_4395 hA₁
  refine ⟨max A' A₁, max h₀' h₁, lt_max_of_lt_left h_step_32582, ?_⟩
  intro a
  obtain ⟨aux_sym_5130, aux_sym_10311, aux_sym_5044⟩ := hA2 a
  obtain ⟨aux_sym_2081, aux_sym_519, aux_sym_8842⟩ := aux_sym_4104 (a + 2 + |aux_sym_5130|)
  refine ⟨aux_sym_2081, max aux_sym_10311 aux_sym_519, ?_⟩
  intro B
  obtain ⟨xA, aux_sym_9466⟩ := aux_sym_5044 B
  obtain ⟨h_step_35227, -, aux_sym_5852⟩ := aux_sym_8842 B
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (AuxNs5961.eventually_filter_le_lem_41 (xA := xA) (h_step_35227 := h_step_35227) (C := C)
    (cp := cp) (cr := cp ^ 2 / 4) aux_sym_4395 (lt_max_of_lt_left h_step_32582 : 0 < max h₀' h₁) (by linarith : (0 : ℝ) < A₁)
    (by linarith : (0 : ℝ) ≤ C) hβ₀)
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m Λ _ _ _ f e₀ G G' h_step_8928 hmn hcard h_step_3053 h_step_48760 hfm he₀ hG'
  obtain ⟨hxA, hxB, hx2, aux_sym_5417, h_step_4721, h_step_40262, h_step_9951, h_step_50033, hsum⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_step_25833 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have h_step_19991 : η ≤ x ^ (-h₀') := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_step_46245 : η ≤ x ^ (-h₁) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have h_step_20214 : x ^ (-(a + 2 + |aux_sym_5130|)) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aux_sym_5130])).trans hη₁
  have h_step_18742 : η ≤ β₀ ^ 2 / 10 ^ 6 := hη₂.trans h_step_50033
  have hb2 : β₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hβ₀.le h_step_10314 2
  have h_step_27694 : η ≤ 1 / 100 := by norm_num at hb2; linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) (h_step_4721.trans hn₁)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnpos
    · exact h
  have h_step_14462 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_step_13661 : C ≤ n := h_step_9951.trans hn₁
  obtain ⟨hs1, aux_sym_4074, h_step_49251, h_step_6837⟩ := AuxNs5961.log_le_lem_217 (n := (n : ℝ)) (l := Real.log x) h_step_14462 (by linarith)
  refine ⟨⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊, hs1, aux_sym_4074, ?_⟩
  obtain ⟨hr1, h_step_54563⟩ := AuxNs5961.aux_le_lem_3315 hcp hn1 h_step_8928 hmn (h_step_4721.trans hn₁)
  have aux_sym_4352 : ⌊cp * m / 2⌋₊ ≤ n := by exact_mod_cast h_step_54563
  have h_step_13788 : 1 ≤ Real.log x := by linarith
  have h_step_16568 : e₀ ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
    have h1 : (e₀ : ℝ) ≤ n * Real.log x ^ 2 :=
      le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) he₀
    have h2 : Real.log x ^ 2 ≤ Real.log x ^ 3 := pow_le_pow_right₀ h_step_13788 (by norm_num)
    have h3 : (e₀ : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
      linarith [mul_le_mul_of_nonneg_left h2 hnpos.le, h_step_49251]
    exact_mod_cast h3
  obtain ⟨N₁, eq, eq₁, hN₁, h_step_9621, h_step_12373, heqs, hseq, h_step_17545, h_step_25723⟩ :=
    aux_sym_9466 x hxA η hη₁ h_step_19991 n hn₁ hn₂ m h_step_8928 hmn Λ f e₀ _ hcard h_step_3053 h_step_48760 hfm h_step_49251 h_step_6837 h_step_16568
  haveI : Nonempty (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₁) := by
    obtain ⟨ℓ⟩ := (inferInstance : Nonempty Λ)
    exact ⟨(⟨(ℓ, Fin.last m), by simp⟩, ⟨0, hN₁⟩)⟩
  have hΦ := AuxNs5961.card_le_lem_77 (r := ⌊cp * m / 2⌋₊) hx2 hcard h_step_9621 hmn hn1 hn₂
  have h_step_27671 : Real.log x ≤ Real.log x ^ 3 := by
    simpa using pow_le_pow_right₀ h_step_13788 (show 1 ≤ 3 by norm_num)
  have h_step_44958 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq := by
    linarith [mul_le_mul_of_nonneg_left h_step_27671 hnpos.le, mul_le_mul_of_nonneg_right aux_sym_5417 hnpos.le, hseq, h_step_49251]
  have h_step_53587 : (eq : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by exact_mod_cast heqs
  have h_step_964 : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 := h_step_53587.trans h_step_6837
  obtain ⟨h_step_39282, M', h_step_2939, hM', hNM, h2h, h_step_48278, hW⟩ :=
    aux_sym_5852 x hxB η h_step_20214 h_step_46245 n hn₁ hn₂ ⌊cp * m / 2⌋₊ (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₁)
      (auxDef_1510 (m := m) (r := ⌊cp * m / 2⌋₊) (N₁ := N₁) f) eq eq₁ G' hr1 aux_sym_4352 hΦ hG' h_step_44958 h_step_964 h_step_12373 h_step_17545
  have h_step_37376 : 10 ^ 6 / β₀ ≤ (⌊cp * m / 2⌋₊ : ℝ) := by
    have := (div_le_iff₀ h_step_36781).1 (h_step_40262.trans hn₁)
    linarith
  refine ⟨⌊cp * m / 2⌋₊, aux_decl_913 (auxDef_8163 β₀) ⌊cp * m / 2⌋₊ h_step_39282, M', auxDef_2240 η (auxDef_8163 β₀) ⌊cp * m / 2⌋₊ h_step_39282,
    logDef_76 η (auxDef_8163 β₀), h_step_2939, hr1, aux_sym_4352, ?_, hM', hNM, fun t k => aux_le_lem_3826 _ _ _ _ t k,
    aux_lem_16618 h_step_25833 h_step_49034.le h_step_54044, aux_le_lem_7519 h_step_25833 h_step_54044, aux_le_lem_848 h_step_25833 h_step_27694 h_step_49034.le h_step_54044,
    fun t k hk => aux_le_lem_7211 h_step_25833 h_step_49034.le h_step_43565 h_step_54044 t k hk, ?_, h_step_48278, ?_⟩
  · unfold aux_decl_913
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  · calc cm * β₀ ^ 4 * (cp ^ 2 / 4) * n = cm * β₀ ^ 4 * (cp ^ 2 / 4 * n) := by ring
      _ ≤ cm * β₀ ^ 4 * ⌊cp * m / 2⌋₊ := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ _ := h_step_42243 hβ₀ h_step_10314 h_step_25833 h_step_18742 h_step_37376 h2h
  intro w sc h E ρ o ε lo U δ hS h_step_35295
  have hSA : AuxNs4777.LogStruct9 ce aux_sym_10311 B x sc h := aux_lem_30996 hx1 (le_max_left _ _) hS
  have hSB : AuxNs4777.LogStruct9 ce aux_sym_519 B x sc h := aux_lem_30996 hx1 (le_max_right _ _) hS
  obtain ⟨h_step_37051, aux_sym_4620⟩ := hW w sc h hSB h_step_35295
  refine ⟨h_step_37051, ?_⟩
  intro h_step_4308 h_step_2949 hρ hlo hU hε ho hδ hL
  subst hlo
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_18917 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786 _
  have hL' := AuxNs5961.aux_lem_3972 (o' := sc.T ^ (-(7 / 10 : ℝ))) (ε' := (n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (U' := sc.T ^ (1 / 1000 : ℝ) / 4) (δ' := x ^ (-max A' A₁)) ho hε hU hδ hL
  have h_step_52735 : (n : ℝ) ^ (-max C₁ (C₃' + 1)) ≤ (n : ℝ) ^ (-C₁) :=
    Real.rpow_le_rpow_of_exponent_le h_step_14462 (neg_le_neg (le_max_left _ _))
  have h_step_39441 : x ^ (-max A' A₁) ≤ x ^ (-A') :=
    Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _))
  obtain ⟨S, ζ, hζ, h_step_42453⟩ := h_step_25723 w sc h E ρ (sc.T ^ (-(7 / 10 : ℝ))) ((n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (sc.T ^ (1 / 1000 : ℝ) / 4) (x ^ (-max A' A₁)) hSA h_step_35295 h_step_4308 h_step_2949 hρ le_rfl (by linarith)
    (Real.rpow_nonneg aux_sym_4786 _) le_rfl (Real.rpow_nonneg hnpos.le _) h_step_52735 (Real.rpow_nonneg hx0.le _) h_step_39441 hL'
  have h_step_45324 : C * x ^ (-max A' A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
    have h1 : x ^ (-max A' A₁) ≤ x ^ (-A₁) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C), hsum]
  have h_step_15596 : x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_5541 : C * (n : ℝ) ^ (-max C₁ (C₃' + 1)) + x ^ (-(A₁ / 3)) ≤ (n : ℝ) ^ (-C₃') + x ^ (-(A₁ / 3)) := by
    have := AuxNs5961.aux_le_lem_1332 h_step_14462 h_step_13661 (le_max_right C₁ (C₃' + 1)) (by linarith)
    linarith
  revert S
  rw [show (3 * (sc.n : ℝ) * Real.log sc.Y) = 3 * (n : ℝ) * Real.log sc.Y by rw [h_step_35295]]
  intro S h_step_42453
  exact aux_sym_4620 E _ _ _ _ (sc.T ^ (1 / 1000 : ℝ) / 4 / 2) _ _ _ S ζ h_step_4308 h_step_2949 le_rfl le_rfl le_rfl le_rfl
    (by linarith) (by linarith) h_step_45324 h_step_15596 hζ h_step_5541 h_step_42453

end aux_sym_10207.AuxNs200.AuxStruct21
