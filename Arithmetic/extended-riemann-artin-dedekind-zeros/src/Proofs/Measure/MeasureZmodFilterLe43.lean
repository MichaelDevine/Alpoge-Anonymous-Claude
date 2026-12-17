module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodPrimeLe58
public import Proofs.Measure.MeasureZmodFilterLe8
public import Proofs.Measure.MeasurableMeasureFilterEq11
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.General.NnrealEqZero3
public import Proofs.Measure.MeasureNnrealFinset6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs5021

theorem aux_le_lem_8046 {T x : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) : 400 ≤ T ^ x := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 hx
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h3] at h2
  linarith

theorem aux_le_lem_6416 {T Θ e b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (h_step_41210 : Θ ^ 6000 ≤ T)
    (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ)) (aux_sym_989 : 0 ≤ b)
    (hb : b ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * T ^ (1 / 1000 : ℝ) + 2) :
    T ^ (-((1 / 3 : ℝ) ^ 5)) * (2 * b + 3) + Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_33229 : ∀ k : ℕ, (T ^ (1 / 6000 : ℝ)) ^ k = T ^ ((k : ℝ) / 6000) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    congr 1
    ring
  set u := T ^ (1 / 6000 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_32386 : Θ ≤ u := by
    have h := Real.rpow_le_rpow (by positivity) h_step_41210 (by norm_num : (0 : ℝ) ≤ 1 / 6000)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((6000 : ℕ) : ℝ) * (1 / 6000) = 1 by norm_num, Real.rpow_one] at h
  have h_step_47965 : 100 ≤ u := le_trans hΘ h_step_32386
  have aux_sym_10106 : T ^ (1 / 1000 : ℝ) = u ^ 6 := by
    rw [h_step_33229]
    norm_num
  have a1 : Θ ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by linarith) h_step_32386 8
  have a2 : Θ * (Θ + 1) ≤ 2 * u ^ 2 := by nlinarith
  have a3 : Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 8 := by
    have := mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ u ^ 6)
    calc Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 2 * u ^ 6 := this
      _ = 2 * u ^ 8 := by ring
  have aux_sym_6438 : (100 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) h_step_47965 8
  have hb' : b ^ 2 ≤ (2 * u ^ 4) ^ 2 := by
    rw [aux_sym_10106] at hb
    nlinarith
  have hb2 : b ≤ 2 * u ^ 4 := (pow_le_pow_iff_left₀ aux_sym_989 (by positivity) (by norm_num)).1 hb'
  have aux_sym_6135 : (100 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) h_step_47965 4
  have h_step_52102 : 2 * b + 3 ≤ u ^ 5 := by
    have : u ^ 5 = u * u ^ 4 := by ring
    rw [this]
    nlinarith
  have h5 : u ^ 5 = T ^ ((5 : ℝ) / 6000) := by
    rw [h_step_33229]
    norm_num
  have aux_sym_6595 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  have aux_sym_8197 : -((1 / 3 : ℝ) ^ 6) = -(1 / 729) := by norm_num
  rw [aux_sym_6595, aux_sym_8197]
  have t1 : T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-(1 / 243) + 5 / 6000 : ℝ) * T ^ ((2 / 729 - 1 / 1200) : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786]
      congr 1
      ring
    have h_step_19554 : 400 ≤ T ^ ((2 / 729 - 1 / 1200) : ℝ) := aux_le_lem_8046 hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 243) + 5 / 6000 : ℝ) := (Real.rpow_pos_of_pos aux_sym_4786 _).le
    calc T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 243) : ℝ) * u ^ 5 :=
          mul_le_mul_of_nonneg_left h_step_52102 (Real.rpow_pos_of_pos aux_sym_4786 _).le
      _ = T ^ (-(1 / 243) + 5 / 6000 : ℝ) := by rw [h5, ← Real.rpow_add aux_sym_4786]
      _ ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
          rw [hsplit, le_div_iff₀ (by norm_num)]
          nlinarith
  have t2 : Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
    have hu2 : u ^ 2 ≤ T := by
      rw [h_step_33229]
      calc T ^ ((2 : ℕ) / 6000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = T := Real.rpow_one T
    have h_step_9279 : e * T ^ 3 ≤ 1 := by
      have h1 : T ^ (-20 : ℝ) ≤ T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      have h2 : T ^ (-3 : ℝ) * T ^ 3 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add aux_sym_4786]
        norm_num
      have h3 : e * T ^ 3 ≤ T ^ (-3 : ℝ) * T ^ 3 :=
        mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      linarith
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-1 : ℝ) * T ^ ((728 / 729) : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786]
      congr 1
      ring
    have h_step_19554 : 400 ≤ T ^ ((728 / 729) : ℝ) := aux_le_lem_8046 hT (by norm_num)
    have hinv : T ^ (-1 : ℝ) * T = 1 := by
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ aux_sym_4786.ne'
    have hm1 : 0 ≤ T ^ (-1 : ℝ) := (Real.rpow_pos_of_pos aux_sym_4786 _).le
    have aux_sym_5336 : Θ * (Θ + 1) * (100 * e * T) ≤ 2 * T * (100 * e * T) :=
      mul_le_mul_of_nonneg_right (a2.trans (by linarith)) (by positivity)
    have aux_sym_5555 : 2 * T * (100 * e * T) * T = 200 * (e * T ^ 3) := by ring
    have aux_sym_3657 : 2 * T * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := by
      have : 2 * T * (100 * e * T) * T ≤ 200 * T ^ (-1 : ℝ) * T := by
        rw [aux_sym_5555, mul_assoc, hinv]
        linarith
      exact le_of_mul_le_mul_right this aux_sym_4786
    calc Θ * (Θ + 1) * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := aux_sym_5336.trans aux_sym_3657
      _ ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
          rw [hsplit]
          have := mul_le_mul_of_nonneg_left h_step_19554 hm1
          linarith
  have hpos : 0 ≤ T ^ (-(1 / 729) : ℝ) := (Real.rpow_pos_of_pos aux_sym_4786 _).le
  calc _ ≤ T ^ (-(1 / 729) : ℝ) / 400 + T ^ (-(1 / 729) : ℝ) / 2 := add_le_add t1 t2
    _ ≤ _ := by linarith

end aux_sym_10207.Filter.AuxNs5021

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem log_nnreal_le_lem_45 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), 𝓔.Nonempty → Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
      |AuxNs207.aux_sym_1607 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302) ^ 2 -
          ∑ α : AuxStruct196 κ m, integralNnrealFinsetDef sc.n (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α)| ≤ aux_sym_7357.aux_decl_302 sc 6 := by
  classical
  obtain ⟨aux_sym_8737, cs, hs⟩ := dist_log_le_lem_49 hH
  obtain ⟨aux_sym_2554, cf, hf⟩ := AuxNs5021.log_nnreal_le_lem_18 hH
  refine ⟨aux_sym_8737 + aux_sym_2554, cs + cf + 6000, ?_⟩
  intro w sc g hE ε Θ r κ m N aux_sym_6804 ϖ i₀ kl aux_sym_2565 hS 𝓔 aux_sym_8036 hinj aux_sym_2776 h_step_29691 h_step_33487 Q h_step_17208 h_step_8187 h_step_21208 J
  have h_step_54115 := hS.mono (C' := aux_sym_8737) (c' := cs) (by omega) (by omega)
  have h_step_24276 := hS.mono (C' := aux_sym_2554) (c' := cf) (by omega) (by omega)
  have h_step_47734 := hE.mono (c' := cs) (by omega)
  have h_step_42583 := hE.mono (c' := cf) (by omega)
  have hQs : ∀ i, aux_sym_2776 * sc.T ^ cs ≤ Q i := fun i => aux_le_lem_4027 sc (Nat.cast_nonneg _) (by omega) (h_step_8187 i)
  have hQf : ∀ i, aux_sym_2776 * sc.T ^ cf ≤ Q i := fun i => aux_le_lem_4027 sc (Nat.cast_nonneg _) (by omega) (h_step_8187 i)
  obtain ⟨e0, he0⟩ := aux_sym_8036
  haveI : Nonempty (aux_sym_8954 𝓔 N) := ⟨(⟨e0, he0⟩, 0)⟩
  obtain ⟨U, hU, -⟩ := aux_lem_9289 (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) (AuxNs325.aux_lem_10750 ())
  set B' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q := fun o => (U o).1 with h_step_32462
  set X : aux_sym_1797 → aux_sym_8954 𝓔 N := fun o => (U o).2 with h_step_45075
  have hBX : AuxNs2909 (aux_sym_352 B' X) := hU
  have hB' : AuxNs2909 B' := (aux_sym_3104.1 hBX).1
  have hX : AuxNs2909 X := (aux_sym_3104.1 hBX).2.1
  have hind : Indep B' X := (aux_sym_3104.1 hBX).2.2
  set y := aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302 with h_step_37532
  set a := y.Y X with h_step_20542
  set f := aux_sym_9505 w.A.toAuxStruct53 B' with h_step_33527
  set aux_sym_8115 : aux_sym_1797 → aux_sym_2880 (κ := κ) Q := fun o => zmodFinsetDef_12 1 (B' o) (X o) with h_step_16787
  set b := (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y aux_sym_8115 with h_step_43033
  have h_step_14260 : AuxNs207.aux_sym_1607 y = aux_sym_2804 a := AuxNs207.aux_eq_lem_14495 y X hX
  have h_step_24503 : AuxNs2909 aux_sym_8115 := AuxNs207.aux_lem_24513 of_finset_lem_362 (aux_sym_352 B' X) hBX
  have h_step_43524 : aux_sym_6129 a f = 0 :=
    aux_sym_7357.AuxNs3855.aux_eq_zero_lem_2159 hind.symm (aux_lem_17726 (y.mean X hX)) (y.fix X hX) (aux_sym_9660 hB'.1)
  have h_step_13266 := hs w sc g h_step_47734 ε Θ r κ m N ϖ i₀ kl aux_sym_2565 h_step_54115 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q hQs h_step_21208 J B' X hBX
  have h_step_19489 := hf w sc g h_step_42583 ε Θ r κ m N ϖ i₀ kl aux_sym_2565 h_step_24276 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q hQf h_step_21208 J B' X hBX
  have hBc := (aux_iff_lem_1763 (E := fun α ω => aux_sym_8115 ω α)).1 h_step_24503
  have h_step_20234 : ∀ α, (J α).Y (fun o => aux_sym_8115 o α) ∈ auxDef_11741 w.A (fun o => aux_sym_8115 o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : aux_sym_2804 b ^ 2 = ∑ α, aux_sym_2804 ((J α).Y fun o => aux_sym_8115 o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7357.aux_sym_7504.finset_sum_eq_lem_75 hBc.2 h_step_20234 h_step_20234
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := hE.aux_sym_4140.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) aux_sym_8951
  have hΘ := hS.aux_sym_1209
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have h_step_24126 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hS.fld_2473 (by linarith) (by positivity) (by linarith)
  have h_step_14050 : 0 ≤ 100 * sc.e * sc.T := mul_nonneg (mul_nonneg (by norm_num) sc.aux_sym_1729.le) aux_sym_4786.le
  set G := ∑ α : AuxStruct196 κ m, integralNnrealFinsetDef sc.n (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) with h_step_21613
  have h_step_55730 : |aux_sym_2804 b ^ 2 - G| ≤ Θ * (Θ + 1) * (100 * sc.e * sc.T) := by
    rw [P, h_step_21613, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => (J α).le_of_nnreal_lem_24 w (hBc.1 α)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right h_step_24126 h_step_14050
  have h_step_4088 : aux_sym_2804 b ≤ Θ ^ 4 := AuxNs3637.le_of_nnreal_lem_16 hE.aux_sym_4140 hS J aux_sym_8115 h_step_24503
  have hf2 : aux_sym_2804 f ^ 2 ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := aux_eq_lem_12804 (W := w.A.toAuxStruct53) hB'.1
    rw [AuxNs2909.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card] at h1
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))] at h1
    rw [h1]
    have ht : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
    calc ∑ α : AuxStruct196 κ m, Real.log (Q α.2) ≤ ∑ _α : AuxStruct196 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => h_step_21208 α.2
      _ = (κ * (m + 1) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right h_step_24126 ht
          have h3 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
          nlinarith
  have h_step_5208 : aux_sym_7357.aux_decl_302 sc 5 ≤ 1 := aux_le_lem_9782 sc 5
  have h_step_44137 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := aux_sym_4207 sc 5
  have hA2 : aux_sym_2804 (a ⊞₂ f) ^ 2 = aux_sym_2804 a ^ 2 + aux_sym_2804 f ^ 2 := by
    rw [aux_eq_lem_15214, h_step_43524]
    ring
  have aux_sym_4104 : aux_sym_2804 (b ⊞₂ f) ^ 2 = aux_sym_2804 b ^ 2 + aux_sym_2804 f ^ 2 + 2 * aux_sym_6129 b f := aux_eq_lem_15214 b f
  have hd : |aux_sym_2804 (a ⊞₂ f) - aux_sym_2804 (b ⊞₂ f)| ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    show |dist (a ⊞₂ f) 0 - dist (b ⊞₂ f) 0| ≤ aux_sym_7357.aux_decl_302 sc 5
    exact (abs_dist_sub_le _ _ 0).trans h_step_13266
  set A := aux_sym_2804 (a ⊞₂ f) with h_step_38807
  set aux_sym_8252 := aux_sym_2804 (b ⊞₂ f) with h_step_51340
  have h_step_37854 : 0 ≤ A := aux_sym_6881 _
  have h_step_16823 : 0 ≤ aux_sym_8252 := aux_sym_6881 _
  have hAB : |A ^ 2 - aux_sym_8252 ^ 2| ≤ aux_sym_7357.aux_decl_302 sc 5 * (2 * aux_sym_8252 + 1) := by
    have h1 : A ^ 2 - aux_sym_8252 ^ 2 = (A - aux_sym_8252) * (A + aux_sym_8252) := by ring
    have h_step_590 : A ≤ aux_sym_8252 + aux_sym_7357.aux_decl_302 sc 5 := by linarith [(abs_le.1 hd).2]
    rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + aux_sym_8252)]
    calc |A - aux_sym_8252| * (A + aux_sym_8252) ≤ aux_sym_7357.aux_decl_302 sc 5 * (A + aux_sym_8252) := mul_le_mul_of_nonneg_right hd (by linarith)
      _ ≤ aux_sym_7357.aux_decl_302 sc 5 * (2 * aux_sym_8252 + 1) := mul_le_mul_of_nonneg_left (by linarith) h_step_44137
  have h_step_30967 : aux_sym_8252 ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) + 2 := by
    rw [aux_sym_4104]
    have h1 : aux_sym_2804 b ^ 2 ≤ Θ ^ 8 :=
      calc aux_sym_2804 b ^ 2 ≤ (Θ ^ 4) ^ 2 := pow_le_pow_left₀ (aux_sym_6881 b) h_step_4088 2
        _ = Θ ^ 8 := by ring
    have h2 : aux_sym_6129 b f ≤ 1 := le_trans (le_abs_self _) (h_step_19489.trans h_step_5208)
    linarith
  have h_step_41210 : Θ ^ 6000 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 6000 ≤ cs + cf + 6000)) hS.fld_748
  have h_step_27145 := AuxNs5021.aux_le_lem_6416 aux_sym_8951 hΘ h_step_41210 sc.aux_sym_1729.le hE.aux_sym_4140.2.2 h_step_16823 h_step_30967
  have key : aux_sym_2804 a ^ 2 - G = (A ^ 2 - aux_sym_8252 ^ 2) + 2 * aux_sym_6129 b f + (aux_sym_2804 b ^ 2 - G) := by
    rw [hA2, aux_sym_4104]
    ring
  rw [h_step_14260, key]
  have h3 := abs_add_three (A ^ 2 - aux_sym_8252 ^ 2) (2 * aux_sym_6129 b f) (aux_sym_2804 b ^ 2 - G)
  rw [abs_mul, abs_two] at h3
  have h4 : aux_sym_7357.aux_decl_302 sc 6 = sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := rfl
  have h5 : aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [h4]
  rw [h5] at hAB h_step_19489
  nlinarith

end aux_sym_10207.Filter
