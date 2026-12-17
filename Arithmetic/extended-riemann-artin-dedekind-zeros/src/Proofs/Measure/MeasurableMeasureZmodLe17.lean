module

public import Proofs.Measure.MeasureFilterExp5
public import Proofs.Measure.MeasurableMeasureIntegral92
public import Proofs.Measure.MeasureZmodFilter43
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Measure.MeasureZmodFilterLe45
public import Proofs.Measure.MeasurableMeasureZmodLe3
public import Proofs.Measure.MeasurableMeasureMatrix4
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureZmodPrimeNonempty5
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4717

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.Filter.AuxNs1257

theorem aux_le_lem_6736 {sc : AuxStruct286} (hT : (100 : ℝ) ^ 100 ≤ sc.T) : 8 * aux_sym_7357.aux_decl_302 sc 3 ≤ aux_sym_7357.aux_decl_302 sc 4 := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h3 : aux_sym_7357.aux_decl_302 sc 3 = aux_sym_7357.aux_decl_302 sc 4 ^ 3 := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_mul_natCast aux_sym_4786.le]
    norm_num
  have h4 : aux_sym_7357.aux_decl_302 sc 4 ≤ 1 / 3 := by
    have h1 : ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) ≤ sc.T ^ ((1 : ℝ) / 81) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (3 : ℝ) ≤ ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (3 : ℝ) ≤ 100 := by norm_num
        _ = (100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e : -((1 / 3 : ℝ) ^ 4) = -((1 : ℝ) / 81) := by norm_num
    unfold aux_sym_7357.aux_decl_302
    rw [e, Real.rpow_neg aux_sym_4786.le]
    calc (sc.T ^ ((1 : ℝ) / 81))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (h2.trans h1)
      _ = 1 / 3 := by norm_num
  have h0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 := aux_sym_4207 sc 4
  rw [h3]
  nlinarith [mul_nonneg h0 h0]

theorem aux_le_lem_2934 (s : AuxStruct286) (ht : aux_sym_7357.auxDef_12108 s) : s.τ ≤ s.T⁻¹ ^ 80 := by
  have h_step_13103 : 0 < s.T := by linarith [s.aux_sym_5686]
  have h_step_44820 : 1 ≤ s.T := by linarith [s.aux_sym_5686]
  have h_step_41701 : s.T ^ (-20 : ℝ) = (s.T ^ 20)⁻¹ := by rw [Real.rpow_neg h_step_13103.le]; norm_cast
  have he : s.e ≤ (s.T ^ 20)⁻¹ := h_step_41701 ▸ ht.2.2
  have hq : s.e / s.T ≤ s.T⁻¹ ^ 21 := by
    calc s.e / s.T = s.e * s.T⁻¹ := div_eq_mul_inv _ _
      _ ≤ (s.T ^ 20)⁻¹ * s.T⁻¹ := mul_le_mul_of_nonneg_right he (inv_nonneg.2 h_step_13103.le)
      _ = s.T⁻¹ ^ 21 := by rw [← inv_pow]; ring
  have h_step_6343 : 0 ≤ s.T⁻¹ := inv_nonneg.2 h_step_13103.le
  have h_step_1022 : s.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_step_44820
  calc s.τ ≤ (s.e / s.T) ^ 4 := s.fld_2523
    _ ≤ (s.T⁻¹ ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg s.aux_sym_1729.le h_step_13103.le) hq 4
    _ = s.T⁻¹ ^ 84 := by rw [← pow_mul]
    _ ≤ s.T⁻¹ ^ 80 := pow_le_pow_of_le_one h_step_6343 h_step_1022 (by norm_num)

theorem zmod_dist_le_lem_2 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : AuxStruct286, aux_sym_6649 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], AuxNs3837 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AuxNs3805 sc' (Q' i) (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q', AuxNs2909 B →
      sc.ω.AuxNs6603 (1 / 4) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : aux_sym_1797 → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        AuxNs1163 sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.auxDef_6224 P ((nnrealDef_97 (κ := κ) ϖ R' K).Y B))
          ((w.core P).aux_decl_62 (ϖ⁻¹ • aux_sym_4249.aux_sym_1256.aux_sym_23 (w.core P).W' (5 * ϖ * m)
            (zmodNnrealFinsetDef_6 (w.sys P h7) (5 * ϖ) (auxDef_568 g i₀ kl aux_sym_2565) Z))) ≤ aux_sym_7357.aux_decl_302 sc 4 := by
  obtain ⟨AuxStruct76, ch, h_step_45126⟩ := aux_sym_10207.Filter.zmod_dist_le_lem_5
  obtain ⟨aux_sym_2857, cr, hrc⟩ := dist_log_le_lem_4 hH
  obtain ⟨cs, h_step_12413⟩ := measurable_zmod_le_lem_4
  refine ⟨aux_sym_2857, ch + cr + cs + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS R' hR1 h_step_2433 sc' h_step_42058 hω hT hG hn Q' _ h_step_43154 aux_sym_5417 K B hB
  subst hn
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_17492 : ∀ c', c' ≤ ch + cr + cs + 100 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_step_36657 h).trans hS.fld_748
  have h_step_45884 : sc.T ^ (ch + cr + cs + 100) ≤ g.β := hE.aux_sym_7415.2.2.2.1
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := hE.aux_le_lem_4673
  have h_step_22233 : ((sc'.n : ℕ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.fld_1062).trans hS.r_le
  have hmn : sc'.n ≤ sc.n := hS.fld_1062.trans hS.r_le_n
  have h_step_25833 := g.fld_2681
  have aux_sym_989 := g.fld_2271
  have h_step_34010 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_step_48790 : Real.exp (i₀ * g.η) ≤ sc.T := by
    have hK : (i₀ : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right i₀ aux_sym_2565).trans hS.fld_750) h_step_25833.le
    exact (Real.exp_le_exp.mpr hK).trans hE.aux_sym_7415.2.2.1
  have h_step_3930 : sc.T ≤ ϖ := by
    rw [hS.exp_fld_16]
    have h2 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_45884
    have h3 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right aux_sym_989.le h_step_34010
    nlinarith
  have h_step_14753 : (ϖ : ℝ) ≤ g.β * sc.T := by
    rw [hS.exp_fld_16]
    have := mul_le_mul_of_nonneg_left h_step_48790 aux_sym_989.le
    nlinarith
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have h_step_11275 : ϖ ≠ 0 := fun h => by rw [h] at h_step_47700; simp at h_step_47700
  have h_step_46906 := h_step_45126 w sc' g (h_step_42058.mono (by omega)) Θ h_step_16016 (by rw [hT]; exact h_step_17492 ch (by omega)) κ sc'.n
    hS.fld_1701 h_step_22233 hS.fld_2473 ϖ R' (by rw [hT]; exact h_step_3930) (by rw [hT]; exact h_step_14753) (by rw [hG]; exact hR1)
    (by rw [hG]; exact h_step_2433) Q' (by rw [hT]; exact h_step_43154.mono (pow_le_pow_right₀ h_step_17974 (by omega)))
    (by rw [hT]; exact aux_sym_5417) _ K B hB
  have h_step_7709 := hrc w sc g (hE.mono (by omega)) ε Θ r κ sc'.n N ϖ i₀ kl aux_sym_2565 (hS.mono le_rfl (by omega))
    R' hR1 h_step_2433 sc' (h_step_42058.mono (by omega)) hω hT hG rfl Q' (h_step_43154.mono (pow_le_pow_right₀ h_step_17974 (by omega))) aux_sym_5417 K B hB
  rw [hω] at h_step_46906
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc' 3 = aux_sym_7357.aux_decl_302 sc 3 := by unfold aux_sym_7357.aux_decl_302; rw [hT]
  have h_step_21241 := aux_le_lem_6736 (le_trans (pow_le_pow_left₀ (by norm_num) h_step_16016 100) (h_step_17492 100 (by omega)))
  have hτ : sc.τ ≤ sc.T⁻¹ ^ 80 := aux_le_lem_2934 sc hE.aux_sym_4140
  have hτ' : sc'.τ ≤ sc.T⁻¹ ^ 80 := by rw [← hT]; exact aux_le_lem_2934 sc' h_step_42058.aux_sym_4140
  have hmeas : MeasurableSet (auxDef_568 g i₀ kl aux_sym_2565) := by unfold auxDef_568; exact measurableSet_Ioc
  have h_step_15990 : sc'.τ ≤ 1 := hτ'.trans (pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ aux_sym_9572))
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω h_step_46906 h_step_7709) (by norm_num) ?_
  rintro P hP ⟨hPs, h_step_50477⟩ h7 Z aux_sym_5944
  obtain ⟨-, h_step_43370⟩ := sc.aux_sym_7862 P hP
  have h_step_29079 : ((P : ℕ) : ℝ) ≤ sc'.Y := by
    have hw := sc'.aux_sym_7862
    rw [hω] at hw
    exact (hw P hP).2
  have h_step_18664 : ∀ α : AuxStruct196 κ sc'.n, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : AuxStruct196 κ sc'.n, ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.τ / 10 * Q' α.2 := by
    intro α
    have hh := (K α.2).hat
    have : ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.Y ^ sc'.n := pow_le_pow_left₀ (by positivity) h_step_29079 _
    linarith
  obtain ⟨E, h_step_50981, h_step_42209⟩ := zmod_le_lem_6 (q := fun α : AuxStruct196 κ sc'.n => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc'.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc'.n ≤ Q' α.2 := by nlinarith [h_step_18664 α, sc'.aux_sym_3445]
      exact_mod_cast h2)
  have h_step_29080 : AuxNs1163 sc'.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨h_step_50981, fun α => (h_step_42209 α).trans ?_⟩
    rw [div_le_iff₀ (h_step_18664 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc'.aux_sym_3445.le (h_step_18664 α).le
    linarith
  have h_step_28441 : AuxNs2909 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) :=
    aux_sym_1069.aux_lem_17925 h_step_29080.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc'.n)))
  have h_step_18853 : AuxNs2909 Z :=
    aux_sym_1069.aux_lem_17925 aux_sym_5944.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have h_step_23570 : ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
    have h_step_17229 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
    have h_step_5984 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_43370
    have hmn' : ((sc'.n : ℕ) : ℝ) ≤ (sc.n : ℝ) := by exact_mod_cast hmn
    have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by positivity
    calc ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hmn' h_step_17229
      _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_step_5984 aux_sym_1930
      _ ≤ _ := hE.aux_sym_4140.2.1
  set h_step_3496 := zmodNnrealFinsetDef_6 (w.sys P h7) (5 * ϖ) (auxDef_568 g i₀ kl aux_sym_2565)
    (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) with hXE
  set h_step_41888 := zmodNnrealFinsetDef_6 (w.sys P h7) (5 * ϖ) (auxDef_568 g i₀ kl aux_sym_2565) Z with hXZ
  have h_step_24235 : h_step_41888 = zmodNnrealFinsetDef_6 (w.sys P h7) (5 * ϖ) (auxDef_568 g i₀ kl aux_sym_2565)
      (fun ω k i => aux_sym_27 (P : ℕ) sc'.n (Z ω k i)) :=
    eq_of_measurable_zmod_lem (w.sys P h7) hmn (5 * ϖ) hmeas h_step_18853
  have h_step_4945 : AuxNs1163 sc.τ (fun α ω => aux_sym_27 (P : ℕ) sc'.n (Z ω α.1 α.2)) (fun α o => ((B o α).val : ℤ)) :=
    of_zmod_prime_lem_15 hmn aux_sym_5944
  have h_step_32980 := h_step_12413 w sc Θ h_step_16016 (h_step_17492 cs (by omega)) hE.aux_sym_4140 κ sc'.n hS.fld_1701 h_step_22233 hS.fld_2473 P h7 h_step_23570 ϖ
    (by exact_mod_cast h_step_47700) _ hmeas sc.τ sc'.τ hτ hτ' _ _ _ h_step_4945 h_step_29080
  have h_step_31718 : aux_sym_34 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) h_step_3496 :=
    of_measurable_zmod_lem_10 (w.sys P h7) (5 * ϖ) hmeas h_step_28441 le_rfl
  have h_step_2551 : aux_sym_34 Z h_step_41888 := of_measurable_zmod_lem_10 (w.sys P h7) (5 * ϖ) hmeas h_step_18853 hmn
  have h_step_19003 : AuxNs3134 (ϖ⁻¹ • h_step_3496) := ((aux_lem_5172 _).1.smul _ _ h_step_31718).aux_lem_32935 h_step_28441.1
  have h_step_47392 : AuxNs3134 (ϖ⁻¹ • h_step_41888) := ((aux_lem_5172 _).1.smul _ _ h_step_2551).aux_lem_32935 h_step_18853.1
  have aux_sym_3318 : ϖ⁻¹ • aux_sym_23 (w.core P).W' (5 * ϖ * (sc'.n : ℝ≥0)) h_step_41888 =
      aux_sym_23 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_step_41888) := by
    rw [← eq_of_nnreal_lem_472 h_step_18853 h_step_2551]
    congr 1
    rw [mul_comm 5 ϖ, mul_assoc, ← mul_assoc ϖ⁻¹, inv_mul_cancel₀ h_step_11275, one_mul]
  have aux_sym_8526 := nnreal_finset_eq_of_measurable_lem (w.sys P h7) ϖ hmeas h_step_28441
  have aux_sym_1538 : dist (w.A.auxDef_6224 P ((nnrealDef_221 ϖ R' fun v => nnrealDef_22 (κ := κ) K v).Y B)) ((w.core P).aux_decl_62 (ϖ⁻¹ • h_step_3496)) ≤
      aux_sym_7357.aux_decl_302 sc 3 := by
    rw [← h_step_1806, hXE, ← aux_sym_8526]
    exact hPs h7 E h_step_29080
  have hc1 := h_step_50477 (ϖ⁻¹ • h_step_3496) h_step_19003
  have aux_sym_514 : dist ((w.core P).aux_decl_62 (aux_sym_23 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_step_3496)))
      ((w.core P).aux_decl_62 (aux_sym_23 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_step_41888))) ≤ dist (ϖ⁻¹ • h_step_3496) (ϖ⁻¹ • h_step_41888) := by
    rw [(w.core P).aux_lem_6748.dist_eq]
    exact dist_le_of_nnreal_lem_42 h_step_19003 h_step_47392 _
  have hc3 : dist (ϖ⁻¹ • h_step_3496) (ϖ⁻¹ • h_step_41888) ≤ aux_sym_7357.aux_decl_302 sc 4 / 2 := by
    rw [dist_comm, h_step_24235]
    exact h_step_32980
  rw [aux_sym_3318]
  have h_step_35581 := dist_triangle (w.A.auxDef_6224 P ((nnrealDef_97 (κ := κ) ϖ R' K).Y B))
    ((w.core P).aux_decl_62 (aux_sym_23 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_step_3496)))
    ((w.core P).aux_decl_62 (aux_sym_23 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_step_41888)))
  have h0 := aux_sym_4207 sc 3
  linarith

end aux_sym_10207.Filter.AuxNs4717
