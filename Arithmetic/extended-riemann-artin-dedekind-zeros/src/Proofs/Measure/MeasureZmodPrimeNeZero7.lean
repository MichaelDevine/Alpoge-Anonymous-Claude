module

public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodLogLe2
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureZmodNnreal8
public import Proofs.Measure.MeasureDistNnrealLe7
public import Proofs.General.AuxLeLemmas188
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

set_option maxHeartbeats 800000 in
theorem zmod_prime_ne_zero_lem_3 (hS : expNnrealDef_4) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → AuxNs5949 m a → (∀ j μ, a j μ ≤ 1) → g.AuxNs4445 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i) →
    ∀ (q' : ℕ) [NeZero q'], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q' → ∀ ζ' : aux_sym_10207.ZmodDistLogStruct2 w sc q' a,
    ∀ (aux_sym_9563 : ℕ) [NeZero aux_sym_9563], (∀ P ∈ sc.ω.S, Nat.Coprime aux_sym_9563 P) →
    ∀ (q : ℕ) [NeZero q], (aux_sym_9563 : ℝ) * q' * (g.β * sc.T) ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ (M : ℕ) [NeZero M], (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log ((aux_sym_9563 * M : ℕ) : ℝ) ≤ sc.T / 2 →
    ∀ (h_step_42517 : w.AuxNs3805 sc M a) (h_step_44028 : w.AuxNs3805 sc (aux_sym_9563 * M) a),
    ∀ (J : w.AuxNs3805 sc q a) (X₁ : aux_sym_1797 → ZMod q) (E : aux_sym_1797 → ZMod aux_sym_9563) (X' : aux_sym_1797 → ZMod q'),
      AuxNs2909 (fun o => (X₁ o, E o, X' o)) →
      dist (J.Y (fun o => X₁ o + ((E o).val : ZMod q) + ((aux_sym_9563 * (X' o).val : ℕ) : ZMod q)) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 X₁ E))
        (ζ'.Y X' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 X₁ E)) ≤ 10 / sc.T := by
  obtain ⟨cF, hF⟩ := zmod_prime_ne_zero_lem_5 hS 10
  refine ⟨cF + 30, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_step_26731 l L h_step_40477 hL a m hm hst hle hon h_step_3053 q' _ hq' ζ' aux_sym_9563 _ hcop q _ hq h_step_7959 M _ hM
    h_step_14570 aux_sym_2506 h_step_23924 J X₁ E X' hU
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_7728 : sc.e ≤ (sc.T ^ (cF + 30))⁻¹ := hR.1.1
  have h_step_37521 : g.β⁻¹ ≤ sc.τ := hR.1.2
  have h_step_49283 : sc.T ^ (cF + 30) ≤ g.β := hR.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_45884 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have h_step_19095 : 1 ≤ g.β * sc.T := le_trans aux_sym_9572 h_step_45884
  have hD1 : 1 ≤ (g.β * sc.T) ^ (cF + 30) := one_le_pow₀ h_step_19095
  have hD0 : 0 < (g.β * sc.T) ^ (cF + 30) := by linarith
  have h_step_49699 : sc.T ^ 10 ≤ (g.β * sc.T) ^ (cF + 30) :=
    (pow_le_pow_left₀ (by linarith) h_step_45884 10).trans (pow_le_pow_right₀ h_step_19095 (by omega))
  have h_step_22466 : 1 ≤ aux_sym_9563 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_9563)
  have h_step_55099 : (1 : ℝ) ≤ aux_sym_9563 := by exact_mod_cast h_step_22466
  have h_step_10961 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_step_14299 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_7053 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h_step_22689 : (q' : ℝ) * (g.β * sc.T) ^ (cF + 30) ≤ q := by
    refine le_trans ?_ hq
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h_step_55099
  have h_step_44009 : (q : ℝ) ≤ M := le_trans (le_mul_of_one_le_right h_step_14299.le hD1) hM
  have h_step_7427 : (q' : ℝ) * sc.T ^ 10 ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left h_step_49699 (by positivity)) (h_step_22689.trans h_step_44009)
  have hNM : ((aux_sym_9563 * M : ℕ) : ℝ) = aux_sym_9563 * M := by push_cast; ring
  have h_step_20007 : (M : ℝ) ≤ ((aux_sym_9563 * M : ℕ) : ℝ) := by rw [hNM]; exact le_mul_of_one_le_left h_step_7053.le h_step_55099
  have h_step_41689 : (aux_sym_9563 : ℝ) ≤ ((aux_sym_9563 * M : ℕ) : ℝ) := by
    rw [hNM]; exact le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have h_step_4247 : Real.log M ≤ sc.T / 2 := le_trans (Real.log_le_log h_step_7053 h_step_20007) h_step_14570
  have h_step_52043 : Real.log aux_sym_9563 ≤ sc.T / 2 := le_trans (Real.log_le_log (by linarith) h_step_41689) h_step_14570
  have h_step_52646 : Real.log aux_sym_9563 + Real.log M ≤ sc.T / 2 := by
    rw [← Real.log_mul (by positivity) h_step_7053.ne', ← hNM]; exact h_step_14570
  have h_step_25823 : ((aux_sym_9563 * M : ℕ) : ℝ) ≤ Real.exp (sc.T / 2) :=
    (Real.log_le_iff_le_exp (by rw [hNM]; positivity)).1 h_step_14570
  have aux_sym_4200 : Real.exp (sc.T / 2) ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have h_step_20504 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity)) hq'
  have h_step_47733 : AuxNs1240 cF sc g := AuxNs1240.mono (by omega) hR
  have h_step_52251 : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ h_step_19095 (by omega)) hG
  have h_step_14050 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h_step_41701 : (sc.T ^ (cF + 30))⁻¹ ≤ (sc.T ^ 20)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
    have := mul_le_mul_of_nonneg_right (aux_sym_7728.trans h_step_41701) (by positivity : (0 : ℝ) ≤ sc.T ^ 20)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  obtain ⟨r, B'', h_step_4066⟩ := MeasureZmodNs129.aux_lem_31689 (M := M) X₁ E X' hU
  obtain ⟨h_step_29993, h_step_22935, hVr, h_step_29740, h_step_16388, h_step_45997, hXB, h_step_50810, h_step_16523⟩ := MeasureZmodNs129.aux_sym_8186 h_step_4066
  let aux_sym_755 : ZMod aux_sym_9563 × ZMod M × ZMod q' × (ZMod q × ZMod aux_sym_9563) ≃
      (ZMod M × ZMod q') × (ZMod aux_sym_9563 × (ZMod q × ZMod aux_sym_9563)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBX : AuxNs2909 (aux_sym_352 B'' X') := (aux_sym_3104.1 (aux_sym_1069.aux_lem_17925 h_step_29993 aux_sym_755)).1
  have h_step_8320 := aux_sym_3104.1 hBX
  have h_step_13705 : AuxNs2909 X' := h_step_8320.2.1
  have hLr : Loc r := hVr.2.1
  have h_step_43416 : Loc (MeasureZmodNs129.zmodDef_150 r B'' X₁ E) := h_step_50810.1
  have hLc : Loc (aux_sym_352 X₁ E) := h_step_16388.2.1
  have h_step_52285 : Loc B'' := h_step_8320.1.1
  have h_step_45358 : Loc (aux_sym_352 B'' (aux_sym_352 X₁ E)) := AuxNs325.aux_sym_9630 h_step_52285 hLc Prod.mk
  have h_step_3799 : Loc (aux_sym_352 r (aux_sym_352 B'' (aux_sym_352 X₁ E))) := AuxNs325.aux_sym_9630 hLr h_step_45358 Prod.mk
  have hlq : Real.log q ≤ sc.T / 4 := h_step_7959
  have h_step_3871 : H (aux_sym_352 X₁ E) ≤ sc.T := by
    refine (log_card_le_lem_38 hLc).trans ?_
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul h_step_14299.ne' (by positivity)]
    linarith
  have h_step_3031 : H (MeasureZmodNs129.zmodDef_150 r B'' X₁ E) ≤ sc.T := by
    refine (log_card_le_lem_38 h_step_43416).trans ?_
    rw [ZMod.card]; linarith
  have h_step_44158 : H (aux_sym_352 B'' (aux_sym_352 X₁ E)) ≤ sc.T := by
    refine (log_card_le_lem_38 h_step_45358).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul h_step_7053.ne' (by positivity), Real.log_mul h_step_14299.ne' (by positivity)]
    linarith
  have hHs : H (aux_sym_352 r (aux_sym_352 B'' (aux_sym_352 X₁ E))) ≤ 2 * sc.T := by
    refine (log_card_le_lem_38 h_step_3799).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul h_step_7053.ne' (by positivity), Real.log_mul h_step_14299.ne' (by positivity)]
    linarith
  have h_step_13409 : auxDef_10189 (MeasureZmodNs129.zmodDef_150 r B'' X₁ E) (aux_sym_352 r (aux_sym_352 B'' (aux_sym_352 X₁ E))) := by
    intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [MeasureZmodNs129.zmodDef_150, h1, h2, h3, h4]
  have h_step_35875 : auxDef_10189 (MeasureZmodNs129.zmodDef_199 X₁ E X') (aux_sym_352 X' (aux_sym_352 X₁ E)) := by
    intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [MeasureZmodNs129.zmodDef_199, h1, h2, h3]
  have h_step_4081 : auxDef_10189 (aux_sym_76 B'' (aux_sym_1850 X')) (aux_sym_352 B'' X') := by
    intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [aux_sym_76, aux_sym_1850, h1, h2]
  have h_step_7681 : (Fintype.card (ZMod aux_sym_9563) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact h_step_41689.trans (h_step_25823.trans aux_sym_4200)
  have h2 := dist_le_of_zmod_coprime_lem w h_step_23924 aux_sym_2506 h_step_22466 hcop hLr h_step_7681 h_step_22935 hVr
    (fun d : ZMod aux_sym_9563 => ((d.val : ℕ) : ℤ)) h_step_29740
    (by rw [AuxNs325.aux_eq_zero_lem_490 (fun o ho => ho (MeasureZmodNs129.aux_eq_lem_5112 o))]; linarith [sc.aux_sym_3445])
  have h_step_21567 : (Fintype.card (ZMod (aux_sym_9563 * M)) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact h_step_25823.trans aux_sym_4200
  have h_step_43668 : 2 * aux_sym_9563 * q' / q + q' / M + q / (aux_sym_9563 * M) ≤ sc.τ / 4 := by
    have a1 : (aux_sym_9563 : ℝ) * q' / q ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ h_step_14299 hD0]; linarith
    have a2 : (q' : ℝ) / M ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ h_step_7053 hD0]
      have : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (by linarith) hD1) h_step_22689
      nlinarith [le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ q) hD1]
    have a3 : (q : ℝ) / (aux_sym_9563 * M) ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      nlinarith
    have aux_sym_8433 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cF + 30) := pow_le_pow_right₀ h_step_19095 (by omega)
    have aux_sym_6438 : 16 / (g.β * sc.T) ^ (cF + 30) ≤ sc.τ := by
      refine le_trans ?_ h_step_37521
      rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_step_45916]
      nlinarith
    have e2 : 2 * (aux_sym_9563 : ℝ) * q' / q = 2 * ((aux_sym_9563 : ℝ) * q' / q) := by ring
    rw [e2]
    have : 1 / (g.β * sc.T) ^ (cF + 30) = (16 / (g.β * sc.T) ^ (cF + 30)) / 16 := by ring
    linarith
  have h1 := dist_le_of_zmod_coprime_lem w h_step_23924 J (aux_sym_9563 := 1) le_rfl (fun P _ => Nat.coprime_one_left _) h_step_43416 h_step_21567 h_step_45997 hXB
    (fun b : ZMod (aux_sym_9563 * M) => ((b.val : ℕ) : ℤ)) h_step_29740 ((MeasureZmodNs129.aux_le_lem_7701 h_step_4066).trans h_step_43668)
  have h3 := hF w sc g h_step_47733 h_step_52251 q₀ hq₀ h_step_26731 l L h_step_40477 hL a m hm hst hle hon h_step_3053 q' h_step_20504 M h_step_7427 h_step_4247 aux_sym_2506 B'' X' hBX
  have hC := ζ'.cell M h_step_7427 h_step_4247 aux_sym_2506 B'' X' hBX
  have aux_sym_8976 := AuxNs1686.AuxNs3805.aux_le_lem_8864 w h_step_23924 h_step_29740 h_step_45358 h_step_44158
  have key := AuxNs5859.dist_le_lem_47 w.A h_step_29993 h_step_13409 h_step_16523 h_step_50810 h_step_35875 h_step_4081 h_step_16388 (h_step_23924.mean _ h_step_29740) (aux_sym_2506.mean _ h_step_22935)
    (J.mean _ h_step_45997) (ζ'.mean _ h_step_13705) (h_step_23924.fix _ h_step_29740) (aux_sym_2506.fix _ h_step_22935) (J.fix _ h_step_45997) (ζ'.fix _ h_step_13705)
    (by linarith [sc.aux_sym_1729] : (0 : ℝ) ≤ 50 * sc.e) (by positivity : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹)
    (one_le_pow₀ aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ 3) h_step_3871 h_step_3031 h1 h2 h3 hC aux_sym_8976
  exact key.trans (AuxNs5859.aux_le_lem_1607 hT sc.aux_sym_1729.le h_step_14050 hHs (by linarith) (by linarith))

end aux_sym_10207.AuxNs204
