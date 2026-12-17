module

public import Proofs.Measure.MeasureZmodPrimeNeZero2
public import Proofs.Measure.MeasureZmodNnrealLe11
public import Proofs.General.LogSqrtNnrealLe4
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.ZMod.ZmodExpLogLe
public import Proofs.Measure.MeasureZmodDistLe32
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

set_option maxHeartbeats 800000 in
theorem zmod_prime_ne_zero_lem_5 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → AuxNs5949 m a → (∀ j μ, a j μ ≤ 1) → g.AuxNs4445 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q →
    ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.AuxNs3805 sc Q a) (B : aux_sym_1797 → ZMod Q) (X : aux_sym_1797 → ZMod q), AuxNs2909 (aux_sym_352 B X) →
      aux_sym_6129 (J.Y (aux_sym_76 B (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨aux_sym_9789, hE⟩ := MeasureZmodNs99.zmod_prime_ne_zero_lem_4 hS (c₁ + 1)
  refine ⟨aux_sym_9789 + 4 * (c₁ + 5) + 2, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_step_26731 l L h_step_40477 h_step_3053 a m hm hst h_step_22516 hon hsupp q _ hq Q _ hQ h_step_6634 J B X hBX
  haveI : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hc : 4 * (c₁ + 5) + 1 ≤ aux_sym_9789 + 4 * (c₁ + 5) + 2 := by omega
  have h_step_39800 : (1 : ℝ) ≤ sc.T ^ (aux_sym_9789 + 4 * (c₁ + 5) + 2) := one_le_pow₀ aux_sym_9572
  have h_step_27044 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_49433 : (q₀ : ℝ) ^ m ≤ q := le_trans (le_mul_of_one_le_right (by positivity) h_step_39800) hq
  have h_step_49406 : q₀ ^ m ≤ q := by exact_mod_cast h_step_49433
  have hs0 : 0 < q / q₀ ^ m := Nat.div_pos h_step_49406 (pow_pos hq₀.pos m)
  haveI : NeZero (q / q₀ ^ m) := ⟨hs0.ne'⟩
  obtain ⟨X', h_step_39926, h_step_33117⟩ := MeasureZmodNs120.aux_le_lem_2615 (d := q₀ ^ m) (s := q / q₀ ^ m) h_step_49406 rfl hBX
  have h_step_3981 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_step_27044.le (one_le_pow₀ aux_sym_9572)) hQ
  have h_step_1917 : q₀ ^ m * (q / q₀ ^ m) ≤ Q := by
    have : q₀ ^ m * (q / q₀ ^ m) ≤ q := Nat.mul_div_le q (q₀ ^ m)
    have hq' : q ≤ Q := by exact_mod_cast h_step_3981
    omega
  have aux_sym_9943 : ((q₀ ^ m : ℕ) : ℝ) * sc.T ^ aux_sym_9789 ≤ Q := by
    rw [Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity)) (hq.trans h_step_3981)
  have aux_sym_398 := hE w sc g (AuxNs1240.mono (by omega) hR)
    (le_trans (pow_le_pow_right₀ (by
      obtain ⟨⟨-, -⟩, -, -, h_step_49283, -⟩ := hR
      have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
      exact one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572) (by omega)) hG)
    q₀ hq₀ h_step_26731 l L h_step_40477 h_step_3053 a m hm hst h_step_22516 hon hsupp (q / q₀ ^ m) Q (by rw [← Nat.cast_pow]; exact aux_sym_9943) h_step_1917
    h_step_6634 J B X' h_step_39926
  obtain ⟨h_step_53770, h_step_45997, h_step_31241⟩ := aux_sym_3104.1 hBX
  obtain ⟨-, h_step_14372, h_step_34865⟩ := aux_sym_3104.1 h_step_39926
  have hY := (Indep.aux_sym_4519 h_step_53770 h_step_31241 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have hY' := (Indep.aux_sym_4519 h_step_53770 h_step_34865 fun x : ZMod (q₀ ^ m * (q / q₀ ^ m)) =>
    Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have he := hR.1.1
  have h_step_47843 : (sc.T ^ (4 * (c₁ + 5) + 1)) ≤ sc.T ^ (aux_sym_9789 + 4 * (c₁ + 5) + 2) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_3759 : (sc.T ^ (aux_sym_9789 + 4 * (c₁ + 5) + 2))⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ :=
    inv_anti₀ (by positivity) h_step_47843
  have h_step_13602 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := by
    refine le_trans ?_ h_step_3759
    rw [Nat.cast_pow, div_le_iff₀ h_step_27044, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hq
  have hK1 : (1 : ℝ) ≤ sc.T ^ (4 * (c₁ + 5) + 1) := one_le_pow₀ aux_sym_9572
  have h_step_16148 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ 1 / 4 := by
    refine h_step_13602.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans h_step_49552 (le_self_pow₀ aux_sym_9572 (by omega))))
  have h_step_40243 : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 B (aux_sym_1850 X)) ω ≠ aux_sym_1850 (aux_sym_76 B (aux_sym_1850 X')) ω) ≤ ((q₀ ^ m : ℕ) : ℝ) / q := by
    refine le_trans (aux_sym_9833.aux_le_lem_6681 fun ω h => ?_) h_step_33117
    intro hc
    apply h
    simp only [aux_sym_1850, aux_sym_76] at hc ⊢
    rw [hc]
  have hdist := AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w J J hY hY' h_step_16148 h_step_40243
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) ≤ Real.sqrt sc.T := by
    have := aux_sym_9833.le_of_zmod_log_lem_13 w.A.toAuxStruct53 h_step_53770 (fun x => x) (T := sc.T) (by linarith)
    simpa using this
  have hab := aux_le_lem_3977 (aux_sym_9505 w.A.toAuxStruct53 B) (J.Y (aux_sym_76 B (aux_sym_1850 X))) (J.Y (aux_sym_76 B (aux_sym_1850 X')))
  rw [aux_sym_876 (aux_sym_9505 _ _) (J.Y _), aux_sym_876 (aux_sym_9505 _ _) (J.Y _)] at hab
  have aux_sym_6653 : 0 ≤ dist (J.Y (aux_sym_76 B (aux_sym_1850 X))) (J.Y (aux_sym_76 B (aux_sym_1850 X'))) := dist_nonneg
  have hmul := mul_le_mul h_step_27243 hdist aux_sym_6653 (Real.sqrt_nonneg _)
  have aux_sym_4717 := (le_abs_self _).trans hab
  have h_step_10424 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
  have h_step_1097 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [sc.aux_sym_2272, one_div_le_one_div_of_le (by norm_num) aux_sym_9572]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self he0 aux_sym_9572
  have hx0 : 0 ≤ 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ := by
    have := sc.aux_sym_3445; positivity
  have hxK : 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := he.trans h_step_3759
    have h2 : (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ = (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ := by
      rw [pow_succ, mul_inv]
    have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h_step_49552
    have h4 : 0 ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by positivity
    have h5 : (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ * (1 / 100) :=
      mul_le_mul_of_nonneg_left h3 h4
    linarith
  have hnum := LogSqrtNs9.sqrt_le_lem_52 h_step_49552 he0 h_step_10424 hx0 hxK
  calc aux_sym_6129 (J.Y (aux_sym_76 B (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B)
      ≤ aux_sym_6129 (J.Y (aux_sym_76 B (aux_sym_1850 X'))) (aux_sym_9505 w.A.toAuxStruct53 B) +
        aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) * dist (J.Y (aux_sym_76 B (aux_sym_1850 X))) (J.Y (aux_sym_76 B (aux_sym_1850 X'))) := by linarith [aux_sym_4717]
    _ ≤ (sc.T ^ (c₁ + 1))⁻¹ + Real.sqrt sc.T * (20 * sc.e + 20 * aux_sym_2300 (2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ) sc.T) :=
        add_le_add aux_sym_398 hmul
    _ ≤ (sc.T ^ c₁)⁻¹ := hnum

end aux_sym_10207.AuxNs204
