module
public import Proofs.Measure.MeasureGaloisNumberField307
public import Proofs.Measure.MeasureGaloisNumberField310
public import Proofs.Measure.MeasurableMeasureGaloisLe15
public import Proofs.Finset.ExpNnrealFinsetMem2
public import Proofs.Measure.MeasureIntegralGalois15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.AuxNs38

namespace MeasureGaloisNs150

private theorem finset_lem_9 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) {n' : ℕ} (hn : t.n ≤ n') :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, p d ≤ g.auxDef_4211 L) ∧
      t.nnrealFinsetIndicatorDef L = ∑ d ∈ Finset.range n', aux_sym_55 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  by_cases hL : L ≤ g.K
  · obtain ⟨p, hmono, hβ, hi, -, hsum⟩ := t.exp_finset_le_lem_8 hn hL
    refine ⟨p, hmono, hβ, fun d => ?_, hsum⟩
    obtain ⟨i, h_step_52682, hpi⟩ := hi d
    rw [hpi, aux_sym_6503.auxDef_4211, aux_sym_6503.expDef_36]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_52682) g.fld_2681.le)) g.fld_2271.le
  · push_neg at hL
    have h0 : t.aux_sym_8806 0 = 0 := by rw [← t.flat g.K hL]; exact t.zero g.K le_rfl
    have aux_sym_6647 : ∀ i, t.aux_sym_8806 i = 0 := fun i => Nat.le_zero.mp (h0 ▸ t.anti (Nat.zero_le i))
    let t0 : AuxStruct14 g 0 :=
      ⟨fun _ => 0, fun _ _ _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
    obtain ⟨p, hmono, hβ, hi, -, hsum⟩ :=
      t0.exp_finset_le_lem_8 (n' := n') (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨p, hmono, hβ, fun d => ?_, ?_⟩
    · obtain ⟨i, aux_sym_8999, hpi⟩ := hi d
      have h_step_3861 : i = 0 := by omega
      subst h_step_3861
      rw [hpi, aux_sym_6503.auxDef_4211, aux_sym_6503.expDef_36]
      simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_right g.fld_2271.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) g.fld_2681.le))
    · rw [← hsum]
      funext m μ
      simp [AuxStruct14.nnrealFinsetIndicatorDef, AuxStruct14.aux_sym_8131, aux_sym_6647]

end MeasureGaloisNs150

theorem aux_le_lem_7365 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : expLogDef_3 L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (g : aux_sym_6503) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (t : AuxStruct14 g Lp),
      w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd → t.n ≤ 2 * m → AuxNs5372 κ ω m ℓ S wd (2 * m) q →
      w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => t.nnrealFinsetIndicatorDef Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹ := by
  obtain ⟨c, hc⟩ := aux_sym_9833.Field.AuxNs305.exp_log_le_lem_44 L hW
  refine ⟨c + 31, by omega, ?_⟩
  intro w ω β g Lp m h k Y q inst ℓ S G wd t hR aux_sym_1982 hB
  obtain ⟨p, hmono, h_step_42089, hpj, hsum⟩ := MeasureGaloisNs150.finset_lem_9 t aux_sym_1982
  have h_step_15435 : c ≤ c + 31 := by omega
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) hR.1.aux_sym_2732.1
  have h_step_19773 : (m : ℝ) ^ (40 * (c + 31)) ≤ S := hR.1.fld_1307
  have h_step_6812 : (0 : ℝ) ≤ ℓ := le_trans (by norm_num) hR.1.fld_1188
  have h_step_20545 : ℓ ≤ m := by
    have h_step_18002 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.1.fld_1188]
    calc ℓ ≤ 200 * ℓ := by linarith
      _ ≤ (200 * ℓ) ^ (c + 31) := le_self_pow₀ h_step_18002 (by omega)
      _ ≤ m := hR.1.fld_581
  have hpr : 1 ≤ g.expDef_36 Lp := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg Lp) g.fld_2681.le)
  have hX1 : 1 ≤ S * g.expDef_36 Lp := one_le_mul_of_one_le_of_one_le hS1 hpr
  have h_step_5593 : S ^ (c + 31) ≤ g.β :=
    le_trans (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _) hR.1.fld_2737
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ hS1) h_step_5593
  have h_step_37761 : g.β ≤ g.auxDef_4211 Lp := le_mul_of_one_le_right (by linarith) hpr
  have h_step_19687 : ∀ e ≤ 40 * (c + 31) + 2, g.auxDef_4211 Lp * (m : ℝ) ^ e ≤ wd := fun e he =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 he) (by linarith)) hR.1.fld_1878
  have h_step_3408 : g.auxDef_4211 Lp ≤ wd := by simpa using h_step_19687 0 (Nat.zero_le _)
  have h_step_36967 : 1 ≤ wd := by linarith
  have aux_sym_3668 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_step_38860 : wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith
  have hA1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
  have h_step_47421 : ∀ d, p d * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := fun d =>
    mul_le_mul_of_nonneg_right ((hpj d).trans (h_step_3408.trans h_step_38860)) (by linarith)
  have hp0 : ∀ d, 0 ≤ p d := fun d => by linarith [h_step_42089 d]
  have h_step_3243 : ∀ d, (p d * S) ^ c ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := fun d =>
    (pow_le_pow_left₀ (mul_nonneg (hp0 d) (by linarith)) (h_step_47421 d) c).trans (pow_le_pow_right₀ hA1 h_step_15435)
  obtain ⟨P0, hP0⟩ : ω.S.Nonempty := by
    by_contra aux_sym_8036
    rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
    have h1 := ω.aux_sym_7409
    rw [aux_sym_8036, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h_step_8974 : (0 : ℝ) < (P0 : ℕ) := by exact_mod_cast P0.2.pos
  have h_step_28053 : (Y : ℝ) ≤ (P0 : ℕ) := by exact_mod_cast (hR.1.thin P0 hP0).1.le
  have h_step_40752 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hA1) hR.1.fld_68
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have aux_sym_1236 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 40 := pow_le_pow_right₀ hm1 (by norm_num)
  have h_step_7959 : Real.log q ≤ (m : ℝ) ^ 3 := by
    have h_step_44469 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_6812 h_step_20545 2
    calc Real.log q ≤ m * ℓ ^ 2 := hB.2
      _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_step_44469 (by linarith)
      _ = (m : ℝ) ^ 3 := by ring
  have h_step_35002 : (m : ℝ) ^ 3 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_step_19773
  have h_step_17716 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := by
    have h_step_14798 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by rw [mul_pow]; nlinarith
    have hmw : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le aux_sym_3668 h_step_36967
    have h_step_10349 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      calc 4 * S = 4 * 1 * S := by ring
        _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmw (by norm_num)) (by linarith)
    exact h4.trans ((pow_le_pow_left₀ (by linarith) h_step_10349 20).trans (pow_le_pow_right₀ hA1 (by omega)))
  have h_step_18220 : ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c ≤
      g.auxDef_4211 Lp * (m : ℝ) ^ (40 * c + 2) := by
    have h_step_15217 : (2 : ℝ) * m ≤ (m : ℝ) ^ 2 := by nlinarith
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ ∑ _d ∈ Finset.range (2 * m), g.auxDef_4211 Lp * (m : ℝ) ^ (40 * c) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (hpj _) (by positivity)
      _ = g.auxDef_4211 Lp * ((2 * (m : ℝ)) * (m : ℝ) ^ (40 * c)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ g.auxDef_4211 Lp * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_15217 (by positivity)) (by linarith)
      _ = g.auxDef_4211 Lp * (m : ℝ) ^ (40 * c + 2) := by ring
  rw [hsum]
  refine aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs346.aux_lem_196 (hc w ω β S G ((m : ℝ) ^ 40) Y (2 * m) q p hR.aux_sym_2732 ?_ ?_ ?_ ?_ ?_ (by omega) ?_
    ?_ (fun d _ => hmono (Nat.le_succ d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_
  ·
    exact hR.2.2.trans (h_step_20545.trans (le_self_pow₀ hm1 (by norm_num)))
  ·
    exact le_trans (by norm_num) (le_trans hm (le_self_pow₀ hm1 (by norm_num)))
  ·
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hm1 (by omega)) h_step_19773
  ·
    exact AuxNs1686.AuxNs1736.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 h_step_15435)) hR.2.1
  ·
    have h_step_10908 : Real.log (2 * Y) ≤ 2 * m := by
      have hl : Real.log (2 * Y) ≤ Real.log (2 * (P0 : ℕ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) h_step_8974.ne'] at hl
      have := Real.log_two_lt_d9
      linarith [hR.1.log_fld_18 P0 hP0]
    push_cast
    calc 2 * (m : ℝ) * Real.log (2 * Y) ≤ 2 * m * (2 * m) :=
          mul_le_mul_of_nonneg_left h_step_10908 (by linarith)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith
      _ ≤ (m : ℝ) ^ 40 := aux_sym_1236
  ·
    push_cast
    have : (m : ℝ) ^ 2 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_step_19773
    nlinarith
  ·
    exact h_step_10953.trans (h_step_42089 0)
  ·
    intro d _
    have hpd : 0 < p d := by linarith [h_step_42089 d]
    have aux_sym_8683 : S * p (d + 1) / p d ≤ S * g.expDef_36 Lp := by
      rw [div_le_iff₀ hpd]
      have h1 : p (d + 1) ≤ g.expDef_36 Lp * p d :=
        calc p (d + 1) ≤ g.auxDef_4211 Lp := hpj _
          _ = g.β * g.expDef_36 Lp := rfl
          _ ≤ p d * g.expDef_36 Lp := mul_le_mul_of_nonneg_right (h_step_42089 d) (by linarith)
          _ = g.expDef_36 Lp * p d := mul_comm _ _
      calc S * p (d + 1) ≤ S * (g.expDef_36 Lp * p d) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = S * g.expDef_36 Lp * p d := by ring
    calc (S * p (d + 1) / p d) ^ c ≤ (S * g.expDef_36 Lp) ^ c :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (hp0 _)) hpd.le) aux_sym_8683 c
      _ ≤ (S * g.expDef_36 Lp) ^ (c + 31) := pow_le_pow_right₀ hX1 h_step_15435
      _ ≤ g.β := hR.1.fld_2737
      _ ≤ p d := h_step_42089 d
  ·
    exact (h_step_3243 _).trans hR.1.fld_68
  ·
    exact (h_step_3243 _).trans hR.1.fld_479
  ·
    calc (Y : ℝ) ^ (2 * m) * (p (2 * m) * S) ^ c
        ≤ ((P0 : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h_step_28053 _) (h_step_3243 _)
            (pow_nonneg (mul_nonneg (hp0 _) (by linarith)) _) (by positivity)
      _ ≤ q := hB.1 P0 hP0
  ·
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log aux_sym_2439).symm
      _ ≤ Real.exp ((m : ℝ) ^ 40) := Real.exp_le_exp.mpr (h_step_7959.trans aux_sym_1236)
  ·
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · have hd : (Fintype.card w.D : ℝ) ≤ m := w.card_le_lem_138.trans (hR.2.2.trans h_step_20545)
      have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have h_step_49658 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
      calc (Fintype.card w.D : ℝ) * Real.log q ≤ m * (m : ℝ) ^ 3 :=
            mul_le_mul hd h_step_7959 h_step_49658 (by positivity)
        _ = (m : ℝ) ^ 4 := by ring
        _ ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_step_19773
    calc 4 * ((P : ℕ) : ℝ) ^ (2 * m) * S ^ 20 = ((P : ℕ) : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul_of_nonneg_left h_step_17716 (by positivity)
      _ ≤ q := hB.1 P hP
  ·
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ g.auxDef_4211 Lp * (m : ℝ) ^ (40 * c + 2) := h_step_18220
      _ ≤ wd := h_step_19687 _ (by omega)
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := h_step_38860
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ G := hR.1.fld_46
  ·
    have h_step_52864 : S ^ 30 ≤ g.auxDef_4211 Lp :=
      ((pow_le_pow_right₀ hS1 (by omega)).trans h_step_5593).trans h_step_37761
    have hj1 : g.auxDef_4211 Lp ≤ g.auxDef_4211 Lp * (m : ℝ) ^ (40 * c + 2) :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c + S ^ 30
        ≤ 2 * (g.auxDef_4211 Lp * (m : ℝ) ^ (40 * c + 2)) := by linarith
      _ ≤ m * (g.auxDef_4211 Lp * (m : ℝ) ^ (40 * c + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = g.auxDef_4211 Lp * (m : ℝ) ^ (40 * c + 3) := by ring
      _ ≤ wd := h_step_19687 _ (by omega)
      _ ≤ m * wd := le_mul_of_one_le_left (by linarith) hm1
  ·
    push_cast
    have h_step_44509 : (0 : ℝ) < (m : ℝ) ^ 38 := by positivity
    have h1 : 2 * (m : ℝ) / (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),
        show (m : ℝ) ^ 40 = (m : ℝ) ^ 38 * (m : ℝ) ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ h_step_44509.ne',
        one_mul]
      nlinarith
    have h2 : 1 / S ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      have h_step_41027 : (m : ℝ) ^ 39 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_step_19773
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      calc (1 : ℝ) * 2 ≤ m := by linarith
        _ = ((m : ℝ) ^ 38)⁻¹ * ((m : ℝ) ^ 38 * m) := by
          rw [← mul_assoc, inv_mul_cancel₀ h_step_44509.ne', one_mul]
        _ = ((m : ℝ) ^ 38)⁻¹ * (m : ℝ) ^ 39 := by ring
        _ ≤ ((m : ℝ) ^ 38)⁻¹ * S := mul_le_mul_of_nonneg_left h_step_41027 (by positivity)
    linarith

end aux_sym_9833.Field.AuxNs305
