module
public import Proofs.Galois.GaloisNumberFieldFinrankDefs2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs686
open aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_log_le_lem_85 {w : AuxNs1686 L} {c c' aux_sym_9789 cH m : ℕ} {q₀ : Nat.Primes} (P : ExpLogFinsetStruct w c c' aux_sym_9789 cH m q₀)
    (hc : 1 ≤ c) :
    1 ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧
      ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧ Real.log (((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ ∧
      ((q₀ : ℕ) : ℝ) ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ Real.exp (P.Lp * P.g.η) ≤ ((q₀ : ℕ) : ℝ) ∧
      (P.Lp : ℝ) * P.g.η ≤ P.ℓ ∧
      Real.exp (P.g.K * P.g.η) ≤ Real.exp (P.Lp * P.g.η) * Real.exp (P.Lp * P.g.η) ∧
      Real.exp (P.g.K * P.g.η) ≤ P.sc.T ∧ 4 * Real.log (m : ℝ) ≤ P.ℓ ∧ (m : ℝ) ≤ P.sc.T ∧
      (∀ n ≤ 2 * m, P.aux_sym_3147 n ≤ P.aux_sym_9753) ∧ 1 ≤ P.aux_sym_9753 ∧
      (Fintype.card w.D : ℝ) * Real.log (P.aux_sym_9753 : ℝ) ≤ P.sc.T ∧ 0 < P.N₀ ∧ P.N₀ ≤ P.aux_sym_9753 ∧
      Real.log (P.N₀ : ℝ) ≤ m * P.ℓ ^ 2 ∧ P.g.η * m ≤ 1 ∧ (P.g.K : ℝ) * P.g.η ≤ 2 * P.ℓ ∧
      (Fintype.card w.D : ℝ) * (m * P.ℓ ^ 2) ≤ m * P.ℓ ^ 3 ∧ Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * P.ℓ ∧
      0 ≤ w.aux_sym_9065 ∧ 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * P.ℓ / m := by
  have aux_sym_3668 : (2 : ℝ) ≤ m := P.fld_2106.trans P.fld_2246
  have hm0 : (0 : ℝ) < m := by linarith only [aux_sym_3668]
  have hη := P.g.fld_2681
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have aux_sym_1386 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_step_6812 : (0 : ℝ) ≤ P.ℓ := by linarith [P.fld_2106]
  have h_step_21006 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  set ℓ := P.ℓ with hℓ
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with h_step_714
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with aux_sym_5944
  have aux_sym_4786 : 100 ≤ T := P.sc.aux_sym_5686
  have hqm : (q₀ : ℝ) ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith only [aux_sym_3668])
  have h_step_43684 : (q₀ : ℝ) ≤ Z := hqm.trans (le_self_pow₀ (by linarith) (by norm_num))
  have aux_sym_1266 : 1 ≤ Z := aux_sym_1386.trans h_step_43684
  have h_step_13062 : (4 * Z) ^ Fintype.card w.D ≤ T := P.card_fld_3
  have h_step_21250 : 4 * Z ≤ T := (le_self_pow₀ (by linarith) h_step_21006.ne').trans h_step_13062
  have hZT : Z ≤ T := by linarith only [h_step_21250, aux_sym_1266]
  have h_step_8625 : Real.log T ≤ ℓ := P.aux_sym_4668
  have h_step_55398 : Real.log Z ≤ ℓ := (Real.log_le_log (by linarith) hZT).trans h_step_8625
  have h_step_7381 : vr ≤ (q₀ : ℝ) := by
    have h := P.exp_fld_15
    have : (q₀ : ℝ) * (1 - 1 / T) ≤ q₀ := by
      have : 0 ≤ 1 / T := by positivity
      nlinarith only [this, aux_sym_1386]
    linarith only [h, this]
  have h_step_12244 : (P.Lp : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.Lp : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) (h_step_7381.trans (h_step_43684.trans hZT))).trans h_step_8625
  have h_step_42748 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [h_step_714, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.aux_sym_8480
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have h_step_31781 : (q₀ : ℝ) * q₀ ≤ Z := by
    have : (q₀ : ℝ) * q₀ ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) * ((q₀ : ℝ) * (m : ℝ) ^ 2) :=
      mul_le_mul hqm hqm (by linarith) (by linarith)
    rw [aux_sym_5944, sq]; exact this
  have h_step_2236 : Real.exp (P.g.K * P.g.η) ≤ T := by
    have : vr * vr ≤ (q₀ : ℝ) * q₀ := mul_le_mul h_step_7381 h_step_7381 (by positivity) (by linarith)
    linarith only [h_step_42748, this, h_step_31781, hZT]
  have h_step_49947 : (m : ℝ) ^ 4 ≤ Z := by
    have e : (m : ℝ) ^ 2 ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) aux_sym_1386
    have : (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 := by ring
    rw [this, aux_sym_5944]; exact pow_le_pow_left₀ (by positivity) e 2
  have h_step_12318 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have := (Real.log_le_log (by positivity) h_step_49947).trans h_step_55398
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h_step_25893 : (m : ℝ) ≤ T := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith only [this, h_step_49947, hZT]
  have h_step_22645 : ∀ n ≤ 2 * m, P.aux_sym_3147 n ≤ P.aux_sym_9753 := by
    intro n hn
    rw [P.fld_713, P.fld_1219, P.fld_1219]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (P.aux_sym_3812 n hn)))
  have h_step_54082 : 1 ≤ P.aux_sym_9753 := by rw [P.fld_713]; exact P.fld_1226 _
  have h_step_6526 : (Fintype.card w.D : ℝ) * Real.log (P.aux_sym_9753 : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_left P.log_fld_24 (by positivity)).trans P.card_fld
  have h_step_12943 : 0 < P.N₀ := by rw [P.fld_74]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_step_12943
  have h_step_18214 : P.N₀ ≤ P.aux_sym_9753 := by
    have h := P.fld_1226 (2 * m)
    rw [P.fld_713, P.fld_1219]; rw [P.fld_1219] at h
    exact Nat.le_of_dvd h ⟨w.m0 * 2 ^ P.e (2 * m) * P.v₁, by ring⟩
  have h_step_8977 : Real.log (P.N₀ : ℝ) ≤ m * ℓ ^ 2 :=
    (Real.log_le_log (by linarith only [hN1]) (by exact_mod_cast h_step_18214)).trans P.log_fld_24
  have h_step_29504 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.fld_373 hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have h_step_27655 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.aux_sym_8480
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, h_step_12244]
  have h_step_9658 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ m * ℓ ^ 3 := by
    have hdl : (Fintype.card w.D : ℝ) ≤ ℓ := w.fld_2853.aux_sym_2988.trans P.aux_sym_5715
    calc (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ ℓ * (m * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hdl (by positivity)
      _ = m * ℓ ^ 3 := by ring
  have hlq : Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * ℓ := by
    have := (Real.log_le_log (by linarith only [aux_sym_1386]) P.fld_2985).trans h_step_8625
    linarith only [this, h_step_6812]
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := by have := w.fld_2853.hundred; linarith only [this]
  have hY : 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [h_step_12318, P.fld_2106]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 64 * c)
    nlinarith only [this, hc1, h_step_6812]
  exact ⟨aux_sym_1266, h_step_21250, hZT, h_step_55398, h_step_43684, h_step_7381, h_step_12244, h_step_42748, h_step_2236, h_step_12318, h_step_25893, h_step_22645, h_step_54082, h_step_6526, h_step_12943, h_step_18214, h_step_8977,
    h_step_29504, h_step_27655, h_step_9658, hlq, h_step_35407, hY⟩

theorem log_card_le_lem_56 {w : AuxNs1686 L} {c c' aux_sym_9789 cH m : ℕ} {q₀ : Nat.Primes} (P : ExpLogFinsetStruct w c c' aux_sym_9789 cH m q₀)
    (hc : 1 ≤ c) :
    (∀ n ≤ 2 * m, P.aux_sym_9753 = P.aux_sym_3147 n * 2 ^ (P.e (2 * m) - P.e n)) ∧
      (∀ n ≤ 2 * m, Real.log (P.aux_sym_3147 n : ℝ) ≤ Real.log (P.N₀ : ℝ) +
        ((n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) / (Fintype.card w.D : ℝ) + (2 * (aux_sym_9789 : ℝ) + 3) * P.ℓ) ∧
      (∀ n ≤ 2 * m, 0 ≤ Real.log (P.aux_sym_3147 n : ℝ) ∧ Real.log (P.aux_sym_3147 n : ℝ) ≤ Real.log (P.aux_sym_9753 : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_22645, -, -, h_step_12943, -⟩ := exp_log_le_lem_85 P hc
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ⟨Real.log_nonneg (by exact_mod_cast P.fld_1226 n),
    Real.log_le_log (by exact_mod_cast P.fld_1226 n) (by exact_mod_cast h_step_22645 n hn)⟩⟩
  · rw [P.fld_713, P.fld_1219, P.fld_1219]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (P.aux_sym_3812 _ hn)
    rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
  · have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_step_12943
    have h := P.fld_1226 n
    rw [P.fld_1219] at h
    have h_step_54061 : 0 < w.m0 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have h_step_52591 : 0 < P.v₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have h_step_51421 : 0 < (w.m0 : ℝ) * 2 ^ P.e n * P.v₁ :=
      mul_pos (mul_pos (by exact_mod_cast h_step_54061) (by positivity)) (by exact_mod_cast h_step_52591)
    rw [P.fld_1219]; push_cast
    rw [show (w.m0 : ℝ) * P.N₀ * 2 ^ P.e n * P.v₁ = P.N₀ * (w.m0 * 2 ^ P.e n * P.v₁) by ring,
      Real.log_mul (ne_of_gt (by linarith only [hN1])) h_step_51421.ne']
    have := P.fld_578 _ hn
    linarith only [this]

end aux_sym_9833.Field.AuxNs305.AuxNs686
