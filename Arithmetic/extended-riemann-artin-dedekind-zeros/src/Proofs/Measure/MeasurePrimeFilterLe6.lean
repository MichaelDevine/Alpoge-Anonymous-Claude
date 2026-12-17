module

public import Proofs.Measure.MeasureZmodFilter17
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Measure.MeasureZmodPrimeNeZero
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_le_lem_2505 {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem prime_exp_le_of_log_lem {T η ε : ℝ} {kl aux_sym_2565 : ℕ} (hT : 100 ≤ T) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 10)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / η⌉₊) (aux_sym_8910 : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ∃ q₀ : ℕ, q₀.Prime ∧ (q₀ : ℝ) ≤ 10 / ε ∧ Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ q₀ * (1 - 1 / T) := by
  have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have aux_sym_3785 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have h_step_21194 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg aux_sym_3785
  have h1 : (aux_sym_2565 : ℝ) * η < Real.log 2 + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg h_step_11388 hη.le)
    rw [← h_step_22961] at hc
    calc (aux_sym_2565 : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log 2 + η := by field_simp
  have h2 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg h_step_21194 hη.le)
    rw [← aux_sym_8910] at hc
    calc (kl : ℝ) * η < (Real.log ε⁻¹ / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log ε⁻¹ + η := by field_simp
  have hsum : ((kl + aux_sym_2565 : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
    push_cast
    linarith
  have h_step_19585 : Real.exp (2 * η) ≤ 1.24 := by
    have hx : |2 * η| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h := Real.abs_exp_sub_one_sub_id_le hx
    rw [abs_le] at h
    nlinarith
  have hE : Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := by
    calc Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 2 * η) :=
          Real.exp_le_exp.2 hsum.le
      _ = ε⁻¹ * 2 * Real.exp (2 * η) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * 1.24 := by gcongr
  have hn₀ : ⌈3 / ε⌉₊ ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 / ε⌉₊ hn₀
  have hp3 : 3 / ε ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have h_step_25951 : (p : ℝ) ≤ 10 / ε := by
    have hp2 : (p : ℝ) ≤ 2 * (⌈3 / ε⌉₊ : ℕ) := by exact_mod_cast hle
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 3 / ε)
    have h_step_31637 : 40 ≤ 4 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have h_step_42554 : (10 : ℝ) / ε = 2 * (3 / ε) + 4 / ε := by ring
    linarith
  refine ⟨p, hp, h_step_25951, ?_⟩
  have hT' : (0.99 : ℝ) ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_step_28972 := inv_pos.2 hε
  calc Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := hE
    _ ≤ 3 / ε * 0.99 := by
        rw [div_eq_mul_inv]
        nlinarith
    _ ≤ p * (1 - 1 / T) := mul_le_mul hp3 hT' (by norm_num) (by positivity)

theorem aux_le_lem_4306 {c c' : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (hR : AuxNs1240 c sc g) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    (hc : c' ≤ c) : AuxNs1240 c' sc g ∧ (g.β * sc.T) ^ c' ≤ sc.G := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  obtain ⟨⟨he, hτ⟩, hW⟩ := hR
  obtain ⟨-, -, h_step_54648, -, -, -, -, -⟩ := id hW
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_54648
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  refine ⟨⟨⟨he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hc)), hτ⟩, aux_sym_4585.aux_lem_21635 hW aux_sym_9572 hc⟩,
    (pow_le_pow_right₀ h_step_45884 hc).trans hG⟩

theorem log_nnreal_ne_zero_lem_11 (hH : aux_sym_9833.expNnrealDef_4) : ∃ aux_sym_6769 : ℕ, ∀ c : ℕ, aux_sym_6769 ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (ε : ℝ) (i₀ kl aux_sym_2565 m : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → 10 / ε ≤ sc.T → kl ≤ i₀ → i₀ + aux_sym_2565 ≤ g.K →
      aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊ → kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ a : ℕ → ℝ → ℝ≥0, aux_sym_9833.AuxNs5949 m a → g.AuxNs4445 a → (∀ j μ, a j μ ≤ 1) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), μ ∈ g.aux_sym_2084 i) →
      ∃ ζ : ZmodDistLogStruct2 w sc q a, aux_sym_7357.ZmodNnrealStruct ζ := by
  obtain ⟨aux_sym_6769, hC⟩ := aux_sym_10207.AuxNs204.prime_exp_ne_zero_lem hH
  refine ⟨aux_sym_6769, fun c hc w sc g hR hG ε i₀ kl aux_sym_2565 m hε hε' hη h_step_34547 h_step_37625 hK h_step_22961 aux_sym_8910 hm q _ hq hlq a ha aux_sym_4153 h_step_23016 h_step_3053 =>
    ?_⟩
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  obtain ⟨hR', hG'⟩ := aux_le_lem_4306 hR hG hc
  obtain ⟨q₀, hq₀, h_step_3038, aux_sym_4200⟩ := prime_exp_le_of_log_lem sc.aux_sym_5686 g.fld_2681 hη hε hε' h_step_22961 aux_sym_8910
  have hLK : i₀ - kl + (kl + aux_sym_2565) = i₀ + aux_sym_2565 := by omega
  refine hC w sc g hR' hG' q₀ hq₀ (h_step_3038.trans h_step_34547) (i₀ - kl) (kl + aux_sym_2565) (by omega) aux_sym_4200 a m hm ha h_step_23016 aux_sym_4153
    (by rw [hLK]; exact h_step_3053) q ?_ hlq
  calc (q₀ : ℝ) ^ m * sc.T ^ aux_sym_6769 ≤ (10 / ε) ^ m * sc.T ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_3038 m) (pow_le_pow_right₀ aux_sym_9572 hc) (by positivity)
          (by positivity)
    _ ≤ q := hq

theorem exp_log_le_lem (hH : aux_sym_9833.expNnrealDef_4) (a : ℕ) : ∃ cF : ℕ, ∀ c : ℕ, cF ≤ c →
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) →
    ∀ m : ℕ, m ≤ sc.n → ∀ b : ℕ → ℝ → ℝ≥0, aux_sym_9833.AuxNs5949 m b → g.AuxNs4445 b → (∀ j μ, b j μ ≤ 1) →
    ∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.AuxNs3805 sc Q b) := by
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 hH a
  refine ⟨cF, fun c hc w sc g hW hG he hτ aux_sym_903 m hm b hb h_step_23016 hb1 Q _ h_step_18382 h_step_6071 => ?_⟩
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  obtain ⟨-, -, h_step_54648, -, -, -, -, -⟩ := id hW
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_54648
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have hW' : aux_sym_4585 cF sc g sc.T := aux_sym_4585.aux_lem_21635 hW aux_sym_9572 hc
  have hG' : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_step_45884 hc).trans hG
  obtain ⟨aux_sym_989, h_step_12549, h_step_13710, aux_sym_9715⟩ := id hb
  have h_step_45718 : aux_sym_9833.AuxNs5949 sc.n b := ⟨aux_sym_989, h_step_12549, h_step_13710, fun j hj => aux_sym_9715 j (hm.trans hj)⟩
  have h_step_17208 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.aux_sym_7862 P hP).2
  have h_step_9610 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 hc) (pow_nonneg hY _)
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := aux_sym_903
      _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.2 h_step_18382
      _ = Q := Real.exp_log h_step_17208
  have h_step_6634 : Real.log Q ≤ sc.T := by
    refine h_step_6071.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc g hW' hG' he hτ b Q h_step_45718 h_step_23016 hb1 h_step_9610 h_step_6634

def AuxNs2680 (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (i₀ kl aux_sym_2565 m q : ℕ) [NeZero q] : Prop :=
  ∀ a : ℕ → ℝ → ℝ≥0, aux_sym_9833.AuxNs5949 m a → g.AuxNs4445 a → (∀ j μ, a j μ ≤ 1) →
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), μ ∈ g.aux_sym_2084 i) →
    (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.AuxNs3805 sc Q a)) ∧ ∃ ζ : ZmodDistLogStruct2 w sc q a, aux_sym_7357.ZmodNnrealStruct ζ

theorem log_le_lem_403 (hH : aux_sym_9833.expNnrealDef_4) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g → aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ ce)⁻¹ → aux_sym_7357.auxDef_12108 sc →
    ∀ (Θ ε : ℝ) (i₀ kl aux_sym_2565 m : ℕ), 100 ≤ Θ → Θ ^ c ≤ sc.T → sc.n * Real.log sc.Y ≤ Θ → 0 < ε → ε ≤ 1 / 10 →
      ε⁻¹ ≤ Θ → g.η ≤ 1 / 10 → kl ≤ i₀ → i₀ + aux_sym_2565 ≤ g.K → aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 → AuxNs2680 w sc g i₀ kl aux_sym_2565 m q := by
  obtain ⟨aux_sym_6769, hC⟩ := log_nnreal_ne_zero_lem_11 hH
  refine ⟨aux_sym_6769, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := exp_log_le_lem hH ce
  refine ⟨max (max aux_sym_6769 cF) 4000, fun c hc w sc g hR hW hG he h_step_50137 Θ ε i₀ kl aux_sym_2565 m hΘ aux_sym_7601 h_step_55190 hε hε' h_step_49939 hη h_step_37625 hK
    h_step_22961 aux_sym_8910 hm q _ hq hlq => ?_⟩
  intro b hb h_step_23016 hb1 h_step_3053
  have h_step_43568 : aux_sym_6769 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_step_8279 : 4000 ≤ c := le_trans (le_max_right _ _) hc
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  obtain ⟨-, -, h_step_54648, hlo, -, -, -, -⟩ := id hW
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_54648
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have h_step_40926 : sc.lo ≤ sc.Y := ((sc.aux_sym_7862 P hP).1).trans (sc.aux_sym_7862 P hP).2
  have h_step_40752 : 1 ≤ sc.Y := ((one_le_pow₀ h_step_45884).trans hlo).trans h_step_40926
  have h_step_33655 : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.aux_sym_1418
  have h_step_8675 : Θ ^ 2 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := aux_le_lem_2505 (j := 2) (r := 2000) (by linarith : (1 : ℝ) ≤ Θ) aux_sym_7601 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_step_29079 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (Real.log (sc.Y ^ sc.n)) := (Real.exp_log (pow_pos h_step_33655 _)).symm
      _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_step_55190
  have aux_sym_903 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := by
    have h1 : (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n := (hlo.trans h_step_40926).trans (le_self_pow₀ h_step_40752 (by omega))
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp Θ * Real.exp Θ :=
          mul_le_mul h_step_29079 (h1.trans h_step_29079) (by positivity) (by positivity)
      _ = Real.exp (2 * Θ) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
  have h_step_34547 : 10 / ε ≤ sc.T := by
    have h1 : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]
      linarith
    have h2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    nlinarith
  have aux_sym_1388 : (g.β * sc.T) ^ aux_sym_6769 ≤ sc.G := (pow_le_pow_right₀ h_step_45884 h_step_43568).trans hG
  have h_step_4248 : (10 / ε) ^ m * sc.T ^ aux_sym_6769 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 h_step_43568) (by positivity)) hq
  exact ⟨hF c hcF w sc g hW hG he hR.1.2 aux_sym_903 m hm b hb h_step_23016 hb1,
    hC aux_sym_6769 le_rfl w sc g hR aux_sym_1388 ε i₀ kl aux_sym_2565 m hε hε' hη h_step_34547 h_step_37625 hK h_step_22961 aux_sym_8910 hm q h_step_4248 hlq b hb h_step_23016 hb1 h_step_3053⟩

end aux_sym_10207.AuxNs77.AuxNs909
