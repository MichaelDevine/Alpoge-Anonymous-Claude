module
public import Proofs.Metric.DistNnrealFinsetLe14
public import Proofs.General.AuxLeLemmas199
public import Proofs.Measure.MeasurableMeasureExp18
public import Proofs.General.ExpLogLe24
public import Proofs.ZMod.ZmodEq2
public import Proofs.Measure.MeasureZmodLogLe14
public import Proofs.Measure.MeasurableExpNnreal2
public import Proofs.Finset.LogFinsetLe4
import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020


set_option maxHeartbeats 800000 in
theorem aux_le_lem_4564 (hH : expNnrealDef_4) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : AuxStruct14 g Lp), t.n ≤ sc.n → 0 < t.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) → ∀ k : ℕ,
    sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k → ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∃ (sc' : AuxStruct286) (L : AuxNs1641) (G₀ e₀ ε₀ κ : ℝ)
      (aux_sym_6957 : ∀ r k, w.AuxStruct96 sc'.ω (L.aux_sym_10933 k) sc'.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc'.τ ε₀)
      (aux_sym_5531 : ∀ r k, w.AuxStruct96 sc'.ω (L.M k) sc'.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc'.τ ε₀),
      L.AuxNs1035 c₁ sc' g t G₀ e₀ ε₀ ∧ L.q₀ = q₀ ∧ L.n = t.n ∧ 2 * L.b * L.n + L.b₀ = k ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (L.N : ℝ) ∧ (L.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (L.n : ℝ) * κ * sc.T ≤ 1 ∧ 40 * sc'.e * √sc'.T ≤ 1 / (2 * sc.T) ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * sc'.Y ^ sc'.n ≤ sc'.τ * (L.M 0 : ℝ) ∧
      (∀ r k (X : aux_sym_1797 → ZMod (L.aux_sym_10933 k)), AuxNs2909 X → aux_sym_2804 ((aux_sym_6957 r k).Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : aux_sym_1797 → Γ), Loc Z → H Z ≤ sc.T → ∀ r k (X : aux_sym_1797 → ZMod (L.M k)), AuxNs2909 X →
        -κ ≤ aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 Z) ((aux_sym_5531 r k).Y X)) ∧
      ∃ J' : w.AuxNs3805 sc' (L.M 0) (t.trunc L.n).aux_sym_3831, J'.Y = (aux_sym_5531 L.n 0).Y := by
  obtain ⟨cH, hF⟩ := nnreal_le_lem_34 hH
  obtain ⟨C, hC⟩ : ∃ C, C = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * C + 5 := ⟨_, rfl⟩
  obtain ⟨aH, h_step_52633⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = aH + c₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = aH + a + 25 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (C₂ + d + aH + 2 * a + C + 5) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have h_step_42354 : 200 * (C₂ + 5) ≤ c := by omega
  intro w sc g hR q₀ hq₀ Lp t aux_sym_1982 h_step_12154 h_step_3053 k aux_sym_903 h_step_9610
  obtain ⟨⟨he, h_step_37521⟩, hK, h_step_27655, h_step_49283, hlo, hΛ, h_step_50465, h_step_12496, h_step_33477⟩ := hR
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  obtain ⟨h_step_31682, h_step_9424, aux_sym_8951, aux_sym_9278⟩ := AuxNs617.aux_le_lem_5704 h_step_49552
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_45884 : 1 ≤ g.β * sc.T := by nlinarith
  have h_step_17555 : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ aux_sym_9572 hm).trans h_step_49283
  have h_step_30913 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ h_step_45884 hm
  have h_step_54713 := AuxNs617.aux_le_lem_2013 sc
  have h_step_40752 : 1 ≤ sc.Y := by linarith [h_step_54713.2]
  have h_step_29166 : (sc.n : ℝ) ≤ sc.T := AuxNs617.aux_le_lem_10431 sc
  have h_step_11867 : (t.n : ℝ) ≤ sc.T := (Nat.cast_le.2 aux_sym_1982).trans h_step_29166
  have h_step_31216 : sc.T ≤ sc.T ^ a := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_44386 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have aux_sym_1386 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have aux_sym_10464 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  obtain ⟨b, b₀, b₁, hb1, hb₁, hb₀, h_step_24395, hk, hu, h_step_4407, aux_sym_1020, h_step_1568, hsize⟩ :=
    log_le_of_exp_lem_16 C₂ q₀ (n := t.n) (n₁ := sc.n) (k := k) (T := sc.T ^ 20) (τ := g.β⁻¹) (Y := sc.Y)
      (β := g.β) aux_sym_1982 (by linarith) (hq₀.trans h_step_44386) (by positivity) (inv_le_one_of_one_le₀ h_step_10953) h_step_10953 le_rfl h_step_40752
      (by
        have h1 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := AuxNs617.aux_le_lem_5976 h_step_10953 aux_sym_4786.le (by norm_num)
        have h2 : 20 * (10 * (C₂ + 5) * (t.n + 1)) ≤ c * (sc.n + 1) := by
          have := Nat.mul_le_mul h_step_42354 (Nat.succ_le_succ aux_sym_1982)
          linarith
        refine le_trans ?_ aux_sym_903
        gcongr sc.Y ^ sc.n * ?_
        calc (g.β * sc.T ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1))
            ≤ ((g.β * sc.T) ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1)) := by gcongr
          _ = (g.β * sc.T) ^ (20 * (10 * (C₂ + 5) * (t.n + 1))) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := pow_le_pow_right₀ h_step_45884 h2)
      (by
        rw [show 2 * k * (sc.n + 2) = k * (2 * (sc.n + 2)) by ring, pow_mul]
        calc (((q₀ : ℕ) : ℝ) ^ k) ^ (2 * (sc.n + 2)) ≤ (Real.exp sc.T) ^ (2 * (sc.n + 2)) := by gcongr
          _ = Real.exp (((2 * (sc.n + 2) : ℕ) : ℝ) * sc.T) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (sc.T ^ 20) := by
            refine Real.exp_le_exp.2 ?_
            push_cast
            have h3 : 2 * ((sc.n : ℝ) + 2) ≤ 3 * sc.T := by linarith
            calc 2 * ((sc.n : ℝ) + 2) * sc.T ≤ 3 * sc.T * sc.T := mul_le_mul_of_nonneg_right h3 aux_sym_4786.le
              _ = 3 * sc.T ^ 2 := by ring
              _ ≤ sc.T ^ 20 := by nlinarith [sq_nonneg sc.T])
  obtain ⟨L, h_step_30974, h_step_47151, h_step_20864, h_step_3629, h_step_25519, h_step_48183, -⟩ := AuxNs1641.aux_lem_9289 q₀ b b₀ b₁ t.n ⌈sc.T ^ 8⌉₊ hb1 hb₁
    hb₀ h_step_24395 (fun _ : aux_sym_1797 => ()) (AuxNs325.aux_lem_10750 ())
  have hqm : ∀ m m' : ℕ, m ≤ m' → ((q₀ : ℕ) : ℝ) ^ m ≤ ((q₀ : ℕ) : ℝ) ^ m' := fun m m' h =>
    pow_le_pow_right₀ aux_sym_1386 h
  have h_step_6187 : ∀ m, b₁ ≤ m → sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((q₀ : ℕ) : ℝ) ^ m := by
    intro m hm
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ h_step_10953 (by omega)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ C₂ := by
      have h3 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le h_step_10953 (aux_sym_9572.trans h_step_44386)
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, h_step_52633]
        _ ≤ (g.β * sc.T ^ 20) ^ C₂ := pow_le_pow_right₀ h3 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ C₂ := by gcongr
      _ ≤ ((q₀ : ℕ) : ℝ) ^ b₁ := h_step_1568
      _ ≤ ((q₀ : ℕ) : ℝ) ^ m := hqm _ _ hm
  have h_step_27926 : ∀ m, m ≤ k → ((q₀ : ℕ) : ℝ) ^ m ≤ Real.exp sc.T := fun m hm => (hqm _ _ hm).trans h_step_9610
  have h_step_43230 : b₁ ≤ b₀ := by omega
  have h_step_35146 : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.aux_sym_10933 j : ℕ) : ℝ) ∧
      ((L.aux_sym_10933 j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [AuxNs1641.aux_sym_10933, Nat.cast_pow, h_step_30974, h_step_47151, h_step_20864, h_step_25519]
    refine ⟨h_step_6187 _ (by omega), h_step_27926 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j - 1) ≤ 2 * b * (t.n - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : b + 2 * b * (t.n - 1) ≤ 2 * b * t.n := by
      obtain ⟨m, hm⟩ : ∃ m, t.n = m + 1 := ⟨t.n - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring_nf
      omega
    omega
  have hM : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.M j : ℕ) : ℝ) ∧
      ((L.M j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [AuxNs1641.M, Nat.cast_pow, h_step_30974, h_step_47151, h_step_20864, h_step_25519]
    refine ⟨h_step_6187 _ (by omega), h_step_27926 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j) ≤ 2 * b * t.n := Nat.mul_le_mul_left _ (by omega)
    omega
  have aux_sym_7333 : ((L.M 0 : ℕ) : ℝ) = ((q₀ : ℕ) : ℝ) ^ k := by
    simp only [AuxNs1641.M, Nat.cast_pow, h_step_30974, h_step_47151, h_step_20864, h_step_25519, Nat.sub_zero, hk]
  have h_step_26646 : sc.T ^ 5 ≤ sc.T ^ a := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have hn1 : (t.n : ℝ) + 1 ≤ 2 * sc.T := by linarith
  have h_step_33907 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
  have h_step_24901 : 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * ((L.M 0 : ℕ) : ℝ) := by
    rw [aux_sym_7333, ← div_eq_inv_mul, le_div_iff₀ h_step_45916]
    have h1 : 10 * g.β ≤ g.β * sc.T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) h_step_45916.le
    have h2 : c * (sc.n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) := by gcongr
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) := by gcongr; exact le_self_pow₀ h_step_45884 h2
      _ ≤ ((q₀ : ℕ) : ℝ) ^ k := aux_sym_903
  have h_step_831 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := AuxNs617.aux_le_lem_5976 h_step_10953 aux_sym_4786.le (by omega)
  have h_step_5332 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le h_step_10953 (aux_sym_9572.trans h_step_31216)
  have h_step_325 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ (g.β * sc.T) ^ (aH + a) := by
    calc (g.β * sc.T ^ a) ^ (cH + 1) ≤ ((g.β * sc.T) ^ a) ^ (cH + 1) := by gcongr
      _ = (g.β * sc.T) ^ (aH + a) := by rw [← pow_mul, h_step_52633]; ring_nf
  have h_step_34199 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + 2 * a) := by
    have h1 := h_step_325
    have h2 : sc.T ^ a ≤ (g.β * sc.T) ^ a := by
      gcongr; exact le_mul_of_one_le_left aux_sym_4786.le h_step_10953
    calc (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + a) * (g.β * sc.T) ^ a := by
          gcongr
      _ = (g.β * sc.T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  have h_step_25570 : sc.T ≤ (g.β * sc.T ^ a) ^ (cH + 1) :=
    (h_step_31216.trans (le_mul_of_one_le_left (by positivity) h_step_10953)).trans (le_self_pow₀ h_step_5332 (by omega))
  have h_step_37542 : (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ aux_sym_4786 h_step_31216
  have h_step_23131 : g.β⁻¹ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (h_step_17555 _ (by omega))
  have h_step_41589 : ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a) ^ 20 ≤ ((g.β * sc.T) ^ (aH + 2 * a)) ^ 20 := by
          gcongr
      _ = (g.β * sc.T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ c := h_step_30913 _ (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let aux_sym_7801 : AuxStruct286 := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.aux_sym_7862, sc.aux_sym_1418, sc.log_fld_46, sc.aux_sym_5686, h_step_25570, by positivity, h_step_37542, by positivity, h_step_23131, h_step_41589⟩
  have h_step_25568 : 0 < sc.T ^ 20 := by positivity
  have h_step_45494 : sc.T ^ 20 ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_1159 : sc.T ^ 20 ≤ max sc.G ((g.β * sc.T) ^ d) := by
    refine le_max_of_le_right ?_
    calc sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by gcongr; exact le_mul_of_one_le_left aux_sym_4786.le h_step_10953
      _ ≤ (g.β * sc.T) ^ d := pow_le_pow_right₀ h_step_45884 (by omega)
  have h_step_28225 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / sc.T ^ 20 := by
    rw [one_div]; exact inv_anti₀ h_step_25568 h_step_45494
  have h_step_41989 : g.β⁻¹ ≤ ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 := by
    have h : ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 = (sc.T ^ (4 * (20 * C + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (h_step_17555 _ (by omega))
  have hee : sc.e ≤ (sc.T ^ (20 * C))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h_step_25941 : (max sc.G ((g.β * sc.T) ^ d) / (sc.T ^ (20 * C))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ d) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : sc.T ^ (20 * C) ≤ (g.β * sc.T) ^ (20 * C) := by gcongr; exact le_mul_of_one_le_left aux_sym_4786.le h_step_10953
      calc ((g.β * sc.T) ^ d * sc.T ^ (20 * C)) ^ 20 ≤ ((g.β * sc.T) ^ d * (g.β * sc.T) ^ (20 * C)) ^ 20 := by
            gcongr
        _ = (g.β * sc.T) ^ (20 * (d + 20 * C)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c := h_step_30913 _ (by omega)
        _ ≤ sc.ω.Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ sc.fld_1990
      have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_step_41509 sc.aux_sym_1729 hee) 20
  let sc' : AuxStruct286 := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * C))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ d), sc.lo,
    sc.Y, sc.aux_sym_7862, sc.aux_sym_1418, sc.log_fld_46.trans h_step_44386, sc.aux_sym_5686.trans h_step_44386, h_step_1159, by positivity, h_step_28225, by positivity,
    h_step_41989, h_step_25941⟩
  have h_step_12175 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← h_step_52633]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_36235 : aux_sym_4585 cH aux_sym_7801 g (sc.T ^ a) := by
    have h_step_66 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, h_step_52633]
        _ ≤ (g.β * sc.T) ^ c := h_step_30913 _ (by omega)
    exact ⟨hK.trans h_step_31216, h_step_27655.trans h_step_31216, h_step_12175.trans h_step_49283, h_step_66.trans hlo, h_step_66.trans hΛ, h_step_50465,
      AuxNs617.aux_lem_20532 h_step_12496 (inv_anti₀ (by positivity) h_step_12175), h_step_33477⟩
  have aux_sym_5952 : ∀ (q : ℕ) [NeZero q] (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.AuxNs3805 aux_sym_7801 q (t.trunc r).aux_sym_3831) := by
    intro q _ r h1 h2
    refine hF w aux_sym_7801 g (sc.T ^ a) h_step_31216 le_rfl h_step_36235 (pow_le_pow_right₀ h_step_5332 (by omega))
      (inv_anti₀ (by positivity) (h_step_12175.trans h_step_49283)) le_rfl _ q ?_ (AuxNs38.aux_lem_25197 _)
      (AuxNs38.aux_le_lem_2961 _) h1 h2
    refine AuxNs38.aux_lem_32991 _ fun i => ?_
    show min (t.aux_sym_8806 i) r - min (t.aux_sym_8806 (i + Lp)) r ≤ sc.n
    have h3 := t.anti (Nat.zero_le i)
    have h4 : t.aux_sym_8806 0 = t.n := rfl
    omega
  let aux_sym_6957 : ∀ r j, w.AuxStruct96 sc'.ω (L.aux_sym_10933 j) sc'.n (t.trunc r).aux_sym_3831 ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (aux_sym_5952 (L.aux_sym_10933 j) r (h_step_35146 j).1 (h_step_35146 j).2)).toAuxStruct96
  let aux_sym_5531 : ∀ r j, w.AuxStruct96 sc'.ω (L.M j) sc'.n (t.trunc r).aux_sym_3831 ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (aux_sym_5952 (L.M j) r (hM j).1 (hM j).2)).toAuxStruct96
  have h_step_43943 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ d) :=
    le_max_of_le_right (h_step_325.trans (pow_le_pow_right₀ h_step_45884 (by omega)))
  have h_step_12484 : L.AuxNs1035 c₁ sc' g t ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ := by
    have h_step_15303 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
    have h_step_5127 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
            gcongr; exact AuxNs617.aux_le_lem_5976 h_step_10953 aux_sym_4786.le (by norm_num)
        _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
        _ ≤ (g.β * sc.T) ^ c := h_step_30913 _ (by omega)
    have h_step_25931 : 1 ≤ sc.T ^ 20 := aux_sym_9572.trans h_step_44386
    refine
      { aux_sym_7415 := ⟨⟨?_, le_rfl⟩, hK.trans h_step_44386, h_step_27655.trans h_step_44386, h_step_15303.trans h_step_49283, h_step_5127.trans hlo, h_step_5127.trans hΛ,
          h_step_50465, AuxNs617.aux_lem_20532 h_step_12496 (inv_anti₀ (by positivity) h_step_15303), h_step_33477⟩
        fld_2985 := by rw [h_step_30974]; exact hq₀.trans h_step_44386
        n_eq := h_step_25519.symm
        aux_sym_9024 := by rw [h_step_25519]; exact aux_sym_1982
        card_le := by show (L.n : ℝ) + 2 ≤ sc.T ^ 20; rw [h_step_25519]; linarith
        aux_sym_6851 := by
          show Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T ^ 20)
          rw [h_step_30974]
          refine h_step_3053.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have := one_div_le_one_div_of_le aux_sym_4786 h_step_44386
          linarith
        fld_2973 := by
          show (sc.T ^ 20) ^ c₁ ≤ (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ)
          rw [Nat.cast_pow, h_step_30974, h_step_47151]
          exact (pow_le_pow_right₀ h_step_25931 (by omega)).trans hu
        fld_1346 := by
          show 8 * ((L.n : ℝ) + 1) / (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ) ≤ g.β⁻¹
          rw [Nat.cast_pow, h_step_30974, h_step_47151, h_step_25519]
          exact h_step_4407
        aux_sym_1041 := by
          intro P hP
          show 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ g.β⁻¹ / 8
          rw [h_step_30974, h_step_3629, h_step_25519, div_le_iff₀ (by positivity)]
          have h_step_43370 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
            pow_le_pow_left₀ (by positivity) (sc.aux_sym_7862 P hP).2 _
          have h1 : 4 * ((t.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n ≤ 4 * ((t.n : ℝ) + 1) * sc.Y ^ sc.n :=
            mul_le_mul_of_nonneg_left h_step_43370 (by positivity)
          linarith
        aux_sym_7128 := by
          show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
          rw [h_step_30974, h_step_3629]
          refine le_trans ?_ h_step_1568
          gcongr
          · exact one_le_mul_of_one_le_of_one_le h_step_10953 h_step_25931
          · omega
        size_le := by
          show ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T ^ 20
          rw [h_step_25519, h_step_47151, h_step_20864, h_step_3629, h_step_30974]
          exact hsize
        fld_2091 := by positivity
        share := by
          show ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ + (sc.T ^ (20 * C))⁻¹ / 2 ≤ 1 / 10
          rw [h_step_25519]
          have h1 : ((t.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ 1 / 20 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            linarith
          have h2 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / 10 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) (by linarith)
          linarith
        fld_2645 := by
          show 60 * ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹
          rw [h_step_25519, ha, pow_add, mul_inv]
          have h1 : 60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            linarith
          calc 60 * ((t.n : ℝ) + 1) * ((sc.T ^ (20 * C))⁻¹ * (sc.T ^ 5)⁻¹)
              = (sc.T ^ (20 * C))⁻¹ * (60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹) := by ring
            _ ≤ (sc.T ^ (20 * C))⁻¹ * 1 := by gcongr
            _ = (sc.T ^ (20 * C))⁻¹ := mul_one _
        fld_5 := one_le_pow₀ h_step_5332
        log_fld_12 := by
          show Real.log ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ≤ sc.T ^ 20
          rw [div_inv_eq_mul]
          have h1 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ sc.Y :=
            h_step_34199.trans ((h_step_30913 _ (by omega)).trans (hlo.trans h_step_54713.1))
          have h2 := Real.log_le_log (by positivity) h1
          have h3 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_step_40752
          have h4 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
          have h5 : Real.log sc.Y ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_left h3 h4
          linarith [sc.log_fld_46]
        fld_440 := by
          show 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1) ≤
            max sc.G ((g.β * sc.T) ^ d)
          rw [h_step_25519]
          refine le_max_of_le_right ?_
          have h1 : 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 ≤ sc.T ^ 5 := by
            have h2 : ((t.n : ℝ) + 1) ^ 2 ≤ 4 * sc.T ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hn1 2
              linarith [show (2 * sc.T) ^ 2 = 4 * sc.T ^ 2 by ring]
            have h3 : 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 5 := by
              have h4 : 10 ^ 6 ≤ sc.T ^ 3 := by
                calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
                  _ ≤ sc.T ^ 3 := by gcongr
              calc 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr; linarith
                _ = sc.T ^ 5 := by ring
            linarith
          have h5 : sc.T ^ 5 * sc.T ^ 20 ≤ (g.β * sc.T) ^ 25 := by
            rw [← pow_add]; gcongr; exact le_mul_of_one_le_left aux_sym_4786.le h_step_10953
          calc 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1)
              ≤ sc.T ^ 5 * sc.T ^ 20 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ ≤ (g.β * sc.T) ^ 25 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ = (g.β * sc.T) ^ d := by rw [← pow_add, hd]; ring_nf }
    show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
  have h_step_44833 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ aux_sym_9572
  have hsq : √(sc.T ^ 20) = sc.T ^ 10 := by
    rw [show sc.T ^ 20 = (sc.T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  refine ⟨sc', L, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, aux_sym_6957, aux_sym_5531,
    h_step_12484, h_step_30974, h_step_25519, by rw [h_step_47151, h_step_25519, h_step_20864]; exact hk, rfl, ?_, ?_, h_step_17555 20 (by omega), ?_, by positivity, ?_, ?_,
    rfl, rfl, rfl, rfl, h_step_44386, hee, le_max_left _ _, h_step_37521, h_step_24901, ?_, ?_, ?_⟩
  · rw [h_step_48183]; exact Nat.le_ceil _
  · rw [h_step_48183]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    linarith
  · show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ 2)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
  · rw [h_step_25519]
    have h1 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ sc.T ^ a := by
      have h2 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ 1600 * sc.T * sc.T ^ 2 := by gcongr
      have h3 : 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 5 := by
        have h4 := h_step_9424
        calc 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr
          _ = sc.T ^ 5 := by ring
      linarith
    calc 16 * (t.n : ℝ) * (100 * (sc.T ^ a)⁻¹ * sc.T) * sc.T = (1600 * (t.n : ℝ) * sc.T ^ 2) * (sc.T ^ a)⁻¹ := by
          ring
      _ ≤ sc.T ^ a * (sc.T ^ a)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · show 40 * (sc.T ^ (20 * C))⁻¹ * √(sc.T ^ 20) ≤ 1 / (2 * sc.T)
    rw [hsq, le_div_iff₀ (by positivity)]
    have h1 : 80 * sc.T ^ 11 ≤ sc.T ^ (20 * C) := by
      calc 80 * sc.T ^ 11 ≤ sc.T * sc.T ^ 11 := by gcongr; linarith
        _ = sc.T ^ 12 := by ring
        _ ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    calc 40 * (sc.T ^ (20 * C))⁻¹ * sc.T ^ 10 * (2 * sc.T) = (80 * sc.T ^ 11) * (sc.T ^ (20 * C))⁻¹ := by ring
      _ ≤ sc.T ^ (20 * C) * (sc.T ^ (20 * C))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · intro r j X hX
    exact AuxNs1686.AuxNs3805.aux_sym_9458 w _ hX
  · intro Γ Z aux_sym_5944 hH r j X hX
    rw [aux_sym_876]
    exact AuxNs1686.AuxNs3805.aux_le_lem_8864 w (Classical.choice (aux_sym_5952 (L.M j) r (hM j).1 (hM j).2)) hX aux_sym_5944 hH
  · exact AuxNs1686.AuxNs3805.aux_decl_337 w (sc' := sc')
      (Classical.choice (aux_sym_5952 (L.M 0) L.n (hM 0).1 (hM 0).2)) rfl rfl rfl rfl h_step_44386 h_step_33907 h_step_43943 le_rfl h_step_24901

end aux_sym_9833
