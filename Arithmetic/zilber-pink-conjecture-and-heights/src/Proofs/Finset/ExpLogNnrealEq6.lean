module
public import Proofs.Measure.MeasurableMeasureZmod67
import Proofs.Measure.MeasurableMeasureIntegrableMem9
import Proofs.Measure.MeasureZmodDistDefs4
import Proofs.Finset.LogFinsetCardNonempty2
import Proofs.Measure.MeasurableMeasureExp18
import Proofs.ZMod.ZmodExpLogLe5
import Proofs.Measure.MeasureZmodDistLe71
import Proofs.Measure.MeasurableMeasureIntegrable163
import Proofs.Measure.MeasureZmodLogLe14
import Proofs.Measure.MeasureZmodDistLe77
import Proofs.Measure.MeasureZmodDist65
import Proofs.Metric.DistNnrealLe12
import Proofs.Measure.MeasurableExpNnreal2
import Proofs.Finset.NnrealFinsetEq5
import Proofs.ZMod.ZmodLogCardLe2
import Proofs.Metric.DistNnrealLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem finset_eq_lem_139 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u : Fin 2 → X) :
    aux_sym_4518 Finset.univ u = u 0 ⊞₂ u 1 := by
  unfold aux_sym_4518
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (show (Finset.univ : Finset (Fin 2)).toList.length = 2 by simp)
  have hnd : (Finset.univ : Finset (Fin 2)).toList.Nodup := Finset.nodup_toList _
  rw [hab] at hnd ⊢
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, aux_sym_4274]
  have aux_sym_8036 : a ≠ b := by simpa using hnd
  fin_cases a <;> fin_cases b <;> simp_all [aux_sym_7494]

theorem AuxNs1686.AuxNs3805.eq_of_nnreal_lem (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (h : a = a')
    (J : w.AuxNs3805 sc q a) : ∃ J' : w.AuxNs3805 sc q a', J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem Loc.comp' {Γ Δ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (fun ω => f (Z ω)) := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => by simp only [hI hxy]⟩

theorem exp_log_le_lem_48 (cH cF m c : ℕ) (h_step_20199 : m = 20 * cF + 60)
    (h_step_47321 : c = 1000 * (m + 1) * (cH + 1) * (cF + 1)) (sc : AuxStruct286) (g : aux_sym_6503) (h_step_4520 : AuxNs1240 c sc g)
    (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T) (L : ℕ) (aux_sym_8806 : AuxStruct14 g L) (iA aux_sym_6470 : ℕ) (hK : g.K ≤ 2 * L)
    (h_step_12244 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)) (h_step_26368 : L ≤ iA) (h_step_2835 : iA ≤ aux_sym_6470) (htA : aux_sym_6470 ≤ g.K)
    (h_step_51384 : ∀ i, iA ≤ i → i < aux_sym_6470 → aux_sym_8806.aux_sym_8806 i = 1) (h_step_39667 : ∀ i, aux_sym_6470 ≤ i → aux_sym_8806.aux_sym_8806 i = 0) (h_step_27759 : aux_sym_8806.n ≤ sc.n)
    (n' b k : ℕ) (z : ℝ) (hn' : aux_sym_8806.n ≤ n') (hk : n' + b ≤ k) (hb : sc.T ^ c ≤ (q₀ : ℝ) ^ b)
    (h_step_12984 : sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n') (h_step_49685 : k * Real.log q₀ ≤ z) (h_step_36618 : z ≤ sc.T)
    (aux_sym_3147 aux_sym_9753 : ℕ) [NeZero aux_sym_3147] [NeZero aux_sym_9753] (h_step_290 : aux_sym_3147 = (q₀ : ℕ) ^ (n' + b)) (h_step_40234 : aux_sym_9753 = (q₀ : ℕ) ^ k)
    (aux_sym_903 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ aux_sym_9753) :
    ((100 : ℝ) ≤ sc.T) ∧
    ((1 : ℝ) ≤ sc.T) ∧
    ((0 : ℝ) < sc.T) ∧
    (0 < g.β) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c) ∧
    (1 ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c) ∧
    (m ≤ c) ∧
    (m * cH ≤ c) ∧
    ((1 : ℝ) ≤ g.β) ∧
    ((1 : ℝ) ≤ g.β * sc.T) ∧
    (sc.T ≤ g.β * sc.T) ∧
    (g.β ≤ g.β * sc.T) ∧
    (∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b) ∧
    (∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b) ∧
    (∀ {a : ℕ}, a ≤ c → sc.T ^ a ≤ g.β) ∧
    (sc.lo ≤ sc.Y) ∧
    (Real.log sc.Y ≤ sc.T) ∧
    (Real.log g.β ≤ sc.T) ∧
    (0 < sc.e) ∧
    (sc.T ≤ sc.G) ∧
    (1 ≤ m) ∧
    (60 ≤ m) ∧
    (20 * cF + 60 ≤ m) ∧
    (0 < (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ sc.T ^ m) ∧
    (sc.e ≤ (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((1 : ℝ) ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((7 : ℝ) ≤ sc.Y) ∧
    ((1 : ℝ) ≤ sc.Y) ∧
    ((sc.n : ℝ) ≤ sc.T) ∧
    ((aux_sym_9753 : ℝ) = (q₀ : ℝ) ^ k) ∧
    ((1 : ℝ) ≤ (q₀ : ℝ)) ∧
    (Real.log aux_sym_9753 ≤ sc.T) ∧
    ((0 : ℝ) < aux_sym_9753) ∧
    ((aux_sym_9753 : ℝ) ≤ Real.exp sc.T) ∧
    (sc.Y ≤ sc.Y ^ sc.n) ∧
    (∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * sc.T) ^ a ≤ aux_sym_9753) ∧
    ((10 : ℝ) ^ 6 ≤ sc.T ^ 3) ∧
    (∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * sc.T ^ j ≤ sc.T ^ p) ∧
    (∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (sc.T ^ p)⁻¹ → C * x * sc.T ^ j ≤ 1) ∧
    (sc.T ≤ sc.Y) ∧
    ((g.K : ℝ) * g.η ≤ Real.log sc.T) ∧
    ((sc.n : ℝ) * (g.K * g.η) ≤ sc.T) ∧
    ((g.K : ℝ) * g.η ≤ sc.T) ∧
    (g.β * sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    (sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    ((g.β * sc.T ^ m) ^ cH ≤ (g.β * sc.T) ^ (m * cH)) ∧
    (sc.e * sc.T ^ m ≤ 1) ∧
    (m + 22 ≤ c) ∧
    ((1 : ℝ) ≤ sc.T ^ 22) ∧
    ((sc.T ^ 22 * ((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m)) ^ 20 ≤ sc.ω.Λ) ∧
    (((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m) ^ 20 ≤ sc.ω.Λ) ∧
    (g.β⁻¹ ≤ ((sc.T ^ m)⁻¹ / sc.T) ^ 4) ∧
    ((sc.T ^ m) ^ cH ≤ g.β) ∧
    ((g.β * sc.T) ^ (m * cH) ≤ (g.β * sc.T) ^ c) ∧
    (∀ {ζ : ℝ}, (sc.T ^ c)⁻¹ ≤ ζ → sc.ω.AuxNs397 ⌊sc.lo⌋₊ ζ) ∧
    (AuxNs5949 1 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470)) ∧
    (g.AuxNs4445 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470)) ∧
    (∀ m μ, g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470 m μ ≤ 1) ∧
    (10 * g.β ≤ (g.β * sc.T) ^ c) ∧
    ((10 : ℝ) ≤ sc.T ^ c) ∧
    (10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n') ∧
    ((aux_sym_3147 : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b) ∧
    (10 * g.β * sc.Y ≤ aux_sym_3147) ∧
    (sc.T ≤ sc.T ^ 20) ∧
    (sc.T ^ 20 ≤ (10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    (120 * sc.T ^ 20 ≤ sc.T ^ m) ∧
    ((120 * (sc.T ^ m)⁻¹) ≤ 1 / sc.T ^ 20) ∧
    (g.β⁻¹ ≤ ((120 * (sc.T ^ m)⁻¹) / sc.T ^ 20) ^ 4) ∧
    (((10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH)) / (120 * (sc.T ^ m)⁻¹)) ^ 20 ≤ sc.ω.Λ) := by
  set T := sc.T with h_step_53689
  set aux_sym_8600 : ℝ := (T ^ m)⁻¹ with h_step_47748
  set AuxNs1378 : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with h_step_52989
  have h_step_34429 := h_step_4520
  obtain ⟨⟨he, h_step_34208⟩, h_step_2236, h_step_27655, h_step_49283, h_step_11713, h_step_33834, h_step_50465, h_step_12496, h_step_33477⟩ := h_step_34429
  have h_step_49552 : (100 : ℝ) ≤ T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_45916 : 0 < g.β := g.fld_2271
  have hce : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c := by
    intro a ha
    rw [h_step_47321]
    exact ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := hce (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h_step_26055 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c := fun ha => hce (Nat.mul_le_mul_right _ ha)
  have h_step_550 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c :=
    fun ha => (Nat.le_mul_of_pos_right _ (Nat.succ_pos cH)).trans (h_step_26055 ha)
  have aux_sym_2239 : m ≤ c := h_step_550 (by omega)
  have h_step_53517 : m * cH ≤ c := (Nat.mul_le_mul_left m (Nat.le_succ cH)).trans (h_step_26055 (by omega))
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have hX1 : (1 : ℝ) ≤ g.β * T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_1003 : T ≤ g.β * T := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have h_step_9079 : g.β ≤ g.β * T := le_mul_of_one_le_right h_step_45916.le aux_sym_9572
  have h_step_17555 : ∀ {a b : ℕ}, a ≤ b → T ^ a ≤ T ^ b := fun h => pow_le_pow_right₀ aux_sym_9572 h
  have h_step_40050 : ∀ {a b : ℕ}, a ≤ b → (g.β * T) ^ a ≤ (g.β * T) ^ b := fun h => pow_le_pow_right₀ hX1 h
  have h_step_43557 : ∀ {a : ℕ}, a ≤ c → T ^ a ≤ g.β := fun h => (h_step_17555 h).trans h_step_49283
  have h_step_40926 : sc.lo ≤ sc.Y := sc.aux_le_lem_5434
  have h_step_16940 : Real.log sc.Y ≤ T := sc.log_le_lem_36
  have h_step_18580 : Real.log g.β ≤ T := log_le_lem_552 hc1 h_step_4520
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have h_step_13020 : T ≤ sc.G := sc.aux_sym_10381
  have hm1 : 1 ≤ m := by omega
  have h_step_8623 : 60 ≤ m := by omega
  have aux_sym_1617 : 20 * cF + 60 ≤ m := by omega
  have h_step_34379 : 0 < aux_sym_8600 := by simp only [h_step_47748]; positivity
  have hTm : T ≤ T ^ m := by simpa using h_step_17555 hm1
  have hee : sc.e ≤ aux_sym_8600 := he.trans (by simp only [h_step_47748]; exact inv_anti₀ (by positivity) (h_step_17555 aux_sym_2239))
  have h_step_8816 : T ≤ AuxNs1378 := le_max_of_le_left h_step_13020
  have h_step_13256 : (1 : ℝ) ≤ AuxNs1378 := le_trans aux_sym_9572 h_step_8816
  have h_step_10118 : (7 : ℝ) ≤ sc.Y := sc.aux_le_lem_6323
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := by linarith
  have h_step_29166 : (sc.n : ℝ) ≤ T := sc.aux_le_lem_10431
  have h_step_40616 : (aux_sym_9753 : ℝ) = (q₀ : ℝ) ^ k := by rw [h_step_40234]; push_cast; ring
  have h_step_30075 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_step_9512 : Real.log aux_sym_9753 ≤ T := by
    rw [h_step_40616, Real.log_pow]
    exact h_step_49685.trans h_step_36618
  have h_step_56134 : (0 : ℝ) < aux_sym_9753 := by rw [h_step_40616]; positivity
  have h_step_29739 : (aux_sym_9753 : ℝ) ≤ Real.exp T := by
    rw [← Real.exp_log h_step_56134]; exact Real.exp_le_exp.mpr h_step_9512
  have h_step_29079 : sc.Y ≤ sc.Y ^ sc.n := by
    simpa using pow_le_pow_right₀ h_step_40752 sc.aux_sym_1418
  have h_step_54881 : ∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * T) ^ a ≤ aux_sym_9753 := by
    intro a ha
    refine le_trans ?_ aux_sym_903
    have h1 : (g.β * T) ^ a ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
      h_step_40050 (ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    exact mul_le_mul h_step_29079 h1 (by positivity) (by positivity)
  have aux_sym_9278 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_49552 3
  have h_step_34892 : ∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * T ^ j ≤ T ^ p := by
    intro j p C h_step_3961 hC
    calc C * T ^ j ≤ T ^ 3 * T ^ j := mul_le_mul_of_nonneg_right (hC.trans aux_sym_9278) (by positivity)
      _ = T ^ (j + 3) := by ring
      _ ≤ T ^ p := h_step_17555 h_step_3961
  have h_step_20965 : ∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (T ^ p)⁻¹ →
      C * x * T ^ j ≤ 1 := by
    intro j p C x h_step_3961 hC aux_sym_9176 hx0 hx
    have h1 := h_step_34892 h_step_3961 hC
    have h_step_18917 : 0 < T ^ p := by positivity
    calc C * x * T ^ j = x * (C * T ^ j) := by ring
      _ ≤ (T ^ p)⁻¹ * T ^ p := mul_le_mul hx h1 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ h_step_18917.ne'
  have hTY : T ≤ sc.Y := h_step_1003.trans ((by simpa using h_step_40050 hc1 : g.β * T ≤ (g.β * T) ^ c).trans (h_step_11713.trans h_step_40926))
  have h_step_50894 : (g.K : ℝ) * g.η ≤ Real.log T := (Real.le_log_iff_exp_le aux_sym_4786).mpr h_step_27655
  have h_step_7850 : (sc.n : ℝ) * (g.K * g.η) ≤ T := by
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (h_step_50894.trans (Real.log_le_log aux_sym_4786 hTY)) (by positivity)
      _ ≤ T := sc.log_fld_46
  have h_step_48297 : (g.K : ℝ) * g.η ≤ T := h_step_50894.trans ((Real.log_le_sub_one_of_pos aux_sym_4786).trans (by linarith only [aux_sym_4786]))
  have h_step_20133 : g.β * T ^ m ≤ (g.β * T) ^ m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by omega)) (by positivity)
  have h_step_10839 : T ^ m ≤ (g.β * T) ^ m := pow_le_pow_left₀ aux_sym_4786.le h_step_1003 m
  have h_step_35473 : (g.β * T ^ m) ^ cH ≤ (g.β * T) ^ (m * cH) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_step_20133 cH
  have h_step_12968 : sc.e * T ^ m ≤ 1 := by
    have h := hee
    rw [h_step_47748, le_inv_comm₀ he0 (by positivity)] at h
    calc sc.e * T ^ m ≤ sc.e * sc.e⁻¹ := mul_le_mul_of_nonneg_left h he0.le
      _ = 1 := mul_inv_cancel₀ he0.ne'
  have h_step_13342 : m + 22 ≤ c := h_step_550 (by omega)
  have h_step_19930 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ aux_sym_9572
  have h_step_51335 : (T ^ 22 * (AuxNs1378 * T ^ m)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * T ^ m) ^ cH) with h | h
    · rw [h_step_52989, max_eq_right h]
      have h_step_33730 : T ^ 22 ≤ (g.β * T) ^ 22 := pow_le_pow_left₀ aux_sym_4786.le h_step_1003 22
      have aux_sym_4200 : 20 * (22 + m * cH + m) ≤ c := by
        have h1 : 22 + m * cH + m ≤ (m + 22) * (cH + 1) := by
          rw [show (m + 22) * (cH + 1) = m * cH + m + 22 * cH + 22 by ring]
          generalize m * cH = x
          omega
        calc 20 * (22 + m * cH + m) ≤ 20 * ((m + 22) * (cH + 1)) := Nat.mul_le_mul_left 20 h1
          _ = (20 * (m + 22)) * (cH + 1) := by ring
          _ ≤ c := h_step_26055 (by omega)
      calc (T ^ 22 * ((g.β * T ^ m) ^ cH * T ^ m)) ^ 20
          ≤ ((g.β * T) ^ 22 * ((g.β * T) ^ (m * cH) * (g.β * T) ^ m)) ^ 20 := by gcongr
        _ = (g.β * T) ^ (20 * (22 + m * cH + m)) := by ring
        _ ≤ (g.β * T) ^ c := h_step_40050 aux_sym_4200
        _ ≤ sc.ω.Λ := h_step_33834
    · rw [h_step_52989, max_eq_left h]
      have h_step_41509 : 0 ≤ sc.G := by linarith only [h_step_13020, aux_sym_9572]
      have h_step_14050 : sc.e * (T ^ 22 * T ^ m) ≤ 1 := by
        have h1 : T ^ 22 * T ^ m = T ^ (m + 22) := by ring
        rw [h1]
        have h2 : sc.e ≤ (T ^ (m + 22))⁻¹ := he.trans (inv_anti₀ (by positivity) (h_step_17555 h_step_13342))
        calc sc.e * T ^ (m + 22) ≤ (T ^ (m + 22))⁻¹ * T ^ (m + 22) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      calc (T ^ 22 * (sc.G * T ^ m)) ^ 20 ≤ (sc.G / sc.e) ^ 20 := by
            gcongr
            rw [le_div_iff₀ he0]
            calc T ^ 22 * (sc.G * T ^ m) * sc.e = sc.G * (sc.e * (T ^ 22 * T ^ m)) := by ring
              _ ≤ sc.G * 1 := mul_le_mul_of_nonneg_left h_step_14050 h_step_41509
              _ = sc.G := mul_one _
        _ ≤ sc.ω.Λ := sc.fld_1990
  have h_step_22043 : (AuxNs1378 * T ^ m) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_step_51335
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) h_step_19930) 20
  have h_step_37908 : g.β⁻¹ ≤ (aux_sym_8600 / T) ^ 4 := by
    have h : T ^ (4 * (m + 1)) ≤ g.β := h_step_43557 (h_step_550 (by omega))
    have h_step_51153 : (aux_sym_8600 / T) ^ 4 = (T ^ (4 * (m + 1)))⁻¹ := by
      rw [h_step_47748]; field_simp; ring
    rw [h_step_51153]; exact inv_anti₀ (by positivity) h
  have h_step_22652 : (T ^ m) ^ cH ≤ g.β := by
    rw [← pow_mul]; exact h_step_43557 h_step_53517
  have h_step_44946 : (g.β * T) ^ (m * cH) ≤ (g.β * T) ^ c := h_step_40050 h_step_53517
  have h_step_18682 : ∀ {ζ : ℝ}, (T ^ c)⁻¹ ≤ ζ → sc.ω.AuxNs397 ⌊sc.lo⌋₊ ζ := by
    intro ζ hζ P hP
    refine ⟨(h_step_12496 P hP).1, (h_step_12496 P hP).2.trans ?_⟩
    gcongr
  have h_step_24965 : AuxNs5949 1 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) := by
    rw [← g.aux_eq_lem_14381 htA]
    refine AuxNs38.aux_lem_32991 (n := 1) _ fun i => ?_
    show (if iA ≤ i ∧ i < aux_sym_6470 then 1 else 0) ≤ 1
    split_ifs <;> simp
  have h_step_52661 : g.AuxNs4445 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) := by rw [← g.aux_eq_lem_14381 htA]; exact AuxNs38.aux_lem_25197 _
  have h_step_590 : ∀ m μ, g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470 m μ ≤ 1 := by rw [← g.aux_eq_lem_14381 htA]; exact AuxNs38.aux_le_lem_2961 _
  have h_step_38621 : 10 * g.β ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ≤ (g.β * T) ^ c := by simpa using h_step_40050 hc1
    calc 10 * g.β = g.β * 10 := by ring
      _ ≤ g.β * T := mul_le_mul_of_nonneg_left (by linarith only [h_step_49552]) h_step_45916.le
      _ ≤ (g.β * T) ^ c := h1
  have h_step_8683 : (10 : ℝ) ≤ T ^ c := by
    have h1 : T ≤ T ^ c := by simpa using h_step_17555 hc1
    linarith only [h1, h_step_49552]
  have h_step_44145 : 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := by
    calc 10 * g.β * sc.Y = sc.Y * (10 * g.β) := by ring
      _ ≤ sc.Y * (g.β * T) ^ c := mul_le_mul_of_nonneg_left h_step_38621 (by positivity)
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' := h_step_12984
  have h_step_21615 : (aux_sym_3147 : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := by rw [h_step_290]; push_cast; ring
  have h_step_1180 : 10 * g.β * sc.Y ≤ aux_sym_3147 := by
    rw [h_step_21615]
    have hb1 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ b := one_le_pow₀ h_step_30075
    calc 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := h_step_44145
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := le_mul_of_one_le_right (by positivity) hb1
  set e' : ℝ := 120 * aux_sym_8600 with aux_sym_7719
  set G' : ℝ := 10 ^ 6 * T ^ 20 * AuxNs1378 with hG'
  have h_step_44386 : T ≤ T ^ 20 := by simpa using h_step_17555 (show 1 ≤ 20 by norm_num)
  have h_step_27932 : T ^ 20 ≤ G' := by
    have h1 : (1 : ℝ) ≤ 10 ^ 6 * AuxNs1378 := by
      calc (1 : ℝ) ≤ AuxNs1378 := h_step_13256
        _ ≤ 10 ^ 6 * AuxNs1378 := le_mul_of_one_le_left (by linarith only [h_step_13256]) (by norm_num)
    calc T ^ 20 = T ^ 20 * 1 := (mul_one _).symm
      _ ≤ T ^ 20 * (10 ^ 6 * AuxNs1378) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = G' := by rw [hG']; ring
  have h_step_9197 : 120 * T ^ 20 ≤ T ^ m := by
    have h1 : T ^ 22 ≤ T ^ m := h_step_17555 (by omega)
    have h2 : (120 : ℝ) ≤ T ^ 2 := by nlinarith only [h_step_49552]
    calc 120 * T ^ 20 ≤ T ^ 2 * T ^ 20 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = T ^ 22 := by ring
      _ ≤ T ^ m := h1
  have h_step_28532 : e' ≤ 1 / T ^ 20 := by
    rw [aux_sym_7719, h_step_47748, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h_step_9197]
  have hτ' : g.β⁻¹ ≤ (e' / T ^ 20) ^ 4 := by
    have h : T ^ (4 * (m + 20)) ≤ g.β := h_step_43557 (h_step_550 (by omega))
    have h4 : (aux_sym_8600 / T ^ 20) ^ 4 = (T ^ (4 * (m + 20)))⁻¹ := by rw [h_step_47748]; field_simp; ring
    calc g.β⁻¹ ≤ (T ^ (4 * (m + 20)))⁻¹ := inv_anti₀ (by positivity) h
      _ = (aux_sym_8600 / T ^ 20) ^ 4 := h4.symm
      _ ≤ (e' / T ^ 20) ^ 4 := by
          gcongr
          rw [aux_sym_7719]; linarith only [h_step_34379]
  have h_step_46660 : (G' / e') ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_step_51335
    apply pow_le_pow_left₀ (by positivity)
    rw [hG', aux_sym_7719, h_step_47748, div_le_iff₀ (by positivity)]
    have h1 : (10 : ℝ) ^ 6 ≤ 120 * T ^ 2 := by nlinarith only [h_step_49552]
    calc 10 ^ 6 * T ^ 20 * AuxNs1378 ≤ 120 * T ^ 2 * T ^ 20 * AuxNs1378 := by gcongr
      _ = T ^ 22 * (AuxNs1378 * T ^ m) * (120 * (T ^ m)⁻¹) := by
          field_simp
  exact ⟨h_step_49552, aux_sym_9572, aux_sym_4786, h_step_45916, hce, hc1, h_step_26055, h_step_550, aux_sym_2239, h_step_53517, h_step_10953, hX1, h_step_1003, h_step_9079, h_step_17555, h_step_40050, h_step_43557, h_step_40926,
    h_step_16940, h_step_18580, he0, h_step_13020, hm1, h_step_8623, aux_sym_1617, h_step_34379, hTm, hee, h_step_8816, h_step_13256, h_step_10118, h_step_40752, h_step_29166, h_step_40616, h_step_30075, h_step_9512, h_step_56134,
    h_step_29739, h_step_29079, h_step_54881, aux_sym_9278, h_step_34892, h_step_20965, hTY, h_step_50894, h_step_7850, h_step_48297, h_step_20133, h_step_10839, h_step_35473, h_step_12968, h_step_13342, h_step_19930, h_step_51335,
    h_step_22043, h_step_37908, h_step_22652, h_step_44946, h_step_18682, h_step_24965, h_step_52661, h_step_590, h_step_38621, h_step_8683, h_step_44145, h_step_21615, h_step_1180, h_step_44386, h_step_27932,
    h_step_9197, h_step_28532, hτ', h_step_46660⟩

end aux_sym_9833
