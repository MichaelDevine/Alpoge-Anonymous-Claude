module
public import Proofs.Measure.MeasureLogSqrt25
public import Proofs.Measure.MeasureLogSqrt24
public import Proofs.General.AuxLemmas1444
public import Proofs.General.LogLe73

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.MeasurableMeasureNs4
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_le_lem_6437 {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : auxDef_8876 t lam μ ≤ 1 := by
  unfold auxDef_8876 auxDef_6450 auxDef_5522
  have h1 := min_le_left (1 : ℝ) (max μ 0 / t)
  have h2 : 0 ≤ max μ 0 / lam := div_nonneg (le_max_right _ _) hl.le
  linarith

theorem measurable_lem_64 (t lam : ℝ) : Measurable (auxDef_8876 t lam) := by
  unfold auxDef_8876 auxDef_6450 auxDef_5522
  fun_prop

theorem of_measurable_lem_21 {γ : ℝ → ℝ} (h_step_23577 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : AuxNs5949 m (aux_sym_338 γ (1 / (2 * (B : ℝ))) r) := by
  refine ⟨fun i => ?_, ⟨((r : ℝ) / 4).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact (AuxNs5789.measurable_lem_155 h_step_23577 _ r i).real_toNNReal
  · exact Real.toNNReal_le_toNNReal (AuxNs5789.aux_le_lem_10187 (hγ μ) (by positivity) r i)
  · exact Real.toNNReal_le_toNNReal (AuxNs5789.aux_lem_11652 (by positivity) r (Nat.le_succ i))
  · funext μ
    show (AuxNs5789.aux_sym_338 (γ μ) _ r i).toNNReal = 0
    rw [AuxNs5789.aux_eq_zero_lem_238 (hγ μ) hB r (hm.trans hi)]
    simp

theorem aux_le_lem_4545 {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (aux_sym_338 γ e r i μ : ℝ) ≤ r / 4 := by
  show ((AuxNs5789.aux_sym_338 (γ μ) e r i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _)]
  exact AuxNs5789.aux_le_lem_10187 (hγ μ) he r i

theorem aux_le_lem_8003 (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (aux_sym_338 γ e r i μ : ℝ) ≤ aux_sym_338 γ e r (i + 1) μ + max (γ μ) 0 := by
  show ((AuxNs5789.aux_sym_338 (γ μ) e r i).toNNReal : ℝ) ≤ ((AuxNs5789.aux_sym_338 (γ μ) e r (i + 1)).toNNReal : ℝ) + _
  rw [Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _), Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _)]
  exact AuxNs5789.aux_le_lem_9108 he r i

theorem log_le_lem_436 {t lam : ℝ} (ht : 0 < t) (aux_sym_3877 : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(aux_sym_338 (auxDef_8876 t lam) e r i μ : ℝ) - aux_sym_338 (auxDef_8876 t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| := by
  have hc : ∀ x, (aux_sym_338 (auxDef_8876 t lam) e r i x : ℝ) = AuxNs5789.aux_sym_338 (auxDef_8876 t lam x) e r i := fun x =>
    Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _)
  rw [hc, hc]
  have h1 := AuxNs5789.aux_le_lem_1796 (γ := auxDef_8876 t lam μ) (γ' := auxDef_8876 t lam μ') he r i
  have hg : ∀ x, 0 < x → auxDef_8876 t lam x = aux_sym_7357.aux_sym_5421 t lam x := by
    intro x hx
    unfold auxDef_8876 auxDef_6450 auxDef_5522 aux_sym_7357.aux_sym_5421
    rw [max_eq_left hx.le]
    ring
  have h2 := aux_sym_7357.log_le_lem_458 ht aux_sym_3877 hμ hμ'
  rw [← hg μ hμ, ← hg μ' hμ'] at h2
  calc _ ≤ (r : ℝ) / 4 * |max (auxDef_8876 t lam μ) 0 - max (auxDef_8876 t lam μ') 0| := h1
    _ ≤ (r : ℝ) / 4 * (2 * |Real.log μ - Real.log μ'|) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem aux_eq_lem_15751 {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    aux_sym_338 (auxDef_1231 k lam) e N = aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) e N := by
  funext i μ
  show (AuxNs5789.aux_sym_338 (auxDef_1231 k lam μ) e N i).toNNReal =
    (AuxNs5789.aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k)) μ) e N i).toNNReal
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_or_gt 0 μ with hμ | hμ
  · have : auxDef_1231 k lam μ = auxDef_8876 (lam / k) ((k : ℝ) * (lam / k)) μ := by
      unfold auxDef_1231 auxDef_8876 auxDef_6450 auxDef_5522
      rw [max_eq_left hμ, mul_div_cancel₀ lam hk'.ne', div_div_eq_mul_div]
      ring
    rw [this]
  · have h1 : auxDef_1231 k lam μ ≤ 0 := by
      unfold auxDef_1231
      have hx : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
      have hm := min_le_right (1 : ℝ) (μ * k / lam)
      have aux_sym_5187 : 2 * μ / lam = 2 * (μ / lam) := by ring
      rw [aux_sym_5187]
      linarith
    have h2 : auxDef_8876 (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 0 := by
      unfold auxDef_8876 auxDef_6450 auxDef_5522
      rw [max_eq_right hμ.le]
      simp
    rw [AuxNs5789.aux_eq_zero_lem_902 h1 he, AuxNs5789.aux_eq_zero_lem_902 h2 he]

theorem aux_sym_7464 (γ : ℝ → ℝ) (e : ℝ) : aux_sym_338 γ e 0 = 0 := by
  funext i μ
  show (AuxNs5789.aux_sym_338 (γ μ) e 0 i).toNNReal = 0
  simp [AuxNs5789.aux_sym_338]

theorem aux_lem_12618 (H N' : ℕ) : Loc (auxDef_3995 H N') := by
  refine ⟨{aux_sym_225 H 0, aux_sym_225 N' 1}, fun x y hxy => ?_⟩
  have h0 : x (aux_sym_225 H 0) = y (aux_sym_225 H 0) := hxy _ (by simp)
  have h1 : x (aux_sym_225 N' 1) = y (aux_sym_225 N' 1) := hxy _ (by simp)
  simp only [auxDef_3995, aux_sym_1850, aux_sym_271]
  rw [h0, h1]

theorem aux_lem_27364 (N' : ℕ) : Loc (auxDef_10829 N') := by
  refine ⟨{aux_sym_225 N' 2, aux_sym_225 N' 1}, fun x y hxy => ?_⟩
  have h0 : x (aux_sym_225 N' 2) = y (aux_sym_225 N' 2) := hxy _ (by simp)
  have h1 : x (aux_sym_225 N' 1) = y (aux_sym_225 N' 1) := hxy _ (by simp)
  simp only [auxDef_10829, aux_sym_1850, aux_sym_271]
  rw [h0, h1]

theorem aux_sym_33 {S G L z lam Y Q N : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ L)
    (h_step_8232 : Real.log S ≤ L) (h_step_22934 : Real.log G ≤ L) (h_step_22339 : Real.log Y ≤ L) (hY : 1 ≤ Y) (aux_sym_10234 : 1 ≤ z)
    (h_step_3067 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (aux_sym_6910 : S ^ 40 ≤ lam) :
    N * ((S ^ 30 + 240 * lam * (40 * Real.sqrt (2 * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 4 * 10 ^ 8 * N * lam * z * L ^ 3 := by
  set σ := Real.sqrt (2 * Real.log Q + 2) with hσ
  have h_step_28002 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hσ2 : σ ^ 2 = 2 * Real.log Q + 2 := Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_step_41279 : 0 < σ := by linarith
  have h_step_22632 : σ ^ 2 ≤ 16 * z := by rw [hσ2]; linarith
  have hS0 : 0 < S := by linarith
  have h_step_18726 : 0 < z := by linarith
  have h_step_11475 : Real.log z ≤ L / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log h_step_18726 h_step_3067
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have h_step_36662 : Real.log σ ≤ 2 * L := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * z) := Real.log_le_log (by positivity) h_step_22632
    have h3 : Real.log (16 * z) = Real.log 16 + Real.log z := Real.log_mul (by norm_num) h_step_18726.ne'
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have h_step_11387 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have h_step_49057 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_step_41279.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with h_step_53407
  have h_step_37854 : 0 ≤ A := by rw [h_step_53407, hA]; linarith
  have aux_sym_1810 : A ≤ 5 * L := by rw [h_step_53407, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have h_step_22640 : 0 ≤ ρ := by positivity
  have h_step_29290 : 2 ≤ σ * L := by
    have := mul_le_mul hσ1 hL2 (by norm_num) h_step_41279.le
    linarith
  have h_step_6880 : ρ ≤ 202 * σ * L := by
    have : σ * A ≤ σ * (5 * L) := mul_le_mul_of_nonneg_left aux_sym_1810 h_step_41279.le
    rw [hρ]; linarith
  have h_step_18911 : ρ ^ 2 ≤ 652864 * z * L ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * L) ^ 2 := pow_le_pow_left₀ h_step_22640 h_step_6880 2
    have h2 : (202 * σ * L) ^ 2 = 40804 * σ ^ 2 * L ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * L ^ 2 ≤ 40804 * (16 * z) * L ^ 2 := by
      have := sq_nonneg L
      gcongr
    linarith
  have h_step_38062 : Real.log (2 * (2 * Y)) ≤ 2 * L := by
    rw [show (2 : ℝ) * (2 * Y) = 4 * Y by ring, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  have h_step_3944 : 0 ≤ Real.log (2 * (2 * Y)) := Real.log_nonneg (by linarith)
  have h_step_41741 : 0 ≤ lam := le_trans (by positivity) aux_sym_6910
  have hT : 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ 313374720 * (lam * z * L ^ 3) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * z * L ^ 2) := mul_le_mul_of_nonneg_left h_step_18911 h_step_41741
    have h2 : lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ lam * (652864 * z * L ^ 2) * (2 * L) :=
      mul_le_mul h1 h_step_38062 h_step_3944 (by positivity)
    have h3 : lam * (652864 * z * L ^ 2) * (2 * L) = 1305728 * (lam * z * L ^ 3) := by ring
    linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_52864 : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) aux_sym_6910
  have aux_sym_7299 : 8 ≤ L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 3
    norm_num at this; linarith
  have h_step_45742 : 8 ≤ z * L ^ 3 := by
    have := mul_le_mul aux_sym_10234 aux_sym_7299 (by norm_num) h_step_18726.le
    linarith
  have h_step_21241 : 8 * lam ≤ lam * z * L ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_step_45742 h_step_41741
    linarith
  have h_step_38920 := mul_le_mul_of_nonneg_left hT aux_sym_6804
  have h_step_44574 := mul_le_mul_of_nonneg_left h_step_52864 aux_sym_6804
  have h_step_22137 := mul_le_mul_of_nonneg_left h_step_21241 aux_sym_6804
  have aux_sym_6639 : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + 3 * S ^ 30 := by ring
  have hR : 4 * 10 ^ 8 * N * lam * z * L ^ 3 = 400000000 * (N * (lam * z * L ^ 3)) := by ring
  have h_step_2433 : N * (313374720 * (lam * z * L ^ 3)) = 313374720 * (N * (lam * z * L ^ 3)) := by ring
  have h_step_49090 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [h_step_2433] at h_step_38920
  rw [h_step_49090] at h_step_22137
  have hX : 0 ≤ N * (lam * z * L ^ 3) := by positivity
  linarith

theorem log_le_lem_686 {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (h_step_55190 : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (h_step_40194 : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z := by
  have h_step_40752 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h_step_40982 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hc1 : (1 : ℝ) ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := h_step_14798.trans (Nat.le_ceil _)
  have hM1 : (1 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by
    exact_mod_cast hq.trans (le_max_left _ _)
  have h_step_11388 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_step_39010 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg h_step_40752
  have hA : Real.log (Y : ℝ) ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) h_step_39010
    linarith
  have hB : Real.log ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) ≤ 4 * z := by
    rcases le_total q ((2 * Y) ^ (n + 6)) with h | h
    · rw [max_eq_right h]
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
      have h1 : ((n + 6 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
      have h2 : 0 ≤ Real.log 2 + Real.log (Y : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have h4 := mul_le_mul_of_nonneg_left h_step_11388 (show (0 : ℝ) ≤ 2 * n by linarith)
      nlinarith
    · rw [max_eq_left h]
      linarith
  have hC : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * z := by
    have h1 : ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      linarith
    have h2 : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * S ^ 20) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast at hB
  linarith

end aux_sym_9833.MeasurableMeasureNs4
