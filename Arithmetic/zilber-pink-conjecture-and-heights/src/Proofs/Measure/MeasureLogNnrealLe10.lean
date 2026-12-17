module
public import Proofs.Measure.MeasureExpLogDefs4
public import Proofs.Finset.FinsetSum30
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasurableContinuousLogLt2
public import Proofs.Measure.MeasureLogEnnreal
public import Proofs.General.ExpLog5
public import Proofs.Measure.MeasurableMeasureNnrealLe3
public import Proofs.General.AuxLemmas1444
public import Proofs.Measure.MeasureZmodNnreal37

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs1269
open aux_sym_9833.AuxNs38

theorem log_le_lem_321 {B : ℕ} (hB : 2 ≤ B) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B ∧
    Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B ≤ 10 / (B : ℝ) ^ 2 := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hinv : 0 ≤ 1 / (B : ℝ) := by positivity
  have h_step_17229 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith)
  have aux_sym_2961 : Real.log (1 + 1 / (B : ℝ)) ≤ 1 / B := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by linarith)
    linarith
  unfold aux_sym_3595 auxDef_7040
  have hL : 0 ≤ 8 * (1 / (2 * (B : ℝ) + 2)) := by positivity
  have hG : 0 ≤ ((B : ℝ) + 5) / ((B : ℝ) + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  calc Real.log (1 + 1 / (B : ℝ)) * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1))
      ≤ 1 / B * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1)) := by gcongr
    _ = 4 * ((B : ℝ) + 5) / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by field_simp; ring
    _ ≤ 10 / (B : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (B : ℝ)]

theorem le_of_log_lem_45 {B : ℕ} {ℓ : ℝ} (hB : 2 ≤ B) (hℓ : 200 ≤ ℓ) (aux_sym_5417 : Real.log B ≤ ℓ) :
    (aux_sym_5742 B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h4 : (1 : ℝ) ≤ ((B : ℝ) + 4) ^ 4 := one_le_pow₀ (by linarith)
  have h_step_21392 : (1 : ℝ) ≤ 24 * ((B : ℝ) + 4) ^ 4 := by linarith
  have h_step_17229 : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) := Real.log_nonneg h_step_21392
  have hx0 : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) := by positivity
  have hc := Nat.ceil_lt_add_one hx0
  have hlg : Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log 24 ≤ 23 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num); linarith
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h2 : Real.log ((B : ℝ) + 4) ≤ Real.log 3 + Real.log B := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    push_cast
    linarith
  have hsq : ((B : ℝ) + 4) ^ 2 ≤ 9 * (B : ℝ) ^ 2 := by nlinarith
  have hR : (aux_sym_5742 B : ℝ) ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) + 1 := by
    unfold aux_sym_5742; linarith
  have hA : 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 2 * (9 * (B : ℝ) ^ 2) * (31 + 4 * ℓ) := by
    gcongr
  have aux_sym_4104 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hℓ (show (0 : ℝ) ≤ (B : ℝ) ^ 2 by positivity)]

theorem aux_le_lem_9713 {m B : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hB : 2 ≤ B) (aux_sym_6184 : B ≤ aux_sym_6783 m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_step_40688 : 0 < wd) :
    wd ≤ auxDef_8941 m wd r B ∧ auxDef_8941 m wd r B ≤ 3 * m * wd / B := by
  have h_step_12318 : 4 ≤ m := by exact_mod_cast (show (4 : ℝ) ≤ m by linarith)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h_step_6444 : 4 * (B + 1) ≤ aux_sym_10891 (aux_sym_6783 m) := by
    unfold aux_sym_10891; unfold aux_sym_6783 at aux_sym_6184 ⊢; omega
  have h_step_29218 : aux_sym_10891 (aux_sym_6783 m) ≤ m := by
    unfold aux_sym_10891 aux_sym_6783; omega
  have h_step_51332 : 4 * ((B : ℝ) + 1) ≤ (aux_sym_10891 (aux_sym_6783 m) : ℝ) := by exact_mod_cast h_step_6444
  have h_step_4874 : (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by exact_mod_cast h_step_29218
  have hg1 : 1 ≤ auxDef_7040 B := by
    unfold auxDef_7040; rw [le_div_iff₀ (by positivity)]; linarith
  have hg2 : auxDef_7040 B ≤ 7 / 3 := by
    unfold auxDef_7040; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hr1, aux_sym_4352⟩ := hr
  have aux_sym_7333 : (0 : ℝ) ≤ (aux_sym_10891 (aux_sym_6783 m) : ℝ) := by positivity
  unfold auxDef_8941
  constructor
  · have h_step_8561 : 2 * (B : ℝ) ≤ auxDef_7040 B * (aux_sym_10891 (aux_sym_6783 m) : ℝ) * r := by
      calc 2 * (B : ℝ) ≤ 1 * (4 * ((B : ℝ) + 1)) * (1 / 2) := by linarith
        _ ≤ auxDef_7040 B * (aux_sym_10891 (aux_sym_6783 m) : ℝ) * r := by       gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h_step_8561 h_step_40688.le]
  · have h_step_8561 : auxDef_7040 B * (aux_sym_10891 (aux_sym_6783 m) : ℝ) * r ≤ 6 * m := by
      calc auxDef_7040 B * (aux_sym_10891 (aux_sym_6783 m) : ℝ) * r ≤ 7 / 3 * (m : ℝ) * 2 := by
            gcongr
        _ ≤ 6 * m := by linarith [show (0 : ℝ) ≤ m by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hwB : 0 ≤ wd * (B : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_step_8561 hwB]

theorem log_finset_le_lem_38 (M : ℕ) : ∑ B ∈ Finset.Icc 2 M, (1 : ℝ) / B ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
    (fun _ _ _ => by positivity)

theorem log_finset_le_lem_10 {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_step_40688 : 0 < wd)
    (hℓ : 200 ≤ ℓ) (aux_sym_5417 : Real.log m ≤ ℓ) :
    (∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B *
        (aux_sym_5742 B : ℝ) * auxDef_8941 m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B *
        (aux_sym_5742 B : ℝ) ≤ 910 * ℓ * m) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hcg : aux_sym_6783 m ≤ m := by unfold aux_sym_6783; omega
  have h_step_47213 : ∀ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log B ≤ ℓ := by
    intro B hB
    have aux_sym_4104 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have aux_sym_6184 : (B : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hB).2.trans hcg
    have : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    exact (Real.log_le_log this aux_sym_6184).trans aux_sym_5417
  have hwn : ∀ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B *
      (aux_sym_5742 B : ℝ) ≤ 910 * ℓ := by
    intro B hB
    have aux_sym_4104 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast aux_sym_4104
    obtain ⟨h0, h1⟩ := log_le_lem_321 aux_sym_4104
    have hN := le_of_log_lem_45 aux_sym_4104 hℓ (h_step_47213 B hB)
    calc _ ≤ 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) := by gcongr
      _ = 910 * ℓ := by field_simp; ring
  constructor
  · have h_step_12338 : ∀ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B *
        (aux_sym_5742 B : ℝ) * auxDef_8941 m wd r B ≤ 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by
      intro B hB
      have aux_sym_4104 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
      obtain ⟨hlo, hhi⟩ := aux_le_lem_9713 hm aux_sym_4104 (Finset.mem_Icc.mp hB).2 hr h_step_40688
      have h0 := (log_le_lem_321 aux_sym_4104).1
      calc _ ≤ 910 * ℓ * (3 * m * wd / B) :=
            mul_le_mul (hwn B hB) hhi (le_trans h_step_40688.le hlo) (by positivity)
        _ = 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by ring
    calc _ ≤ ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := Finset.sum_le_sum h_step_12338
      _ = 2730 * ℓ * m * wd * ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), (1 / (B : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          gcongr
          refine (log_finset_le_lem_38 _).trans ?_
          have hc : Real.log (aux_sym_6783 m) ≤ Real.log m := by
            rcases Nat.eq_zero_or_pos (aux_sym_6783 m) with h | h
            · rw [h]; simp; exact Real.log_nonneg (by linarith)
            · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcg)
          linarith
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
  · calc _ ≤ ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), 910 * ℓ := Finset.sum_le_sum hwn
      _ = (Finset.Icc 2 (aux_sym_6783 m)).card * (910 * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (910 * ℓ) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (show aux_sym_6783 m + 1 - 2 ≤ m by omega)
      _ = 910 * ℓ * m := by ring


theorem aux_le_lem_5007 {m : ℕ} (hm : (10 : ℝ) ^ 6 ≤ m) : 2 ≤ aux_sym_6783 m := by
  have hm' : 10 ^ 6 ≤ m := by exact_mod_cast hm
  unfold aux_sym_6783
  omega

theorem aux_le_lem_10179 (B₁ : ℕ) : 0 ≤ logDef_8 B₁ := by
  unfold logDef_8 aux_sym_10891
  have : (1 : ℝ) ≤ ((4 * (B₁ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * (B₁ + 1))
  have := Real.log_nonneg this
  linarith

theorem aux_le_lem_5128 {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_step_40688 : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : logFinsetSumDef_17 m k wd r μ i ≤ logDef_8 (aux_sym_6783 m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [aux_eq_zero_lem_216 h_step_40688 hr hk hμ i]
    exact aux_le_lem_10179 _
  · replace hμ := not_le.mp hμ
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h0 : 0 ≤ μ / (r * wd) := by
      have : 0 < r * wd / (2 * k) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    exact (aux_le_lem_903 m k h_step_40688 hr μ i).trans (aux_le_lem_8402 (aux_le_lem_5007 hm) h0 i)

theorem aux_le_lem_3506 {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) (μ : ℝ) : auxDef_1231 k lam μ ≤ 1 := by
  unfold auxDef_1231
  rcases le_or_gt 0 μ with h | h
  · have h1 := min_le_left 1 (μ * k / lam)
    have : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 := min_le_right 1 (μ * k / lam)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : μ * k / lam ≤ μ / lam := (div_le_div_iff_of_pos_right hl).2 (by nlinarith)
    have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

theorem aux_lt_lem_729 {m B : ℕ} {wd r : ℝ} (hB : 1 ≤ B) (h_step_40688 : 0 < wd) (hr : 0 < r) : 0 < auxDef_8941 m wd r B := by
  unfold auxDef_8941 auxDef_7040 aux_sym_10891
  have : (0 : ℝ) < B := by exact_mod_cast hB
  positivity

theorem aux_lem_17401 {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_step_40688 : 0 < wd) (hr : 0 < r) :
    AuxNs5949 (2 * m) (fun i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal) := by
  refine ⟨fun i => (measurable_lem_77 m k wd r i).real_toNNReal,
    ⟨(logDef_8 (aux_sym_6783 m)).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (aux_le_lem_5128 hm hk h_step_40688 hr μ i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (aux_lem_9194 m k wd r μ (Nat.le_succ i)), fun i hi => ?_⟩
  funext μ
  show (logFinsetSumDef_17 m k wd r μ i).toNNReal = 0
  suffices h : logFinsetSumDef_17 m k wd r μ i = 0 by rw [h]; simp
  unfold logFinsetSumDef_17
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [Finset.mem_Icc] at hB
  have hB' : B ≤ m / 4 - 1 := hB.2
  have hz := AuxNs5789.aux_eq_zero_lem_238 (aux_le_lem_3506 hk (aux_lt_lem_729 (m := m) (B := B) (by omega) h_step_40688 hr) μ)
    (B := B + 5) (by omega) (aux_sym_5742 B) (i := i) (by omega)
  push_cast at hz
  rw [hz, mul_zero]

theorem log_le_lem_284 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B := by
  have h1 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity])
  unfold aux_sym_3595 auxDef_7040
  positivity

theorem log_finset_mem_lem_3 {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), (Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal •
      aux_sym_338 (auxDef_1231 k (auxDef_8941 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (aux_sym_5742 B)) i μ : ℝ) =
      logFinsetSumDef_17 m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, nnreal_eq_lem_60]
  unfold logFinsetSumDef_17
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Real.coe_toNNReal _ (log_le_lem_284 B)]
  push_cast
  ring


theorem of_nnreal_lem_490 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.AuxNs346 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.AuxNs346 ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem aux_eq_lem_16305 (A α : ℕ) (x : ℝ) :
    (aux_decl_55 A α x).toNNReal = min 1 (Real.toNNReal (A * x - α)) := by
  apply NNReal.coe_injective
  simp only [aux_decl_55, Real.coe_toNNReal', NNReal.coe_min, NNReal.coe_one]
  exact max_eq_left (le_min zero_le_one (le_max_right _ _))

theorem aux_le_lem_1984 {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h : x ^ 4 ≤ S) :
    x ≤ S ^ ((1 : ℝ) / 4) := by
  have h4 : (S ^ ((1 : ℝ) / 4)) ^ 4 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  have h0 : 0 ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hS _
  exact (pow_le_pow_iff_left₀ (n := 4) hx h0 (by norm_num)).mp (by rw [h4]; exact h)

theorem le_of_log_lem_65 {h m : ℕ} {ℓ : ℝ} (hm : (1 : ℝ) ≤ m) (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6)
    (aux_sym_5417 : Real.log m ≤ ℓ) : (h : ℝ) ≤ 2 + 12 * ℓ := by
  have h1 : (h : ℝ) * Real.log 2 ≤ Real.log 2 + 6 * Real.log m := by
    have := Real.log_le_log (by positivity) hA
    rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : 0 ≤ Real.log m := Real.log_nonneg hm
  nlinarith

end AuxNs1269
end aux_sym_9833
