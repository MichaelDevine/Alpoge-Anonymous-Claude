module

public import Proofs.CoreArithmetic.BaseLogIff2
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2072

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.Full

variable {h η : ℝ}

namespace CoreArithmeticNs3544

theorem coreArithmeticDef_100 (hη : 0 < η) {k : ℤ} (h1 : 1.33 ≤ Real.exp (k * η)) (h2 : Real.exp ((k + 1) * η) ≤ 1.47) :
    0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) := by
  constructor
  · by_contra hk
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have : k * η ≤ 0 := by nlinarith
    have := Real.exp_le_one_iff.2 this
    norm_num at h1
    linarith
  · have hlt : (k + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith
    have hle : Real.log 2 / η ≤ (⌈Real.log 2 / η⌉₊ : ℝ) := Nat.le_ceil _
    have hk : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have : (k : ℝ) < ((⌈Real.log 2 / η⌉₊ : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this

variable (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (kl val_fld_1420 : ℕ)

theorem log_iff_lem_2 {i : ℕ} {μ : ℝ} :
    μ ∈ (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420).absDef_114 i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 + kl = i := by
  have e1 : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [CoreArithmeticNs2422.absDef_114, Base.coreArithmeticDef_1666, Set.mem_Ioc, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    have hμ : 0 < μ := lt_trans (by positivity) h1
    refine ⟨hμ, ?_⟩
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 : ((i : ℝ) - kl) * η < Real.log (μ / h) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
      linarith
    have sqrtNormIntegralDef : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
      linarith
    have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hη]
        linarith
      · rw [div_le_iff₀ hη]
        linarith
    omega
  · rintro ⟨hμ, hc⟩
    have hc' : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by omega
    rw [Int.ceil_eq_iff] at hc'
    push_cast at hc'
    obtain ⟨c1, c2⟩ := hc'
    rw [lt_div_iff₀ hη] at c1
    rw [div_le_iff₀ hη] at c2
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 := (Real.lt_log_iff_exp_lt hq).1 (by linarith : ((i : ℝ) - kl) * η < Real.log (μ / h))
    have sqrtNormIntegralDef := (Real.log_le_iff_le_exp hq).1 (by linarith : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η)
    rw [lt_div_iff₀ hh] at l1
    rw [div_le_iff₀ hh] at sqrtNormIntegralDef
    constructor <;> linarith

theorem sum_eq_zero_lem_264 (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ}
    (h0 : ∀ i ∈ S, μ ∉ (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420).absDef_114 i) :
    ∑ i ∈ S, F i * ((Base.coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420).absDef_114 i).indicator 1 μ = 0 := by
  classical
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.indicator_apply, if_neg (h0 i hi), mul_zero]

theorem sum_mem_of_log_lem (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hn : ⌈Real.log (μ / h) / η⌉ - 1 + kl = n) :
    ∑ i ∈ S, F i * ((Base.coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420).absDef_114 i).indicator 1 μ = if n ∈ S then F n else 0 := by
  classical
  by_cases hnS : n ∈ S
  · rw [if_pos hnS, Finset.sum_eq_single n]
    · rw [Set.indicator_apply, if_pos ((log_iff_lem_2 hh hη val_fld_128 kl val_fld_1420).2 ⟨hμ, hn⟩), Pi.one_apply, mul_one]
    · intro i _ core_arithmetic_prop_lem_2620
      rw [Set.indicator_apply, if_neg, mul_zero]
      intro hm
      have := ((log_iff_lem_2 hh hη val_fld_128 kl val_fld_1420).1 hm).2
      exact core_arithmetic_prop_lem_2620 (by omega)
    · intro h
      exact absurd hnS h
  · rw [if_neg hnS]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_apply, if_neg, mul_zero]
    intro hm
    have := ((log_iff_lem_2 hh hη val_fld_128 kl val_fld_1420).1 hm).2
    have core_arithmetic_prop_lem_2620 : i = n := by omega
    exact hnS (core_arithmetic_prop_lem_2620 ▸ hi)

end CoreArithmeticNs3544

theorem log_prop_of_exp_lem (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g).ConvexMeasureSitesNs2 m 0 ⌈Real.log 2 / η⌉₊ := by
  have hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) :=
    fun k hk => CoreArithmeticNs3544.coreArithmeticDef_100 hη (hg k hk).1 (hg k hk).2
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> simp
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    rw [if_neg]
    have := hgm k
    omega
  · have hj : j < g k := by
      by_contra hc
      exact coeff_ne_zero_of_val_lem (by simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, hc])
    exact hs k (by omega)

theorem log_eq_of_exp_lem_8 (hη : 0 < η) (kl : ℕ) {g : ℤ → ℕ}
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    AbelianHeightsNs136.IsCoreArithmeticLtPred22 g = Base.convexMeasureDef_650 kl ⌈Real.log 2 / η⌉₊ (fun i : ℕ => g ((i : ℤ) - kl)) := by
  have hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) :=
    fun k hk => CoreArithmeticNs3544.coreArithmeticDef_100 hη (hg k hk).1 (hg k hk).2
  funext j k
  simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22, Base.convexMeasureDef_650]
  by_cases hj : j < g k
  · obtain ⟨h0, h1⟩ := hs k (by omega)
    have e : (((k + kl).toNat : ℕ) : ℤ) - kl = k := by omega
    rw [if_pos hj, if_pos ⟨by omega, by omega, by rw [e]; exact hj⟩]
  · rw [if_neg hj, if_neg]
    rintro ⟨h0, -, h2⟩
    have e : (((k + kl).toNat : ℕ) : ℤ) - kl = k := by omega
    rw [e] at h2
    exact hj h2

theorem log_eq_of_exp_lem_6 (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (kl : ℕ) {g : ℤ → ℕ}
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (r l : ℕ) :
    IsSumLtPred10 (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 kl ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - kl)) r l =
      (IsCoreArithmeticLtPred40 r g l).convex_measure_eq_lem_2594 h η := by
  have hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) :=
    fun k hk => CoreArithmeticNs3544.coreArithmeticDef_100 hη (hg k hk).1 (hg k hk).2
  have key : ∀ (P : Prop) [Decidable P] (c x : ℝ≥0), (if P then c • x else 0) = (if P then c else 0) * x := by
    intro P _ c x
    split_ifs <;> simp
  have hK : (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 kl ⌈Real.log 2 / η⌉₊).K = kl + ⌈Real.log 2 / η⌉₊ := rfl
  funext j μ
  simp only [IsSumLtPred10, AbelianHeightsNs136.convex_measure_eq_lem_2594, IsCoreArithmeticLtPred40, key]
  rw [hK]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [CoreArithmeticNs3544.sum_eq_zero_lem_264 hh hη val_fld_128 kl _ _ _ fun i _ hm => by
        have := ((CoreArithmeticNs3544.log_iff_lem_2 hh hη val_fld_128 kl _).1 hm).2
        omega]
      rw [if_neg]
      intro hj
      have := (hs (⌈Real.log (μ / h) / η⌉ - 1) (by omega)).1
      omega
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [CoreArithmeticNs3544.sum_mem_of_log_lem hh hη val_fld_128 kl _ _ _ hμ n hn]
      have e : ((n : ℕ) : ℤ) - kl = ⌈Real.log (μ / h) / η⌉ - 1 := by omega
      simp only [Finset.mem_range, e]
      by_cases h1 : n < kl + ⌈Real.log 2 / η⌉₊
      · rw [if_pos h1]
      · rw [if_neg h1, if_neg]
        intro hj
        have := (hs (⌈Real.log (μ / h) / η⌉ - 1) (by omega)).2
        omega
  · rw [if_neg hμ]
    exact CoreArithmeticNs3544.sum_eq_zero_lem_264 hh hη val_fld_128 kl _ _ _ fun i _ hm =>
      hμ ((CoreArithmeticNs3544.log_iff_lem_2 hh hη val_fld_128 kl _).1 hm).1

theorem log_lt_of_exp_lem_4 (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (kl : ℕ) {g : ℤ → ℕ}
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (i : ℕ)
    (hi : g ((i : ℤ) - kl) ≠ 0) :
    i < (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 kl ⌈Real.log 2 / η⌉₊).K ∧
      (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 kl ⌈Real.log 2 / η⌉₊).absDef_114 i ⊆ Set.Icc (3 * (2 / 5 * h)) (4 * (2 / 5 * h)) := by
  obtain ⟨h0, h1⟩ := CoreArithmeticNs3544.coreArithmeticDef_100 hη (hg _ hi).1 (hg _ hi).2
  refine ⟨by show i < kl + ⌈Real.log 2 / η⌉₊; omega, ?_⟩
  intro μ hm
  obtain ⟨e1, e2⟩ := hg _ hi
  push_cast at e1 e2
  have witt_subspace_eq_lem_336 : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have core_arithmetic_exists_lem_182 : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [CoreArithmeticNs2422.absDef_114, Base.coreArithmeticDef_1666, Set.mem_Ioc, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182] at hm
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := hm
  have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_left e1 hh.le
  have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_left e2 hh.le
  constructor <;> nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2072
