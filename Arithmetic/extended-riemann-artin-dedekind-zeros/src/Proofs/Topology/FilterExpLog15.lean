module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.General.ExpLogNnreal3
public import Proofs.General.ExpLogSqrt5
public import Proofs.Metric.DistNnrealLe8
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodExpBijective
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDist15
public import Proofs.Measure.MeasureZmodDistEq4
public import Proofs.Measure.MeasurableMeasureIntegralIff4
public import Proofs.Measure.MeasurableMeasureIntegrableMem4


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs206.FilterExpNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

private theorem log_lem_61 {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) (kl i : ℕ) :
    (aux_sym_10207.AuxNs259.auxDef_13334 m η (-(kl : ℤ)) i).AuxNs149 m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := by
  have hr0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hE : (0 : ℤ) ≤ ⌈Real.log 2 / η⌉ :=
    Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [aux_sym_10207.AuxNs259.auxDef_13334, aux_sym_10207.AuxNs259.aux_sym_165]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [aux_sym_10207.AuxNs259.auxDef_13334, aux_sym_10207.AuxNs259.aux_sym_165]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have h_step_39101 : (m : ℝ) ≤ j := by exact_mod_cast hj
    have aux_sym_8999 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [aux_sym_10207.AuxNs259.auxDef_13334, aux_sym_10207.AuxNs259.aux_sym_165]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [aux_sym_10207.AuxNs259.auxDef_13334] at aux_sym_8036
    split_ifs at aux_sym_8036 with h1 h2
    all_goals first
      | exact absurd rfl aux_sym_8036
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

private theorem aux_lem_19251 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (s : ℤ) :
    (P.shift s).AuxNs149 m (k₀ + s) (k₁ + s) := by
  refine ⟨fun k => hP.1 (k - s), fun j k => hP.2.1 j (k - s), fun j k hj => hP.2.2.1 j (k - s) hj,
    fun j k aux_sym_8036 => ?_⟩
  have := hP.2.2.2 j (k - s) aux_sym_8036
  constructor <;> omega

private theorem log_lt_lem_7 {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl aux_sym_2565 : ℕ}
    (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / η⌉₊) (aux_sym_8910 : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ((kl + aux_sym_2565 : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
  have h2 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have hl : 0 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.2 (Real.log_nonpos hε.le (by linarith))
  have he : 0 ≤ Real.log ε⁻¹ / η := div_nonneg hl hη.le
  have c1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by rw [aux_sym_8910]; exact Nat.ceil_lt_add_one he
  have c2 : (aux_sym_2565 : ℝ) < Real.log 2 / η + 1 := by rw [h_step_22961]; exact Nat.ceil_lt_add_one h2
  have d1 := mul_lt_mul_of_pos_right c1 hη
  have d2 := mul_lt_mul_of_pos_right c2 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at d1 d2
  push_cast
  rw [add_mul]
  linarith

theorem log_le_lem_593 {h η ε : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    {m kl aux_sym_2565 : ℕ} (hm : 1 ≤ m) (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / η⌉₊) (aux_sym_8910 : kl = ⌈Real.log ε⁻¹ / η⌉₊) (i : ℕ) :
    (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).AuxNs4445 ((auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η) ∧
      aux_sym_9833.AuxNs5949 m ((auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η) ∧
      (∀ j μ, (auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η j μ ≤ 1) ∧
      ∀ n : ℕ, m ≤ n → integralNnrealFinsetDef n ((auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η) ((auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η) ≤
        m * (Real.log ε⁻¹ + 2) := by
  have hP : (auxDef_13334 m η (-(kl : ℤ)) i).AuxNs149 m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := log_lem_61 hm hη kl i
  have h0 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have h_step_53519 : (⌈Real.log 2 / η⌉ : ℤ) = (aux_sym_2565 : ℤ) := by
    rw [h_step_22961]
    first
      | exact (Int.natCast_ceil_eq_ceil h0).symm
      | exact (Nat.h_step_12792 h0).symm
  have hβ : (0 : ℝ) < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have hst : (auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η =
      ((auxDef_13334 m η (-(kl : ℤ)) i).shift (kl : ℤ)).aux_sym_3831 (h * Real.exp (-(kl * η))) η := by
    rw [← aux_sym_2427.exp_eq_lem_45 _ hβ hη (kl : ℤ)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    have e0 : -((kl : ℝ) * η) + (((kl : ℤ) : ℝ)) * η = 0 := by push_cast; ring
    rw [e0, Real.exp_zero, mul_one]
  have h_step_45126 := aux_lem_19251 hP (kl : ℤ)
  have h_step_44133 : (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).AuxNs4445 ((auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η) := by
    rw [hst]
    refine aux_sym_2427.aux_lem_25197 h_step_45126 (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565) (by omega) ?_
    show ⌈Real.log 2 / η⌉ + (kl : ℤ) ≤ ((kl + aux_sym_2565 : ℕ) : ℤ)
    rw [h_step_53519]
    push_cast
    omega
  have hIs := aux_sym_2427.aux_lem_32991 hP h η
  have h1 : ∀ j μ, (auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η j μ ≤ 1 := by
    intro j μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨h_step_44133, hIs, h1, fun n hn => ?_⟩
  have aux_sym_6778 : integralNnrealFinsetDef n ((auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η) ((auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η) =
      integralNnrealFinsetDef m ((auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η) ((auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η) := by
    unfold integralNnrealFinsetDef
    symm
    refine Finset.sum_subset (Finset.range_mono hn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, (auxDef_13334 m η (-(kl : ℤ)) i).aux_sym_3831 h η j μ = 0 := by
      intro μ
      unfold aux_sym_2427.aux_sym_3831
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [aux_sym_6778]
  refine (le_of_measurable_nnreal_lem_7 h_step_44133 h1 hIs.1).trans ?_
  show (m : ℝ) * (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ m * (Real.log ε⁻¹ + 2)
  have hl := log_lt_lem_7 hη hε hε' h_step_22961 aux_sym_8910
  have h2 := Real.log_two_lt_d9
  exact mul_le_mul_of_nonneg_left (by norm_num at h2; linarith) (Nat.cast_nonneg m)

theorem exp_le_of_log_lem_13 {η ε : ℝ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl aux_sym_2565 : ℕ}
    (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / η⌉₊) (aux_sym_8910 : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ 3 / ε := by
  have hl := log_lt_lem_7 hη hε hε' h_step_22961 aux_sym_8910
  have h32 : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h32
  norm_num at h32
  calc Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 3) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 3 / ε := by
        rw [Real.exp_add, Real.exp_log (inv_pos.2 hε), Real.exp_log (by norm_num)]
        ring

end aux_sym_10207.Base.AuxNs206.FilterExpNs3
