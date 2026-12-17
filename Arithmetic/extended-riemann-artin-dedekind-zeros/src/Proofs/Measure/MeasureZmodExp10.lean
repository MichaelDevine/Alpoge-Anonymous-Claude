module
public import Proofs.Measure.MeasureExpLog3
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodDist28
public import Proofs.Measure.MeasureZmodNnreal22
public import Proofs.Measure.MeasureDistLog2
public import Proofs.Measure.MeasurableMeasureZmod22
public import Proofs.Metric.ZmodDistNnreal12
public import Proofs.General.ExpLogSqrt12
public import Proofs.Measure.MeasurableIndicatorLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_lem_1271 (h : expLogDef_3) : expLogDef_2 := by
  obtain ⟨aux_sym_3954, hW⟩ := h
  refine ⟨ExpLogNs9.aux_sym_10904 aux_sym_3954, ?_⟩
  intro w T hT n j lam lo hi Y Y₀ ω q _ h_step_29166 hjn aux_sym_6910 hlo hlh hhi hwi h_step_7003 h_step_8188 hΛ h_step_9267 h_step_38262
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (aux_sym_3954 + 1) := ⟨_, rfl⟩
  have aux_sym_8036 : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.aux_sym_7409
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := aux_sym_8036
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have hc0 : ExpLogNs9.aux_sym_10904 aux_sym_3954 ≠ 0 := by have := ExpLogNs9.aux_le_lem_5511 aux_sym_3954; omega
  have h_step_24759 : T ≤ lam := (le_self_pow₀ aux_sym_9572 hc0).trans aux_sym_6910
  have h_step_32984 : (1 : ℝ) ≤ lam := by linarith
  have h_step_45268 : lam ≤ lam ^ ExpLogNs9.aux_sym_10904 aux_sym_3954 := le_self_pow₀ h_step_32984 hc0
  have h_step_45060 : (1 : ℝ) ≤ lam ^ ExpLogNs9.aux_sym_10904 aux_sym_3954 := one_le_pow₀ h_step_32984
  have h_step_54236 := (hwi P₀ hP₀).1
  have h_step_37588 := (hwi P₀ hP₀).2
  have h_step_48149 : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.aux_sym_9979 P₀ hP₀
    linarith
  have h_step_29956 : Y ≤ Real.exp T := by
    rw [← Real.exp_log h_step_48149]; exact Real.exp_le_exp.2 h_step_8188
  have hD : ExpLogNs9.AuxStruct29 aux_sym_3954 T lam lo hi S := ⟨hT, aux_sym_6910, hlo, hlh, hhi, by linarith, hS⟩
  have h_step_27044 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_7959 : Real.log q ≤ T := (Real.log_le_iff_le_exp h_step_27044).2 h_step_38262
  have h_step_29079 : 0 ≤ Y ^ n := pow_nonneg h_step_48149.le n
  have h_step_43576 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have h_step_56121 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have h_step_5230 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos h_step_5230 n) ?_) h_step_7959
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := h_step_43576 P hP
      _ ≤ Y ^ n * lam ^ ExpLogNs9.aux_sym_10904 aux_sym_3954 := le_mul_of_one_le_right h_step_29079 h_step_45060
      _ ≤ q := h_step_9267
  have hS0 : 0 < S := by linarith [hD.aux_le_lem_6207]
  have hreg : AuxNs6363 ω S ((hi * S) ^ 50) :=
    ⟨by nlinarith [hD.aux_le_lem_10605], hD.aux_le_lem_10369, hD.log_le_lem_519, hD.aux_lem_13516.trans hΛ⟩
  have hst : AuxNs2219 ω S n (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_55 j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => aux_lem_710 hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.aux_le_lem_6207,
      fun P hP => (h_step_56121 P hP).trans hD.aux_le_lem_2878⟩
    have h1 : ((aux_sym_55 j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast aux_le_lem_7582 j _ m μ
    linarith [hD.aux_le_lem_6207]
  have h_step_34073 : AuxNs2627 ω S n (fun _ : Unit => q) := fun _ => ⟨h_step_7959.trans hD.aux_le_lem_2878, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ ExpLogNs9.aux_sym_10904 aux_sym_3954 := mul_le_mul (h_step_43576 P hP) hD.aux_le_lem_424 (by positivity) h_step_29079
      _ ≤ q := h_step_9267⟩
  have h_step_23329 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have h_step_3908 : w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_55 j (Set.Ioc lo hi)) (fun _ => q)
      (hi * (100 * T ^ 2) ^ aux_sym_3954) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_55 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact aux_eq_zero_lem_107 _
      rw [hz]
      intro X _
      exact (w.aux_lem_6942 ω hS0.le n _).mono
        (mul_nonneg (by linarith [hD.aux_le_lem_9163]) (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ ExpLogNs9.aux_sym_10904 aux_sym_3954)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ aux_sym_9572)
      have h_step_13468 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have h_step_44725 : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (h_step_7003 P₀ hP₀).1
      have h_step_18560 : (Y₀ : ℝ) ≤ Y := by linarith
      have h_step_45182 : lam ^ ExpLogNs9.aux_sym_10904 aux_sym_3954 ≤ 2 * Y₀ := by
        nlinarith [(h_step_7003 P₀ hP₀).2, mul_le_of_le_one_right h_step_13468 hinv]
      have h_step_12496 : ω.AuxNs397 Y₀ (S ^ aux_sym_3954)⁻¹ := fun P hP =>
        ⟨(h_step_7003 P hP).1, (h_step_7003 P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith [hD.aux_le_lem_7245]) h_step_13468)⟩
      have h_step_11388 : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T   ^ 2 := by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2    : ℝ) * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) h_step_48149.ne'] at e
          linarith [Real.log_two_lt_d9]
        have h_step_17229 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) :=    mul_le_mul h_step_29166 hl h_step_17229 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have h_step_50514 : (hi * S) ^ aux_sym_3954 ≤ Y₀ := by linarith [hD.aux_le_lem_7940]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ aux_sym_3954 ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ h_step_13468 h_step_18560 n) hD.aux_le_lem_8201
          (pow_nonneg (by linarith [hD.aux_le_lem_2771]) _) h_step_29079).trans h_step_9267
      have h_step_18511 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := h_step_38262.trans (Real.exp_le_exp.2 (by nlinarith))
      exact hW w ω S ((hi * S) ^ 50) (100 * T ^ 2) lo hi     Y₀ n j q hreg (by nlinarith) hD.aux_le_lem_2645 h_step_12496 h_step_11388
        hj hjn hD.aux_le_lem_141 hD.aux_le_lem_8110 hlh h_step_50514 (hD.aux_le_lem_8201.trans hΛ) hq' h_step_18511
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos h_step_23329
  have h_step_20195 := AuxNs1686.AuxNs346.exit hreg hst h_step_34073 hD.aux_le_lem_5419 (by positivity) he1 h_step_3908
  have h_step_24901 : ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X → ∀ P ∈ ω.S, ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2068 (aux_sym_358 S) E (aux_sym_1850 X) := by
    intro X hX P hP
    obtain ⟨E, hE⟩ := aux_lem_4050 (m := (P : ℕ) ^ n) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (h_step_34073 ()).2 P hP
    have h_step_14798 : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have h_step_51406 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold aux_sym_358
    rw [inv_pow, div_le_iff₀ h_step_27044]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ h_step_14798.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h_step_51406 h_step_14798.le]) (inv_nonneg.2 h_step_14798.le)
  obtain ⟨ζ⟩ := AuxNs1686.AuxStruct96.nonempty_of_zmod_log_lem (aux_lem_710 hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => aux_le_lem_7582 j _ i μ) (S := T) h_step_56121 hD.aux_le_lem_2934 hD.aux_le_lem_8851 h_step_24901 h_step_20195
  have h_step_1806 := hD.aux_sym_6813
  have h_step_29808 := hD.aux_le_lem_2080
  have aux_sym_4786 : 0 < T := by linarith
  have e : 1 / (4 * T) + 1 / (2 * T) = 3 / 4 * T⁻¹ := by field_simp; ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 aux_sym_4786.le
  have aux_sym_755 : 1 / (4 * T) = 1 / 4 * T⁻¹ := by field_simp
  obtain ⟨ζ', -⟩ := AuxNs1686.AuxStruct96.mono w ζ hD.aux_le_lem_46 hD.aux_sym_33
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end aux_sym_9833
