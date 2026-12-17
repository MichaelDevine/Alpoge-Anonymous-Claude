module
public import Proofs.Measure.MeasureGaloisNumberField128
public import Proofs.Measure.MeasureGaloisNumberFieldEq26
public import Proofs.Measure.MeasureGaloisNumberFieldEq13
public import Proofs.Measure.MeasureGaloisNumberFieldInjective2
public import Proofs.Measure.MeasureGaloisNumberField94
public import Proofs.Measure.MeasureGaloisNumberFieldLe89
public import Proofs.Measure.MeasureGaloisNumberField184
public import Proofs.Measure.MeasureIntegrableIntegralMem7
public import Proofs.Measure.MeasureGaloisNumberFieldEq84
public import Proofs.Measure.MeasureGaloisNumberFieldEq98
public import Proofs.Measure.MeasureFilterDist26

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def logSumDef_24 (k H : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.AuxNs4061 k) (R : ℕ), E.H ≤ H → E.aux_sym_10349 (0, 1) → 1 ≤ R → (∀ v, aux_sym_10033.AuxNs2652 (E.z v) R) →
    h.aux_decl_136 (E.aux_sym_347 (0, 1)) ≤ ∑ v, h.aux_decl_136 (E.z v) + C * ∑ v, aux_sym_2804 (E.z v) ^ 2 + C * R * Real.log (2 * R)

def numberFieldLogSumDef_4 (k H aux_sym_4240 : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.AuxNs4061 k) (s : 𝓞 L) (R : ℕ), E.H ≤ H → NumberField.house ((s : 𝓞 L) : L) ≤ aux_sym_4240 →
    E.aux_sym_10349 (((s : 𝓞 L) : L), 1) → 1 ≤ R → (∀ v, aux_sym_10033.AuxNs2652 (E.z v) R) →
      h.aux_decl_136 (E.aux_sym_347 (((s : 𝓞 L) : L), 1)) ≤
        ∑ v, h.aux_decl_136 (E.z v) + C * ∑ v, aux_sym_2804 (E.z v) ^ 2 + C * R * Real.log (2 * R)

theorem aux_sym_192 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ logSumDef_24 h k H C := by
  obtain ⟨aux_sym_9729, h_step_2179, htop⟩ := log_le_lem_796 h k H
  obtain ⟨aux_sym_8737, hCs, hsum⟩ := log_finset_le_lem_23 h k H
  obtain ⟨Cb, h_step_8670, hbase⟩ := aux_le_lem_8187 h k H
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * aux_sym_8737 + 4 * aux_sym_9729 + 6 * aux_sym_8737 + Cb / Real.log 2, by positivity, fun E R hH h₀ hR hz => ?_⟩
  have hfin : ∀ v, h.AuxNs1526 (E.z v) := E.fin
  set ν := Nat.clog 2 R with hν
  have h_step_14898 : R ≤ 2 ^ ν := Nat.le_pow_clog (by norm_num) R
  have h_step_3500 : 2 ^ ν ≤ 2 * R := by
    by_cases hR1 : R = 1
    · subst hR1
      simp [hν]
    · have h1 : 2 ^ ν.pred < R := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hpos : ν ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at h_step_14898
        omega
      have e : ν = ν.pred + 1 := (Nat.succ_pred_eq_of_ne_zero hpos).symm
      rw [e, pow_succ]
      omega
  have h_step_27280 : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (2 ^ ν) := fun v => (hz v).mono h_step_14898
  have hzI : ∀ v, ∃ R' : ℕ, aux_sym_10033.AuxNs2652 (E.z v) R' := fun v => ⟨R, hz v⟩
  set T : ℕ → Fin k → ℝ := fun i v => ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
    (aux_sym_3844.aux_sym_6360 ((E.z v).step (a : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((E.z v).step (1 - (a : ℝ)))) with hT
  set f : ℕ → ℝ := fun i => aux_decl_102 h E (nnrealDef_59 h E.z (2 ^ i)) (2 ^ i) with hf
  have aux_sym_5024 : ∀ i, f i - aux_sym_8737 * (2 : ℝ) ^ i * ∑ v, T i v - aux_sym_8737 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      f (i + 1) := by
    intro i
    have key := hsum E hH h₀ E.z hfin hzI (2 ^ i) Nat.one_le_two_pow
    rw [show 2 * 2 ^ i = 2 ^ (i + 1) by ring] at key
    have e : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
    rw [e] at key
    exact key
  have hchain : ∀ n, f 0 - ∑ i ∈ Finset.range n,
      (aux_sym_8737 * (2 : ℝ) ^ i * ∑ v, T i v + aux_sym_8737 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) ≤ f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [aux_sym_5024 n]
  have h_step_4691 : -Cb ≤ f 0 := by
    have := hbase E hH h₀ E.z hfin
    simpa [hf] using this
  have h_step_23054 : aux_decl_228 h (nnrealDef_59 h E.z (2 ^ ν)) (2 ^ ν) = aux_decl_228 h E.z (2 ^ ν) := by
    unfold aux_decl_228 nnrealDef_59
    congr 1
    funext p
    rw [aux_sym_6440.aux_sym_7525]
    have hp : (p.2 : ℕ) < 2 * 2 ^ ν := p.2.isLt
    have hp' : ((p.2 : ℕ) : ℝ) < 2 * (2 : ℝ) ^ ν := by exact_mod_cast hp
    have c1 : ¬ (((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ -(((2 ^ ν : ℕ) : ℝ≥0) : ℝ)) := by
      push_cast
      linarith
    have c2 : ((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ (((2 ^ ν : ℕ) : ℝ≥0) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ _)]
    rw [if_neg c1, if_pos c2]
  have hfν : f ν = h.auxDef_6549 (auxDef_7742 h E E.z (2 ^ ν)) - h.auxDef_6549 (aux_decl_228 h E.z (2 ^ ν)) := by
    simp only [hf, aux_decl_102, auxDef_7742, aux_sym_9676]
    rw [h_step_23054]
  have h_step_32622 := htop E hH h₀ (2 ^ ν) Nat.one_le_two_pow h_step_27280
  have hvb := sum_eq_lem_628 h E.z hfin (2 ^ ν) h_step_27280
  set N : ℝ := ∑ v, aux_sym_2804 (E.z v) ^ 2 with hN
  have aux_sym_6804 : 0 ≤ N := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hnorm : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v ≤ 4 * N := by
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v
        = ∑ i ∈ Finset.range ν, ∑ v, (2 : ℝ) ^ i * T i v :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ v, ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * T i v := Finset.sum_comm
      _ ≤ ∑ v, 4 * aux_sym_2804 (E.z v) ^ 2 :=
          Finset.sum_le_sum fun v _ => finset_sum_le_lem_140 h (E.z v) (hfin v) ν
      _ = 4 * N := by rw [hN, Finset.mul_sum]
  have h_step_33797 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_step_47828 : ((2 : ℝ) ^ ν) ≤ 2 * R := by exact_mod_cast h_step_3500
  have h_step_17547 : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have h_step_39046 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have h_step_54353 : 0 ≤ (R : ℝ) * Real.log (2 * R) := mul_nonneg (by linarith) (by linarith)
  have h_step_54523 : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have h_step_25706 : Real.log (4 * (2 : ℝ) ^ ν) ≤ 3 * Real.log (2 * R) := by
    calc Real.log (4 * (2 : ℝ) ^ ν) ≤ Real.log (4 * (2 * R)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 2 * Real.log 2 + Real.log (2 * R) := by
          rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Real.log (2 * R) := by linarith
  have h_step_43028 : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      6 * ((R : ℝ) * Real.log (2 * R)) := by
    have h_step_17229 : 0 ≤ Real.log (4 * (2 : ℝ) ^ ν) := Real.log_nonneg (by nlinarith)
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)
        ≤ ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ ν) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.log_le_log (by positivity) ?_
          have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν :=
            pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
          linarith
      _ = (∑ i ∈ Finset.range ν, (2 : ℝ) ^ i) * Real.log (4 * (2 : ℝ) ^ ν) := by rw [Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ ν * Real.log (4 * (2 : ℝ) ^ ν) := mul_le_mul_of_nonneg_right h_step_54523 h_step_17229
      _ ≤ (2 * R) * (3 * Real.log (2 * R)) := mul_le_mul h_step_47828 h_step_25706 h_step_17229 (by linarith)
      _ = 6 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have hcast : (((2 ^ ν : ℕ) : ℝ)) = (2 : ℝ) ^ ν := by push_cast; ring
  have h_step_19322 : aux_sym_9729 * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * ((2 ^ ν : ℕ) : ℝ)) ≤ 4 * aux_sym_9729 * ((R : ℝ) * Real.log (2 * R)) := by
    rw [hcast]
    have hl : Real.log (2 * (2 : ℝ) ^ ν) ≤ 2 * Real.log (2 * R) := by
      calc Real.log (2 * (2 : ℝ) ^ ν) ≤ Real.log (2 * (2 * R)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (2 * R) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (2 * R) := by linarith
    have h_step_17229 : 0 ≤ Real.log (2 * (2 : ℝ) ^ ν) := Real.log_nonneg (by linarith)
    calc aux_sym_9729 * (2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν) = aux_sym_9729 * ((2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν)) := by ring
      _ ≤ aux_sym_9729 * ((2 * R) * (2 * Real.log (2 * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_step_47828 hl h_step_17229 (by linarith)) h_step_2179
      _ = 4 * aux_sym_9729 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have aux_sym_4348 : Cb ≤ Cb / Real.log 2 * ((R : ℝ) * Real.log (2 * R)) := by
    have h1 : Real.log 2 ≤ (R : ℝ) * Real.log (2 * R) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_7560]
    exact mul_le_mul_of_nonneg_left h1 h_step_8670
  have hc := hchain ν
  have hsplit : ∑ i ∈ Finset.range ν,
      (aux_sym_8737 * (2 : ℝ) ^ i * ∑ v, T i v + aux_sym_8737 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) =
      aux_sym_8737 * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v +
        aux_sym_8737 * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit] at hc
  have t1 := mul_le_mul_of_nonneg_left hnorm hCs
  have t2 := mul_le_mul_of_nonneg_left h_step_43028 hCs
  have aux_sym_9222 : 0 ≤ (4 * aux_sym_9729 + 6 * aux_sym_8737 + Cb / Real.log 2) * N := by positivity
  have aux_sym_8421 : 0 ≤ 4 * aux_sym_8737 * ((R : ℝ) * Real.log (2 * R)) := by positivity
  rw [hfν] at hc
  rw [hvb] at hc
  nlinarith [h_step_32622, h_step_19322, aux_sym_4348, h_step_4691, hc, t1, t2, aux_sym_9222, aux_sym_8421]

theorem aux_lem_6367 (k H aux_sym_4240 : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ numberFieldLogSumDef_4 h k H aux_sym_4240 C := by
  obtain ⟨C, hC, h_step_27897⟩ := aux_sym_192 h k (2 * H * (1 + aux_sym_4240))
  refine ⟨C, hC, fun E s R hH hs hoff hR hz => ?_⟩
  set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with h_step_12806
  have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
  set hs' := NumberField.house (s : L)
  have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
  have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have h_step_34342 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
  have h_step_5067 : (E.H : ℝ) ≤ H := by exact_mod_cast hH
  have hsr : hs' ≤ aux_sym_4240 := hs
  have aux_sym_4735 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_step_1308 : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ ((2 * H * (1 + aux_sym_4240) : ℕ) : ℝ) := by
    intro v i j
    have e : (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) = ((E.aux_sym_9587 v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
        ((E.aux_sym_9587 v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
    rw [e]
    refine (NumberField.house_add_le _ _).trans ?_
    refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
    have h1 := E.bound v i 0
    have h2 := E.bound v i 1
    have g1 := h_step_34342 0 j
    have g2 := h_step_34342 1 j
    have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
    have aux_sym_6544 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
    have m1 := NumberField.house_nonneg ((E.aux_sym_9587 v i 0 : 𝓞 L) : L)
    have aux_sym_1112 := NumberField.house_nonneg ((E.aux_sym_9587 v i 1 : 𝓞 L) : L)
    push_cast
    have h_step_8519 : (0 : ℝ) ≤ H := by linarith
    nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 aux_sym_6544 (by linarith),
      mul_le_mul h_step_5067 (by linarith : 1 + hs' ≤ 1 + (aux_sym_4240 : ℝ)) (by linarith) h_step_8519]
  have h_step_6656 : 1 ≤ 2 * H * (1 + aux_sym_4240) := by
    have := E.one_le
    have : 1 ≤ H := le_trans this hH
    nlinarith
  have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
  have h_step_18213 : E.aux_sym_10349 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
  have key := h_step_27897 (AuxNs6195.move h E γ hγ _ h_step_6656 h_step_1308) R (AuxNs6195.aux_eq_lem_5096 E γ hγ _ h_step_6656 h_step_1308).le
    (AuxNs6195.aux_sym_3615 E γ hγ _ h_step_6656 h_step_1308 h_step_18213) hR hz
  rw [AuxNs6195.eq_of_number_field_matrix_lem_6 E γ hγ _ h_step_6656 h_step_1308 h_step_18213, hcol, AuxNs6195.eq_of_number_field_matrix_lem_4] at key
  exact key

end aux_sym_10207.AuxNs214.aux_sym_7961
