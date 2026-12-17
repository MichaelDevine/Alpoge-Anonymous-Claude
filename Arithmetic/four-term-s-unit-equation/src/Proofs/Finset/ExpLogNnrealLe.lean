import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96

theorem exp_le_lem_276 {J t k x : ℝ} (aux_sym_5952 : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (aux_sym_4200 : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h_step_35628 : 0 < J := by linarith
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_5952
  have aux_sym_8999 : 0 ≤ J⁻¹ := inv_nonneg.2 h_step_35628.le
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (by norm_num)
  have e0 := (Real.exp_pos (-t)).le
  calc k * Real.exp x ≤ t * Real.exp x := mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le
    _ ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul aux_sym_4200 aux_sym_4200 e0 aux_sym_8999) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

theorem le_of_exp_lem_38 {J : ℝ} (aux_sym_5952 : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h_step_35628 : 0 < J := by linarith
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  rw [e]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h_step_35628, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [h32]
  nlinarith

theorem log_le_of_exp_lem_23 {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (aux_sym_6640 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (h_step_38790 : t ^ 30 ≤ J ^ (1 / 10 : ℝ)) (aux_sym_4200 : Real.exp (-t) ≤ J⁻¹)
    (aux_sym_5952 : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have h_step_35628 : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have h_step_34225 : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628.le]
    norm_num
  have aux_sym_799 : 1 ≤ t := by linarith
  have aux_sym_4050 : t ^ 2 ≤ w := (pow_le_pow_right₀ aux_sym_799 (by norm_num)).trans h_step_38790
  have hw1 : 1 ≤ w := (one_le_pow₀ aux_sym_799).trans aux_sym_4050
  have h_step_53267 : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp h_step_35628]
    rw [Real.exp_neg] at aux_sym_4200
    exact (inv_le_inv₀ (Real.exp_pos t) h_step_35628).1 aux_sym_4200
  rcases Nat.eq_zero_or_pos X with h_step_54353 | h_step_24650
  · subst h_step_54353
    have e : (186 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((0 : ℕ) : ℝ)) = 0 := by simp
    linarith
  have h_step_12079 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast h_step_24650
  have h_step_27673 : (1 : ℝ) ≤ 2 * k * X := by nlinarith
  have a1 : 2 * (k : ℝ) ≤ t * t := by nlinarith
  have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul a1 hX (Nat.cast_nonneg _) (by positivity)
  have a3 : t * t * w ≤ w * w := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have aux_sym_6438 : w * w ≤ w ^ 10 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hw1 (by norm_num)
  have aux_sym_5417 : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by linarith) (by rw [h_step_34225]; linarith)).trans h_step_53267
  have h_step_46413 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg h_step_27673
  have h_step_26903 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ 186 * w ^ 2 * t :=
        mul_le_mul (by linarith) aux_sym_5417 h_step_46413 (by positivity)
    _ ≤ t * w ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg w)) (by linarith)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right aux_sym_4050 (sq_nonneg w)
    _ ≤ w ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hw1 (by norm_num)
    _ = J := h_step_34225.symm


namespace aux_sym_190
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : aux_sym_190 d n}

theorem aux_le_lem_627 (h : K.AuxNs2514) (aux_sym_6910 : (K.Q : ℝ) ^ 61 ≤ K.lam) (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.aux_sym_5656 60 + 1 + K.S.lam * √(n / K.k) ≤ 2 * K.aux_sym_5656 60 := by
  have h_step_17701 : 1 ≤ K.aux_sym_5656 61 := (one_le_div (h.aux_lt_lem_883 61)).2 aux_sym_6910
  have m := h.aux_le_lem_760 (i := 60) (j := 61) (by norm_num)
  have hQ := h.aux_lt_lem_883 120
  have h_step_14821 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) := div_pos one_pos (mul_pos (by norm_num) (h.aux_lt_lem_883 60))
  have hsq : (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) := by ring
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [hsq, hk, div_le_div_iff₀ (h.aux_lt_lem_883 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.aux_le_lem_7795 (mul_le_mul_of_nonneg_right h.aux_le_lem_3416 hQ.le) (mul_pos (by norm_num) hQ).le h.aux_lt_lem_1298.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq h_step_14821.le)
  have hl : K.S.lam * √((n : ℝ) / K.k) ≤ K.aux_sym_5656 60 / 10 := by
    calc K.S.lam * √((n : ℝ) / K.k) ≤ K.S.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.aux_sym_9855.le
      _ = K.aux_sym_5656 60 / 10 := by simp only [aux_sym_190.aux_sym_5656]; ring
  linarith

end aux_sym_190

theorem aux_lem_12293 : auxDef_9560 := by
  intro aux_sym_8572 h_step_55255 h_step_208 A d n S b C J t Q hpre
  have h_step_10826 : AuxNs430.expDef_33 := by have k := aux_sym_8572.fib; unfold AuxNs430.auxDef_11036 at k; casesm* _ ∧ _; assumption
  have aux_sym_5603 : AuxNs430.auxDef_11220 := by have k := aux_sym_8572.fib; unfold AuxNs430.auxDef_11036 at k; casesm* _ ∧ _; assumption
  have aux_sym_7634 : AuxNs430.AuxNs1387 := by have k := aux_sym_8572.fib; unfold AuxNs430.auxDef_11036 at k; casesm* _ ∧ _; assumption
  have h_step_30786 : auxDef_6257 := by have k := aux_sym_8572.rep; unfold auxDef_8072 at k; casesm* _ ∧ _; assumption
  have h_step_53304 : nnrealDef_25 := by have k := aux_sym_8572.rep; unfold auxDef_8072 at k; casesm* _ ∧ _; assumption
  have hNF : AuxNs430.nnrealSumDef_7 := aux_sym_8572.aux_sym_6726
  have h_step_17493 : AuxNs124.aux_sym_10324 := aux_sym_8572.exact.aux_sym_6327
  have hN := h_step_208 S b C J t Q hpre
  obtain ⟨h_step_42167, h_step_3404, -, htJ, aux_sym_4200⟩ := h_step_55255 S b C J t Q hpre
  set K := auxDef_14240 S b J t Q with hK
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) hpre.fld_374 : 1 ≤ Q)
  have h_step_40429 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi => (pow_le_pow_right₀ h_step_8187 hi).trans hpre.fld_360
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have h_step_53081 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by show ((Q ^ 122 : ℕ) : ℝ) = _; push_cast; rfl
  have aux_sym_7550 : (K.k : ℝ) ≤ t := h_step_53081 ▸ h_step_40429 122 (by norm_num)
  have aux_sym_969 : 2 ≤ K.k := hN.nodes.1
  have h_step_17142 : 0 < K.k := by omega
  have h_step_23533 : (Q : ℝ) ^ 60 ≤ J := hN.aux_sym_1946
  have hJ1 : (1 : ℝ) ≤ J := (one_le_pow₀ h_step_8187).trans h_step_23533
  have h_step_45018 : (9 : ℝ) ≤ J := by
    have h_step_40367 : (100 : ℝ) ≤ Q := by exact_mod_cast hpre.fld_374
    have := pow_le_pow_right₀ h_step_8187 (by norm_num : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  have h_step_14731 : (K.Q : ℝ) ^ 61 ≤ K.lam :=
    (h_step_40429 61 (by norm_num)).trans ((le_self_pow₀ aux_sym_799 (by norm_num)).trans h_step_3404)
  intro σ _ _ Z z α γ a y aux_sym_7472
  have hfin : A.AuxNs1526 y := aux_sym_7472.aux_sym_5381.1.1
  obtain ⟨F⟩ := h_step_10826 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 aux_sym_7472.aux_sym_662 aux_sym_7472.ne
    (fun v w e => Fin.ext (by simpa using e))
    (fun v => by
      have := v.isLt
      rw [abs_of_nonneg (by positivity)]
      omega)
    h_step_17142 hfin aux_sym_7472.aux_sym_5339.1
  have h_step_6258 : ∀ s : ℕ, F.AuxNs149 (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.aux_sym_347 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := by
      have aux_sym_3898 : z γ + t ^ 2 ≤ z α := aux_sym_7472.aux_sym_10411
      exact exp_le_lem_276 hJ1 (by linarith) aux_sym_7550 aux_sym_4200 (by linarith)
    have h_step_43670 : ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := le_of_exp_lem_38 h_step_45018 s hs
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      aux_sym_7472.sum.trans ((h_step_40429 28 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num)))
    have h_step_4333 : (K.k : ℝ) ≤ t ^ 9 := aux_sym_7550.trans (le_self_pow₀ aux_sym_799 (by norm_num))
    have h_step_23066 : (K.k : ℝ) ≤ t ^ 10 := aux_sym_7550.trans (le_self_pow₀ aux_sym_799 (by norm_num))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    obtain ⟨-, hD, -, hrep⟩ := hNF F S b C J t a _ _ _ (-(s : ℤ), 1) hpre.num hpre.aux_sym_7269 hpre.aux_sym_974 aux_sym_7472.ne
      aux_sym_7472.aux_sym_662.1 hfin aux_sym_7472.aux_sym_5381.2 hsum aux_sym_7472.aux_sym_3428 ⟨h_step_17142, h_step_4333⟩ h_step_23066 hρ aux_sym_7472.aux_sym_5339.2 (h_step_6258 s) h_step_43670
    have fib := aux_sym_7634 F S (-(s : ℤ), 1) hfin (h_step_6258 s)
    have h2 := h_step_53304 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_step_17142.ne' : (K.k : ℝ≥0) ≠ 0)] at h2
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · show J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      have := sq_nonneg J
      push_cast
      linarith
    · refine h_step_30786 S _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (aux_sym_190.aux_le_lem_627 hN h_step_14731 h_step_53081) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · have h_step_1224 : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        show ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith
  · have aux_sym_543 : F.E.aux_sym_10349 (0, 1) := by simpa [aux_sym_154] using aux_sym_5603 F (0, 1) (by simpa using h_step_6258 0)
    have h_step_2333 : F.E.aux_sym_10349 (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [aux_sym_154] using aux_sym_5603 F _ (h_step_6258 s)
    obtain ⟨c, hc1, aux_sym_514, hc3⟩ := h_step_17493 A d K.k F.E (-(s : ℤ)) u G L a₀ aux_sym_969 (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2  hu)) aux_sym_543 h_step_2333 hL
    refine ⟨c, hc1, aux_sym_514, ?_⟩
    have e0 : F.aux_sym_347 (-((0 : ℕ) : ℤ),     1) = F.E.aux_sym_347 (0, 1) := by simp [AuxNs430.aux_sym_2482.aux_sym_347, aux_sym_154]
    have aux_sym_4847 : F.aux_sym_347 (-(s : ℤ), 1) = F.E.aux_sym_347 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [AuxNs430.aux_sym_2482.aux_sym_347, aux_sym_154, Int.cast_one]
    show (L : ℝ) * AuxNs1675.logSumDef_29 A u G     ((F.aux_sym_347 (-((0 : ℕ) : ℤ), 1)).step c)
        ((F.aux_sym_347 (-(s : ℤ), 1)).step      ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (F.aux_sym_347 (-((0 : ℕ) : ℤ), 1)) + K.J
    rw [e0, aux_sym_4847]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.aux_sym_5829 v]
      exact d.aux_eq_lem_5493 (F.g v) hfin
    have h_step_10213 : F.E.aux_sym_5734 = K.k * K.ρ₀ := by
      simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
      have h1 : K.k * K.ρ₀ ≤ K.ρ := hN.nodes.2.1
      have h2 : (K.ρ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      exact (Nat.cast_le.2 h1).trans h2
    have h_step_38790 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ aux_sym_799 (by omega)).trans htJ
    have htail := log_le_of_exp_lem_23 (by linarith) h_step_17142 aux_sym_7550 hX h_step_38790 aux_sym_4200 hJ1
    have h_step_24797 : K.J = J := rfl
    unfold AuxNs124.aux_sym_953
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_step_10213, F.aux_sym_7207, h_step_24797]
    linarith

end aux_sym_5167.E.AuxStruct286
