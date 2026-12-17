import Proofs.Finset.TraceExpNnrealEq
import Proofs.General.Nnreal23
import Proofs.General.AuxLemmas1317
import Proofs.General.Nnreal25

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem exp_le_lem_276 {J t k x : ℝ} (aux_sym_5952 : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (aux_sym_4200 : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have e0 := (Real.exp_pos (-t)).le
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) e0
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_5952
  have aux_sym_8999 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (by norm_num)
  calc k * Real.exp x ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) :=
        mul_le_mul hk h1 (Real.exp_pos x).le (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul aux_sym_4200 aux_sym_4200 e0 aux_sym_8999) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

private theorem le_of_exp_lem_38 {J : ℝ} (aux_sym_5952 : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  rw [e, h32]
  nlinarith

private theorem log_le_of_exp_lem_23 {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (aux_sym_6640 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (h_step_38790 : t ^ 30 ≤ J ^ (1 / 10 : ℝ))
    (aux_sym_4200 : Real.exp (-t) ≤ J⁻¹) (aux_sym_5952 : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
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
  rcases Nat.eq_zero_or_pos X with rfl | h_step_24650
  · simpa using h_step_35628.le
  have h_step_12079 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast h_step_24650
  have h_step_21392 : 2 * (k : ℝ) * X ≤ w ^ 10 := by
    have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul (by nlinarith) hX (by positivity)
      (by positivity)
    have aux_sym_6438 : w ^ 2 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
    nlinarith
  have aux_sym_5417 : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by positivity) (h_step_34225 ▸ h_step_21392)).trans h_step_53267
  have h_step_46413 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg (by nlinarith)
  have h_step_26903 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  have h_step_26305 : w ^ 3 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ t * w ^ 2 * t :=
        mul_le_mul (mul_le_mul ht h_step_26903 (by positivity) (by linarith)) aux_sym_5417 h_step_46413 (by positivity)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right aux_sym_4050 (sq_nonneg w)
    _ = w ^ 3 := by ring
    _ ≤ J := h_step_34225 ▸ h_step_26305

namespace AuxNs3387
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : AuxNs3387 d n}

private theorem aux_le_lem_6088 (h : K.AuxNs6394) (aux_sym_6910 : (K.Q : ℝ) ^ 61 ≤ K.auxDef_482)
    (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.auxDef_10380 60 + 1 + K.level.lam * √(n / K.k) ≤ 2 * K.auxDef_10380 60 := by
  have h_step_17701 : 1 ≤ K.auxDef_10380 61 := (one_le_div (h.aux_lt_lem_170 61)).2 aux_sym_6910
  have m := h.aux_le_lem_731 (i := 60) (j := 61) (by norm_num)
  have hQ := h.aux_lt_lem_170 120
  have h_step_14821 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) :=
    div_pos one_pos (mul_pos (by norm_num) (h.aux_lt_lem_170 60))
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [show (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) by ring, hk,
      div_le_div_iff₀ (h.aux_lt_lem_170 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.aux_le_lem_6011 (mul_le_mul_of_nonneg_right h.aux_le_lem_8344 hQ.le)
            (mul_pos (by norm_num) hQ).le h.aux_lt_lem_1298.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq h_step_14821.le)
  have hl : K.level.lam * √((n : ℝ) / K.k) ≤ K.auxDef_10380 60 / 10 := by
    calc K.level.lam * √((n : ℝ) / K.k) ≤ K.level.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.aux_lt_lem_508.le
      _ = K.auxDef_10380 60 / 10 := by simp only [auxDef_10380]; ring
  linarith

end AuxNs3387

namespace AuxNs940
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {S : AuxNs2854 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem aux_sym_9234 (h : AuxNs940 S b C J t Q) :
    (auxDef_13504 S b J t Q).expNnrealDef_3 := by
  obtain ⟨-, -, h_step_15358, aux_sym_5603, aux_sym_7634, -⟩ := AuxNs3552.aux_lem_28725
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_30786, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_53304,
    -⟩ := AuxNs6801.aux_lem_16667
  have hN := h.aux_sym_3841
  obtain ⟨h_step_42167, h_step_3404, -, htJ, aux_sym_4200⟩ := h.aux_sym_5639
  set K := auxDef_13504 S b J t Q
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) h.fld_374 : 1 ≤ Q)
  have h_step_40429 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ h_step_8187 hi).trans h.fld_360
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have h_step_53081 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, auxDef_13504]
  have aux_sym_7550 : (K.k : ℝ) ≤ t := h_step_53081 ▸ h_step_40429 122 (by norm_num)
  have aux_sym_969 : 2 ≤ K.k := hN.nodes.1
  have h_step_17142 : 0 < K.k := by omega
  have hJ1 : (1 : ℝ) ≤ J := hN.aux_le_lem_4201
  have h_step_45018 : (9 : ℝ) ≤ J := by
    have := hN.aux_sym_1946
    have := pow_le_pow_right₀ h_step_8187 (by norm_num : 1 ≤ 60)
    have : (100 : ℝ) ≤ Q := by exact_mod_cast h.fld_374
    simp only [K, auxDef_13504] at *
    linarith
  have h_step_14731 : (K.Q : ℝ) ^ 61 ≤ K.auxDef_482 :=
    (h_step_40429 61 (by norm_num)).trans ((le_self_pow₀ aux_sym_799 (by norm_num)).trans h_step_3404)
  intro σ _ _ Z z α γ a y aux_sym_7472
  have hfin : A.AuxNs1526 y := aux_sym_7472.rep.1.1
  obtain ⟨F⟩ := h_step_15358 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 aux_sym_7472.aux_sym_662
    aux_sym_7472.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    h_step_17142 hfin aux_sym_7472.aux_sym_5339.1
  have h_step_6258 : ∀ s : ℕ, F.AuxNs331 (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.aux_decl_154 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have aux_sym_3898 : z γ + t ^ 2 ≤ z α := aux_sym_7472.aux_sym_10411
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π :=
      exp_le_lem_276 hJ1 (by linarith) aux_sym_7550 aux_sym_4200 (by linarith)
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      aux_sym_7472.sum_le.trans ((h_step_40429 28 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num)))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    have h_step_4333 : (K.k : ℝ) ≤ t ^ 9 := aux_sym_7550.trans (le_self_pow₀ aux_sym_799 (by norm_num))
    have h_step_23066 : (K.k : ℝ) ≤ t ^ 10 := aux_sym_7550.trans (le_self_pow₀ aux_sym_799 (by norm_num))
    obtain ⟨-, hD, -, hrep⟩ := AuxNs3552.aux_lem_11736 F S b C J t a _ _ _ (-(s : ℤ), 1) h.num h.aux_sym_7269
        h.aux_sym_974
      aux_sym_7472.ne aux_sym_7472.aux_sym_662.1 hfin aux_sym_7472.rep.2 hsum aux_sym_7472.aux_sym_10025
      ⟨h_step_17142, h_step_4333⟩ h_step_23066 hρ aux_sym_7472.aux_sym_5339.2 (h_step_6258 s) (le_of_exp_lem_38 h_step_45018 s hs)
    have fib := aux_sym_7634 F S (-(s : ℤ), 1) hfin (h_step_6258 s)
    have h_step_30158 := h_step_53304 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_step_17142.ne' : (K.k : ℝ≥0) ≠ 0)] at h_step_30158
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine h_step_30786 S _ _ _ _ _ _ _ _ _ h_step_30158 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left
          (AuxNs3387.aux_le_lem_6088 hN h_step_14731 h_step_53081) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · have aux_sym_543 : F.aux_sym_2742.aux_sym_10349 (0, 1) := by simpa [aux_sym_154] using aux_sym_5603 F (0, 1) (by simpa using h_step_6258 0)
    have h_step_2333 : F.aux_sym_2742.aux_sym_10349 (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [aux_sym_154] using aux_sym_5603 F _ (h_step_6258 s)
    obtain ⟨c, hc1, aux_sym_514, hc3⟩ := AuxNs4466.aux_lem_27171.fld_1199 A d K.k F.aux_sym_2742 (-(s : ℤ)) u G
        L a₀ aux_sym_969 (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2        hu)) aux_sym_543 h_step_2333 hL
    refine ⟨c, hc1, aux_sym_514, ?_⟩
    have e0 : F.aux_decl_154 (-((0 : ℕ) : ℤ), 1)        = F.aux_sym_2742.aux_sym_347 (0, 1) :=
        by simp [AuxNs3552.AuxNs6612.aux_decl_154,          aux_sym_154]
    have aux_sym_4847 : F.aux_decl_154 (-(s : ℤ), 1) = F.aux_sym_2742.aux_sym_347 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [AuxNs3552.AuxNs6612.aux_decl_154,          aux_sym_154, Int.cast_one]
    dsimp only
    rw [e0, aux_sym_4847]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.aux_sym_2742.z v) = d.D y := fun v => by
      rw [F.fld_1619 v]
      exact d.aux_eq_lem_5493 (F.translation v) hfin
    have h_step_10213 : F.aux_sym_2742.aux_sym_5734 = K.k * K.ρ₀ := by
      simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, F.aux_sym_3438, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      (Nat.cast_le.2 hN.nodes.2.1).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have h_step_38790 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ aux_sym_799 (by omega)).trans htJ
    have htail := log_le_of_exp_lem_23 (by linarith) h_step_17142 aux_sym_7550 hX h_step_38790 aux_sym_4200 hJ1
    have h_step_24797 : K.J = J := rfl
    unfold AuxNs4466.logSumDef_19
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_step_10213,
      F.aux_sym_7207, h_step_24797]
    linarith

end AuxNs940

end aux_sym_4781.AuxStruct286
