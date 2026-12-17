import Proofs.Finset.TraceExpNnrealEq
import Proofs.Prime.PrimeCoprimeLogEq
import Proofs.General.Nnreal23
import Proofs.General.Nnreal25

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem aux_le_lem_6292 {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P)
    (ht : 8 * P ≤ t) (aux_sym_6910 : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) :
    2 + √(12 * R + 8) ≤ lam / P := by
  have aux_sym_799 : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have aux_sym_8993 : 0 ≤ t ^ b := by positivity
  have h_step_17156 : 1 ≤ t ^ (b + 16) := one_le_pow₀ aux_sym_799
  have hsq : t ^ (b + 16) * t ^ 4 ≤ t ^ b * t ^ b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ aux_sym_799 (by omega)
  have h2 : (8 * P) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    nlinarith [mul_le_mul h2 h2 (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hP : 1 ≤ P ^ 2) (sq_nonneg P)]
  have h_step_34892 : (12 * R + 8) * (2 * P) ^ 2 ≤ lam ^ 2 := by
    have h5 : t ^ b * t ^ b ≤ lam * lam := mul_le_mul aux_sym_6910 aux_sym_6910 aux_sym_8993 (aux_sym_8993.trans aux_sym_6910)
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ t ^ (b + 16))]
  have hs : √(12 * R + 8) ≤ lam / (2 * P) :=
    Real.sqrt_le_iff.2 ⟨by have := aux_sym_8993.trans aux_sym_6910; positivity,
      by rw [div_pow, le_div_iff₀ (by positivity)]; exact h_step_34892⟩
  have hl : 2 ≤ lam / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [le_self_pow₀ aux_sym_799 (by omega : b ≠ 0)]
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem aux_le_lem_7318 {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k)
    (hnk : n * (4 * P ^ 2) ≤ k) (aux_sym_6910 : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h1 : lam * √(n / k) ≤ lam / (2 * P) :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans_eq (mul_one_div _ _)
  have h2 : 1 ≤ lam / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem aux_le_lem_4485 {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R)
    (hR : 0 ≤ R) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a : 0 ≤ 4 * m * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ a, mul_le_mul_of_nonneg_left hm a,
      mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * m ^ 2 * (R + 1))]
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hsq : √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * √(12 * R + 8) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith⟩
  nlinarith

private theorem exp_le_lem_266 {t J H x : ℝ} (ht : 4000 ≤ t) (aux_sym_5952 : 1 ≤ J)
    (aux_sym_4200 : Real.exp (-t) ≤ J⁻¹) (hH : H ≤ t) (hx : x ≤ -t ^ 2) :
    H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (by norm_num)
  linarith

private theorem le_of_exp_lem_11 {u : ℕ} {J : ℝ} (aux_sym_5952 : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (by norm_num)

namespace AuxNs940
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {S : AuxNs2854 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem aux_sym_5227 (h : AuxNs940 S b C J t Q) :
    (auxDef_13504 S b J t Q).distExpNnrealDef := by
  obtain ⟨-, -, h_step_15358, -, aux_sym_7634, -, -, h_step_49494, -⟩ := AuxNs3552.aux_lem_28725
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_30786, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_53304,
    -⟩ := AuxNs6801.aux_lem_16667
  obtain ⟨-, -, -, -, -, -, -, h_step_36331, -, -, -, -, h_step_36270, -⟩ := aux_lem_15950
  have hN := h.aux_sym_3841
  obtain ⟨h_step_42167, -, -, -, aux_sym_4200⟩ := h.aux_sym_5639
  set K := auxDef_13504 S b J t Q
  have h_step_53575 : (100 : ℝ) ≤ Q := hN.aux_le_lem_8344
  have h_step_8187 : (1 : ℝ) ≤ Q := by linarith
  have h_step_8210 : (0 : ℝ) < (Q : ℝ) ^ 60 := by positivity
  have h_step_40429 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ h_step_8187 hi).trans h.fld_360
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have h_step_53081 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, auxDef_13504]
  have aux_sym_7550 : (K.k : ℝ) ≤ t := h_step_53081 ▸ h_step_40429 122 (by norm_num)
  have aux_sym_969 : 2 ≤ K.k := hN.nodes.1
  have h_step_17142 : 0 < K.k := by omega
  have aux_sym_6640 : (1 : ℝ) ≤ K.k := by exact_mod_cast h_step_17142
  have hJ1 : (1 : ℝ) ≤ J := hN.aux_le_lem_4201
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have aux_sym_6910 : t ^ b ≤ K.auxDef_482 := by
    change t ^ b ≤ (S.lam : ℝ)
    rw [h.num.lam]
    exact Nat.le_ceil _
  have hE : K.auxDef_10380 60 = K.auxDef_482 / (Q : ℝ) ^ 60 := rfl
  have h_step_21241 : 8 * (Q : ℝ) ^ 60 ≤ t := by
    have e : (Q : ℝ) ^ 61 = (Q : ℝ) ^ 60 * Q := by ring
    nlinarith [h_step_40429 61 (by norm_num)]
  have h_step_2030 : 2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.auxDef_10380 60 :=
    hE ▸ aux_le_lem_6292 h.aux_sym_7269.fld_1177 (one_le_pow₀ h_step_8187) h_step_21241 aux_sym_6910 hρ
  have h_step_1806 : K.auxDef_10380 60 + 1 + K.auxDef_482 * √(n / K.k) ≤ 2 * K.auxDef_10380 60 := by
    have hnk : (n : ℝ) * (4 * ((Q : ℝ) ^ 60) ^ 2) ≤ K.k := by
      have hn : (n : ℝ) ≤ Q := hN.aux_le_lem_6011
      have h_step_17247 : (0 : ℝ) < (Q : ℝ) ^ 120 := by positivity
      rw [h_step_53081, show ((Q : ℝ) ^ 60) ^ 2 = (Q : ℝ) ^ 120 by ring,
        show (Q : ℝ) ^ 122 = (Q : ℝ) ^ 120 * (Q * Q) by ring]
      nlinarith [mul_le_mul hn (by linarith : (4 : ℝ) ≤ Q) (by norm_num) (by linarith)]
    have aux_sym_8993 : t ≤ t ^ b := le_self_pow₀ aux_sym_799 (by have := h.aux_sym_7269.fld_1177; omega)
    have h2 : 2 * (Q : ℝ) ^ 60 ≤ K.auxDef_482 := by linarith
    have := aux_le_lem_7318 h_step_8210 (by positivity) hnk h2
    rw [hE]
    linarith
  intro σ _ _ Z z α γ a y aux_sym_7472
  have hfin : A.AuxNs1526 y := aux_sym_7472.rep.1.1
  obtain ⟨F⟩ := h_step_15358 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0 aux_sym_7472.aux_sym_662
    aux_sym_7472.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) h_step_17142 hfin aux_sym_7472.aux_sym_5339.1
  have h_step_6258 : ∀ u : ℕ, F.AuxNs331 ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    aux_sym_7472.sum_le.trans ((h_step_40429 28 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num)))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    AuxNs3552.aux_lem_11736 F S b C J t a _ _ _ ((u : ℤ), 1) h.num h.aux_sym_7269 h.aux_sym_974 aux_sym_7472.ne aux_sym_7472.aux_sym_662.1 hfin
      aux_sym_7472.rep.2 hsum aux_sym_7472.aux_sym_10025 ⟨h_step_17142, aux_sym_7550.trans (le_self_pow₀ aux_sym_799 (by norm_num))⟩
      (aux_sym_7550.trans (le_self_pow₀ aux_sym_799 (by norm_num))) hρ aux_sym_7472.aux_sym_5339.2 (h_step_6258 u) (le_of_exp_lem_11 hJ1 hu)
  refine ⟨fun u => F.aux_decl_154 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have aux_sym_3898 : z γ - z α ≤ -t ^ 2 := by
      have := aux_sym_7472.aux_sym_10411
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := exp_le_lem_266 h_step_42167 hJ1 aux_sym_4200 aux_sym_7550 aux_sym_3898
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := aux_sym_7634 F S ((u : ℤ), 1) hfin (h_step_6258 u)
    have h_step_30158 := h_step_53304 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_step_17142.ne' : (K.k : ℝ≥0) ≠ 0)] at h_step_30158
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine h_step_30786 S _ _ _ _ _ _ _ _ _ h_step_30158 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left h_step_1806 (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, h_step_31128, h_step_24916, h_step_23036⟩ := h_step_49494 F S hfin aux_sym_969 fun v => by omega
    have h_step_25190 : F.logDef_41 S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simpa               using (Real.exp_pos J).le)).1
    have h_step_50292 := h_step_36270 S τ₀ (J ^ (3 / 2 : ℝ)) 1 h_step_31128 one_pos fun s          => (h_step_24916 s).trans h_step_25190
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith [h.aux_sym_7269.fld_979]) (le_self_pow₀ hJ1                (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : aux_sym_2804 (F.aux_decl_154 (0, 1)).aux_sym_2728 / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := AuxNs2728.aux_le_lem_2853 (aux_sym_7634 F S (0, 1) hfin (h_step_6258 0)).2.1
      push_cast at this
      linarith
    refine h_step_36331 S _ _ _ _ h_step_50292 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have aux_sym_6589 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := h_step_23036 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [aux_sym_6589, NNReal.coe_natCast] at hs
      exact hs.trans (aux_le_lem_4485 (Nat.one_le_cast.2 hm) aux_sym_6640 hX                     (Nat.cast_nonneg _) hq h_step_2030)

end AuxNs940

end aux_sym_4781.AuxStruct286
