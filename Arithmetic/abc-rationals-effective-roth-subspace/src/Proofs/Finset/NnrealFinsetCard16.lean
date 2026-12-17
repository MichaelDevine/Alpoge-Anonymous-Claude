import Proofs.Metric.DistNnrealFinset7
import Proofs.Metric.ZmodDistExp3
import Proofs.Metric.ZmodDistNnrealLe3
import Proofs.Matrix.MatrixZmodExpLe2

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

def nnrealCardSumDef_5 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → auxDef_3536) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    CardStruct S b J t → LogStruct7 n b C S.aux_sym_9884 J t → (∀ α, z α ∈ S.sizes ∧ aux_decl_627 (Z
        α) (z α) π) →
        π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y ⌊t ^ (b + 16)⌋₊ ∧ S.AuxNs4488 y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α,
          aux_sym_127 n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      AuxNs4748 S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

private lemma aux_le_lem_5932 {J : ℝ} (aux_sym_5952 : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have h_step_35628 : 0 < J := by linarith
  set s := J ^ (-1 / 6 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg h_step_35628.le _
  have aux_sym_5406 (k : ℕ) : s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628.le]
  have aux_sym_10106 : s ^ 6 = J⁻¹ := by rw [aux_sym_5406]; norm_num [Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by rw [aux_sym_5406]; norm_num
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by rw [aux_sym_5406]; norm_num
  have h_step_6520 : s ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
    rw [aux_sym_10106]
    calc J⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) aux_sym_5952
      _ = (1 / 2) ^ 6 := by norm_num
  rw [← h2, ← h3, ← aux_sym_10106]
  have h_step_11716 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans h_step_6520
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h_step_11716 (pow_nonneg hs0 2),
      mul_le_mul_of_nonneg_left h_step_6520 (pow_nonneg hs0 2)]
  · nlinarith [mul_le_mul_of_nonneg_left h_step_6520 hs0]

private lemma sum_of_nnreal_lem_12 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, aux_sym_127 n κ (fun j => a (α, j)) * z α =
      ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [AuxNs1028.aux_sym_127, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma card_sum_of_nnreal_lem {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ :
    Type}
    [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    nnrealCardSumDef_4 S z a =
      (1 + S.aux_sym_4213) * ∑ α, aux_sym_127 n S.κ
          (fun j => a (α, j)) * z α + S.aux_sym_2456 * ∑ x, (a x : ℝ) +
        Fintype.card (σ × Fin n) * (2 * S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2) := by
  simp only [nnrealCardSumDef_4, AuxNs1028.aux_sym_127, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma aux_le_lem_4008 {t : ℝ} {K ρ b : ℕ} (ht : 20 ≤ t) (hK : (K : ℝ) ≤ t ^ 7)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 5)) : ((K * (⌈t ^ 3 * ρ⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
  have aux_sym_9449 : 0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 3 * (ρ : ℝ))
  have h2 : t ^ 3 * (ρ : ℝ) ≤ t ^ (b + 8) :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans_eq (by ring)
  have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ (by linarith) (by omega)
  push_cast
  calc (K : ℝ) * (⌈t ^ 3 * ρ⌉₊ + 1) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
        mul_le_mul hK (by linarith) (by positivity) (by positivity)
    _ = t ^ (b + 15) + 2 * t ^ 7 := by ring
    _ ≤ t ^ (b + 16) := by
        nlinarith [show t ^ (b + 16) = t * t ^ (b + 15) by ring, pow_nonneg aux_sym_9449 (b + 15)]

private lemma aux_le_lem_7193 {t J : ℝ} {b : ℕ} (ht : 1 ≤ t) (aux_sym_5952 : t ^ (10 * (b + 30)) ≤ J) :
    t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ ht (by omega)).trans aux_sym_5952
  calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    _ = J ^ (1 / 4 : ℝ) := by norm_num

private lemma aux_le_lem_391 {R : ℕ} {J : ℝ} (aux_sym_5952 : 0 ≤ J) (hR : 1 ≤ R)
    (h : (R : ℝ) ≤ J ^ (1 / 4 : ℝ)) : (R : ℝ) ^ 2 ≤ J := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  calc (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    _ = J := by rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_5952]; norm_num

private lemma aux_le_lem_5659 {t L J aux_sym_10696 s K c R : ℝ} (ht : 20 ≤ t) (hL : t ^ 20 ≤ L) (aux_sym_5952 : 0 ≤ J)
    (h_step_4123 : aux_sym_10696 ≤ L ^ 2 * J / t ^ 17) (hs0 : 0 ≤ s) (hs : s ≤ t ^ 3) (hK0 : 0 ≤ K)
    (hK : K ≤ t ^ 7) (hc : c ≤ t ^ 2) (hR : R ^ 2 ≤ J) :
    aux_sym_10696 * s + K * (2 * c * R ^ 2) ≤ L ^ 2 * J / t ^ 13 := by
  have aux_sym_9449 : 0 < t := by linarith
  set X := L ^ 2 / t ^ 14 with hX
  have h_step_8311 : t ^ 26 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  have h1 : aux_sym_10696 * s ≤ X * J :=
    calc aux_sym_10696 * s ≤ L ^ 2 * J / t ^ 17 * t ^ 3 := mul_le_mul h_step_4123 hs hs0 (by positivity)
      _ = X * J := by rw [hX]; field_simp
  have hcR : c * R ^ 2 ≤ t ^ 2 * J :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t))
  have h2 : K * (2 * c * R ^ 2) ≤ 2 * t ^ 9 * J :=
    calc K * (2 * c * R ^ 2) ≤ K * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have h_step_256 : 2 * t ^ 9 ≤ X * (t - 1) := by
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (by norm_num : 9 ≤ 26),
      pow_nonneg aux_sym_9449.le 9]
  have e : L ^ 2 * J / t ^ 13 = X * J + X * (t - 1) * J := by rw [hX]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right h_step_256 aux_sym_5952]

private lemma aux_le_lem_1742 {t L J M h : ℝ} {b : ℕ} (ht : 20 ≤ t) (aux_sym_8602 : 0 ≤ h) (hh : h ≤ 1)
    (hM : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) (h_step_14704 : 0 ≤ L) (hL : L ≤ 2 * t ^ b)
    (aux_sym_5952 : (t ^ b) ^ 2 * t ^ 7 ≤ J) (h_step_1278 : 400 ≤ J) :
    (1 + h) * M + L ^ 2 * J / t ^ 13 ≤ J ^ 3 / 2 := by
  have aux_sym_799 : 1 ≤ t := by linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have h1 : (1 + h) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ aux_sym_799)
  have hL2 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by nlinarith
  have aux_sym_393 : 8000 ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have aux_sym_4785 : 1 ≤ t ^ 4 := one_le_pow₀ aux_sym_799
  have hB : 0 ≤ (t ^ b) ^ 2 := sq_nonneg _
  have h3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (t ^ b) ^ 2 * t ^ 7 := by
    rw [show t ^ 7 = t ^ 4 * t ^ 3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 8 / 5 * t ^ 4 + 1),
      mul_le_mul_of_nonneg_left aux_sym_4785 hB,
      mul_le_mul_of_nonneg_left aux_sym_393 (mul_nonneg hB (by positivity : (0 : ℝ) ≤ t ^ 4))]
  have h4 := mul_le_mul_of_nonneg_right (h3.trans aux_sym_5952) h_step_35628
  have e : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
      (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
  nlinarith [mul_self_nonneg J]

private lemma aux_le_lem_2929 {t L s K e f tr : ℝ} (ht : 20 ≤ t) (hL : t ^ 12 ≤ L) (hs : 0 ≤ s)
    (hK0 : 0 ≤ K) (hK : K ≤ t ^ 7) (he : e ≤ L * (4 / t ^ 3 + 1 / t ^ 5)) (hf : f ≤ L / t ^ 6)
    (aux_sym_6778 : tr ≤ 3) : s * (e + f) + K * (2 + tr) ≤ L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by
  have aux_sym_9449 : 0 < t := by linarith
  have h_step_14704 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ t ^ 12).trans hL
  have hu0 : 0 ≤ 1 / t := by positivity
  have hu : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) ht
  have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
    simp only [← one_div_pow]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1 / t + (1 / t) ^ 2 ≤ 1)
      (pow_nonneg hu0 4)]
  have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show t ^ 12 = t * t ^ 11 by ring, pow_nonneg aux_sym_9449.le 11]
  have h_step_24722 : K * (2 + tr) ≤ 5 * t ^ 7 := by nlinarith
  calc s * (e + f) + K * (2 + tr) ≤ s * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add he hf) hs) h_step_24722
    _ = 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
    _ ≤ 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 4) + L / t ^ 4 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg hs h_step_14704))) h2
    _ = L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by ring

theorem aux_lem_14326 : nnrealCardSumDef_5 := by
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, aux_sym_6778, h_step_26612⟩ := aux_lem_31996 S b C J t hN hB
  have aux_sym_1982 : (n : ℝ) + 1 ≤ t := by linarith [hB.fld_2889.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_step_32704 : 20 ≤ t := by linarith [hB.fld_2889.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have aux_sym_799 : 1 ≤ t := by linarith
  have h_step_3563 {k l : ℕ} (h : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ aux_sym_799 h
  have h_step_41093 : t ^ (10 * (b + 30)) ≤ J := hB.fld_2533
  have hb20 : 20 ≤ b := hB.fld_1177
  have h_step_1278 : 400 ≤ J := by nlinarith [(h_step_3563 (by omega : 2 ≤ 10 * (b + 30))).trans h_step_41093]
  have h_step_35628 : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  set L : ℝ := (S.lam : ℝ) with h_step_47527
  have aux_sym_9303 : t ^ b ≤ L := by rw [h_step_47527, hN.lam]; exact Nat.le_ceil _
  have hL2 : L ≤ t ^ b + 1 := by
    rw [h_step_47527, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr (x) : ⌈(a x : ℝ) * S.aux_sym_9537⌉₊ + 1 ≤ ⌈t ^ 3 * (S.aux_sym_9537 : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ t ^ 3 :=
      (Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
    gcongr
  have hKr := aux_le_lem_4008 h_step_32704 hK hN.aux_sym_9537
  have h_step_51115 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.aux_sym_9537 : ℝ)⌉₊ + 1) ≤ S.aux_sym_1745 := by
    rw [hN.aux_sym_1745]; exact Nat.le_floor (hKr.trans (aux_le_lem_7193 aux_sym_799 h_step_41093))
  have h_step_2108 : (S.aux_sym_1745 : ℝ) ^ 2 ≤ J := aux_le_lem_391 h_step_35628.le S.fld_1139
    (by rw [hN.aux_sym_1745]; exact Nat.floor_le (Real.rpow_nonneg h_step_35628.le _))
  obtain ⟨h_step_51520, h_step_12090⟩ := aux_le_lem_5932 (J := J) (by linarith)
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ (Real.rpow_nonneg h_step_35628.le _)
  have aux_sym_2439 : 0 ≤ S.fld_2872 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [hN.fld_2872.1, le_max_right π 0, Real.rpow_nonneg h_step_35628.le (-1 / 3 : ℝ)]
  have aux_sym_1386 : S.fld_2872 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) :=
      by linarith [hN.fld_2872.2]
  obtain ⟨y, aux_sym_7634, h_step_20368, hD, h_step_10557⟩ := aux_lem_15739 S Z z (max π 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr h_step_51115 (by linarith)
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound : nnrealCardSumDef_4 S z a ≤
      (1 + 3 / √t) * ∑ α, aux_sym_127 n S.κ (fun j => a (α, j)) * z α + L ^ 2 * J / t ^ 13 := by
    rw [card_sum_of_nnreal_lem, hN.aux_sym_4213, add_assoc]
    gcongr
    exact aux_le_lem_5659 h_step_32704 ((h_step_3563 hb20).trans aux_sym_9303) h_step_35628.le hN.aux_sym_2456.2 ha0 ha
      (Nat.cast_nonneg _) hK hN.aux_sym_9884 h_step_2108
  have hM : ∑ α, aux_sym_127 n S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [sum_of_nnreal_lem_12]
    calc _ ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast x.2.isLt
            linarith
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.aux_sym_406.2.1.trans hN.aux_sym_406.2.2.2) S.fld_2906
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : nnrealCardSumDef_4 S z a ≤ J ^ 3 / 2 := by
    have h_step_47151 : L ≤ 2 * t ^ b := by linarith [one_le_pow₀ (n := b) aux_sym_799]
    have h_step_29992 : (t ^ b) ^ 2 * t ^ 7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (h_step_3563 (by omega)).trans h_step_41093
    exact hbound.trans (aux_le_lem_1742 h_step_32704 (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) h_step_47151 h_step_29992 h_step_1278)
  refine ⟨y, aux_sym_7634, h_step_20368.mono (Nat.le_floor hKr), ⟨aux_sym_7634, h_step_20368.mono h_step_51115, ?_⟩,
    hD.trans hbound, aux_lem_9148 S Z _ y _ _ _ _ _ _ h_step_10557 ?_ le_rfl ?_⟩
  · rw [hN.aux_sym_8016]; linarith [pow_pos h_step_35628 3]
  · have h_step_54292 : J ^ (-7 / 8 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [← Finset.sum_div]
    exact aux_le_lem_2929 h_step_32704 ((h_step_3563 (by omega)).trans aux_sym_9303) ha0 (Nat.cast_nonneg _) hK hN.aux_sym_3221
      (h_step_26612 _ aux_sym_2439 aux_sym_1386)
      (aux_sym_6778.trans (by linarith [h_step_54292]))
  · rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos h_step_35628 2]

end aux_sym_4781.AuxNs6801
