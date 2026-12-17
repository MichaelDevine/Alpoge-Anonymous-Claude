module
public import Proofs.Polynomial.PolyComplexNorm4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial aux_sym_5167.AuxNs6011

namespace AuxNs1773

private def polyCoeffDef_21 (g G : ℤ[X]) : Prop := ∀ i, |g.coeff i| ≤ G.coeff i

private def polyCoeffDef_38 (G : ℤ[X]) : Prop := ∀ i, 0 ≤ G.coeff i

private lemma of_poly_lem_261 {G H : ℤ[X]} (hG : polyCoeffDef_38 G) (hH : polyCoeffDef_38 H) : polyCoeffDef_38 (G * H) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hG _) (hH _)

private lemma of_poly_lem_245 {g h G H : ℤ[X]} (hg : polyCoeffDef_21 g G) (hh : polyCoeffDef_21 h H) :
    polyCoeffDef_21 (g * h) (G * H) := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hg _) (hh _) (abs_nonneg _) ((abs_nonneg _).trans (hg _))

private lemma of_poly_lem_279 {g h G H : ℤ[X]} (hg : polyCoeffDef_21 g G) (hh : polyCoeffDef_21 h H) :
    polyCoeffDef_21 (g + h) (G + H) := by
  intro k
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hg k) (hh k))

private lemma of_poly_lem_256 {g G : ℤ[X]} (c : ℤ) (hg : polyCoeffDef_21 g G) : polyCoeffDef_21 (C c * g) (C |c| * G) := by
  intro k
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k) (abs_nonneg c)

private lemma of_poly_lem_267 {g G : ℤ[X]} (hg : polyCoeffDef_21 g G) (hG : polyCoeffDef_38 G) (n : ℕ) :
    polyCoeffDef_21 (g ^ n) (G ^ n) ∧ polyCoeffDef_38 (G ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    · simp only [pow_zero, coeff_one]
      split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨of_poly_lem_245 ih.1 hg, of_poly_lem_261 ih.2 hG⟩

private lemma aux_lem_5731 {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    polyCoeffDef_21 (X + C s) (X + C (W : ℤ)) ∧ polyCoeffDef_38 (X + C (W : ℤ)) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all

private def polyFinsetCoeffDef_8 (f : ℤ[X]) (W : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C |f.coeff i| * (X + C (W : ℤ)) ^ i

private lemma of_poly_lem_294 {f : ℤ[X]} {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    polyCoeffDef_21 (f.comp (X + C s)) (polyFinsetCoeffDef_8 f W) ∧ polyCoeffDef_38 (polyFinsetCoeffDef_8 f W) := by
  obtain ⟨hm, hn⟩ := aux_lem_5731 hs
  have hf : f.comp (X + C s) = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * (X + C s) ^ i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [sum_comp]
  rw [hf, polyFinsetCoeffDef_8]
  induction Finset.range (f.natDegree + 1) using Finset.induction_on with
  | empty => exact ⟨fun k => by simp, fun k => by simp⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨hp, hq⟩ := of_poly_lem_267 hm hn a
    refine ⟨of_poly_lem_279 (of_poly_lem_256 _ hp) ih.1, fun k => ?_⟩
    rw [coeff_add, coeff_C_mul]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (hq k)) (ih.2 k)

private lemma card_of_poly_finset_lem {f : ℤ[X]} {S : Finset ℤ} {W : ℕ} (hS : ∀ s ∈ S, |s| ≤ W) :
    polyCoeffDef_21 (prodDef_37 f S) (polyFinsetCoeffDef_8 f W ^ S.card) := by
  unfold prodDef_37
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have h1 := of_poly_lem_294 (f := f) (hS a (Finset.mem_insert_self a t))
    exact of_poly_lem_245 h1.1 (ih fun s hs => hS s (Finset.mem_insert_of_mem hs))

private lemma coeff_eval_le_lem {G : ℤ[X]} (hG : polyCoeffDef_38 G) (k : ℕ) : G.coeff k ≤ G.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ G.natDegree
  · exact Finset.single_le_sum (fun i _ => hG i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
    exact Finset.sum_nonneg fun i _ => hG i

private lemma poly_finset_le_lem_10 (f : ℤ[X]) (W : ℕ) :
    (polyFinsetCoeffDef_8 f W).eval 1 ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree := by
  rw [polyFinsetCoeffDef_8, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    (abs_nonneg _)

private lemma poly_finset_le_of_card_lem (f : ℤ[X]) {J : ℕ} {S : Finset ℤ} {W : ℕ} (aux_sym_5952 : S.card ≤ J)
    (hS : ∀ s ∈ S, |s| ≤ W) (k : ℕ) :
    |(prodDef_37 f S).coeff k| ≤
      (max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree) ^ J := by
  set H := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  have hW : (1 : ℤ) ≤ (1 + (W : ℤ)) ^ f.natDegree := one_le_pow₀ (by omega)
  have hB : 1 ≤ H * (1 + (W : ℤ)) ^ f.natDegree := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hW
  have hn := (of_poly_lem_294 (f := f) (s := 0) (W := W) (by simp)).2
  have h0 : 0 ≤ (polyFinsetCoeffDef_8 f W).eval 1 :=
    (hn 0).trans (coeff_eval_le_lem hn 0)
  refine (card_of_poly_finset_lem hS k).trans ((coeff_eval_le_lem (of_poly_lem_267
    (of_poly_lem_294 (f := f) (s := 0) (W := W) (by simp)).1 hn S.card).2 k).trans ?_)
  rw [eval_pow]
  calc (polyFinsetCoeffDef_8 f W).eval 1 ^ S.card ≤ (H * (1 + (W : ℤ)) ^ f.natDegree) ^ S.card :=
        pow_le_pow_left₀ h0 ((poly_finset_le_lem_10 f W).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _
    _ ≤ _ := pow_le_pow_right₀ hB aux_sym_5952

private lemma poly_finset_le_lem_11 {f : ℤ[X]} {H : ℕ} (hf : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) ≤ (((f.natDegree + 1) * (H + 1) : ℕ) : ℤ) := by
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| ≤ ((f.natDegree + 1 : ℕ) : ℤ) * (H : ℤ) := by
    calc ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), (H : ℤ) := Finset.sum_le_sum fun i _ => hf i
      _ = ((f.natDegree + 1 : ℕ) : ℤ) * (H : ℤ) := by simp
  have h0 : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
  have h1 : (0 : ℤ) ≤ (H : ℤ) := by positivity
  refine max_le ?_ (hsum.trans ?_) <;> push_cast <;> nlinarith

end AuxNs1773

open AuxNs1773 in
theorem aux_lem_2313 : AuxNs1773 := by
  intro f H J hf S W aux_sym_5952 hS k
  set B := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  have hk := poly_finset_le_of_card_lem f aux_sym_5952 hS k
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast le_max_left _ _
  have h_step_35973 : (B : ℝ) ≤ (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
    exact_mod_cast poly_finset_le_lem_11 hf
  have hW : (1 : ℝ) ≤ 1 + W := by simp
  have aux_sym_5406 : (1 : ℝ) ≤ ((B : ℝ) * (1 + W) ^ f.natDegree) ^ J :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hW))
  have hmax : max 1 |((prodDef_37 f S).coeff k : ℝ)| ≤ ((B : ℝ) * (1 + W) ^ f.natDegree) ^ J := by
    refine max_le aux_sym_5406 ?_
    rw [← Int.cast_abs]
    exact_mod_cast hk
  calc Real.log (max 1 |((prodDef_37 f S).coeff k : ℝ)|)
      ≤ Real.log (((B : ℝ) * (1 + W) ^ f.natDegree) ^ J) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = J * Real.log B + J * f.natDegree * Real.log (1 + W) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring
    _ ≤ J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W) := by
        gcongr

end aux_sym_5167.AuxNs6011.AuxNs3439
