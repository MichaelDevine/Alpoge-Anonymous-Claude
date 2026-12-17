module
public import Proofs.Measure.MeasurableMeasureZmod58

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {m : ℕ}

theorem nnreal_card_le_of_zmod_lem (hW : auxDef_5356) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 ((N.card : ℝ≥0) • zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ (aux_sym_9676 U) E₁ E₂ s) ^ 2 ≤
      aux_sym_6129 (aux_sym_312 p N (zmodNnrealDef_5 S n m (aux_sym_9676 U) E₁ E₂) s) ((N.card : ℝ≥0) • zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ (aux_sym_9676 U) E₁ E₂ s) := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) < (N.card : ℝ≥0) := by push_cast; linarith
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have aux_sym_3785 : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  have hε0 : (0 : ℝ) < ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_inv]; exact inv_pos.mpr aux_sym_6142
  have ha : (0 : ℝ) < ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
    lt_of_lt_of_le hε0 (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by
    have h1 := sq_pos_of_pos ha
    have h2 : (0 : ℝ) ≤ 2 * m := by positivity
    have h4 := sq_nonneg (ε : ℝ)
    linarith
  have h_step_14736 : MeasurableSet U := hU.measurableSet
  have h_step_36880 : AuxNs5741 p (aux_sym_9676 U) := of_measurable_lem_50 hW h_step_14736 hUI
  set ξ := aux_sym_312 p N (zmodNnrealDef_5 S n m (aux_sym_9676 U) E₁ E₂) s with hξ
  set A : ℝ := 12 * aux_sym_2804 ξ + 8 with hA
  apply AuxNs2241.le_of_dist_lem_24 (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t aux_sym_9449 aux_sym_799
  obtain ⟨η, Λ, hη, h_step_34015, hsub, h_step_48231⟩ := finset_sum_lt_lem_5 S.aux_sym_9678 hU hUI (pow_pos aux_sym_9449 2)
  have hI : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p := fun l hl => (hsub l hl).trans hUI
  have hPl : ∀ l ∈ Λ, AuxNs5741 p (AuxNs2241.aux_sym_2084 η l) := fun l hl => aux_lem_1550 (hI l hl)
  have h_step_4334 : AuxNs5741 p (∑ l ∈ Λ, AuxNs2241.aux_sym_2084 η l) := AuxNs5741.aux_sym_39 (t := Λ) hPl
  have h_step_18647 : aux_decl_804 p (aux_sym_9676 U) (∑ l ∈ Λ, AuxNs2241.aux_sym_2084 η l) < t ^ 2 := h_step_48231
  have hP0 : ∀ l, 0 ≤ integralPrimeNnrealDef p (AuxNs2241.aux_sym_2084 η l) (AuxNs2241.aux_sym_2084 η l) := fun l =>
    integral_nonneg fun μ => by positivity
  have h_step_16490 : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * integralPrimeNnrealDef p (AuxNs2241.aux_sym_2084 η l) (AuxNs2241.aux_sym_2084 η l) -
      A * t * integralPrimeNnrealDef p (AuxNs2241.aux_sym_2084 η l) (AuxNs2241.aux_sym_2084 η l) ≤
      aux_sym_6129 ξ (k • zmodNnrealDef_23 S n m ε (AuxNs2241.aux_sym_2084 η l) E₁ E₂ s) := by
    intro l hl
    have aux_sym_5649 := h_step_34015.par l hl
    have hle : AuxNs2241.aux_sym_2084 η l ≤ aux_sym_9676 U := AuxNs2241.aux_le_lem_7829 (hsub l hl)
    have h_step_50477 : AuxNs5741 p (aux_sym_9676 U - AuxNs2241.aux_sym_2084 η l) := AuxNs5741.aux_sym_60 h_step_36880 (hPl l hl).1
    have hsplit : zmodNnrealDef_5 S n m (aux_sym_9676 U) E₁ E₂ = fun v =>
        zmodNnrealDef_5 S n m (AuxNs2241.aux_sym_2084 η l) E₁ E₂ v ⊞₂ zmodNnrealDef_5 S n m (aux_sym_9676 U - AuxNs2241.aux_sym_2084 η l) E₁ E₂ v := by
      funext v
      rw [← eq_of_zmod_nnreal_lem_89 S (hPl l hl) h_step_50477 hm hE v, add_tsub_cancel_of_le hle]
    have h_step_7366 := sum_le_of_zmod_lem N (zmodNnrealDef_5 S n m (AuxNs2241.aux_sym_2084 η l) E₁ E₂)
      (zmodNnrealDef_5 S n m (aux_sym_9676 U - AuxNs2241.aux_sym_2084 η l) E₁ E₂) s
    rw [← hsplit, ← hξ] at h_step_7366
    have h_step_1239 : 0 ≤ ∑ v ∈ N, ∑ w ∈ N,
        aux_sym_6129 (zmodNnrealDef_5 S n m (AuxNs2241.aux_sym_2084 η l) E₁ E₂ w) (zmodNnrealDef_5 S n m (aux_sym_9676 U - AuxNs2241.aux_sym_2084 η l) E₁ E₂ v) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => le_of_zmod_nnreal_lem_26 S (hPl l hl) h_step_50477 hm hE w v
    have h_step_42453 : dist (aux_sym_312 p N (zmodNnrealDef_5 S n m (AuxNs2241.aux_sym_2084 η l) E₁ E₂) s)
        (k • zmodNnrealDef_23 S n m ε (AuxNs2241.aux_sym_2084 η l) E₁ E₂ s) ≤ lo η l * (η * √(2 * aux_sym_197 η)) :=
      dist_nnreal_le_of_zmod_lem_8 S aux_sym_5649 (hI l hl) hm hk hE s
    have key := AuxNs2241.le_of_dist_lem_2 (u := ξ) (by linarith) h_step_42453
    have h_step_1806 := AuxNs2241.aux_le_lem_4976 aux_sym_5649 aux_sym_9449 aux_sym_799 hη.le
    have h_step_40688 : 0 ≤ aux_sym_197 η := by
      rw [← aux_sym_5649.integral_eq_lem_21.1]
      exact integral_nonneg fun μ => by positivity
    have h_step_54627 : 0 ≤ lo η l := by
      unfold lo
      exact mul_nonneg (by linarith [aux_sym_5649.aux_decl_269]) (by linarith [aux_sym_5649.aux_sym_2271])
    have h_step_22352 : lo η l ≤ l := by
      unfold lo
      nlinarith [aux_sym_5649.aux_decl_269, aux_sym_5649.aux_sym_5940]
    have aux_sym_6035 : 0 ≤ lo η l * (η * √(2 * aux_sym_197 η)) :=
      mul_nonneg h_step_54627 (mul_nonneg aux_sym_5649.aux_sym_5940.le (Real.sqrt_nonneg _))
    have h_step_21650 : lo η l ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ h_step_54627 h_step_22352 2
    have h_step_50094 : (lo η l * (η * √(2 * aux_sym_197 η))) ^ 2 ≤ 2 * (η * l) ^ 2 * aux_sym_197 η := by
      calc (lo η l * (η * √(2 * aux_sym_197 η))) ^ 2 = lo η l ^ 2 * (η ^ 2 * (2 * aux_sym_197 η)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ l ^ 2 * (η ^ 2 * (2 * aux_sym_197 η)) :=
            mul_le_mul_of_nonneg_right h_step_21650 (mul_nonneg (sq_nonneg _) (by linarith))
        _ = 2 * (η * l) ^ 2 * aux_sym_197 η := by ring
    have hδ : lo η l * (η * √(2 * aux_sym_197 η)) ≤ 4 * t * integralPrimeNnrealDef p (AuxNs2241.aux_sym_2084 η l) (AuxNs2241.aux_sym_2084 η l) :=
      ((le_abs_self _).trans (Real.abs_le_sqrt h_step_50094)).trans h_step_1806.1
    have hδ2 := h_step_50094.trans h_step_1806.2
    have h1 := mul_le_mul_of_nonneg_left hδ (aux_sym_6881 ξ)
    have h_step_14260 : aux_sym_2804 (k • zmodNnrealDef_23 S n m ε (AuxNs2241.aux_sym_2084 η l) E₁ E₂ s) ^ 2 =
        (k : ℝ) ^ 2 * c * integralPrimeNnrealDef p (AuxNs2241.aux_sym_2084 η l) (AuxNs2241.aux_sym_2084 η l) := by
      rw [aux_eq_lem_14871, mul_pow, ← aux_sym_2604, nnreal_of_zmod_lem_3 S (hPl l hl) (hPl l hl) hm hε hE s]
      ring
    rw [hA]
    linarith
  have h_step_33816 : ∑ l ∈ Λ, aux_sym_6129 ξ (k • zmodNnrealDef_23 S n m ε (AuxNs2241.aux_sym_2084 η l) E₁ E₂ s) ≤
      aux_sym_6129 ξ (k • zmodNnrealDef_23 S n m ε (∑ l ∈ Λ, AuxNs2241.aux_sym_2084 η l) E₁ E₂ s) := by
    simp_rw [eq_of_nnreal_lem_359]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_of_zmod_nnreal_lem_7 S Λ (γ := fun l => AuxNs2241.aux_sym_2084 η l) hPl hm aux_sym_3785 hE ξ s) (NNReal.coe_nonneg k)
  have h_step_49082 : aux_sym_2804 (k • zmodNnrealDef_23 S n m ε (∑ l ∈ Λ, AuxNs2241.aux_sym_2084 η l) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * c * ∑ l ∈ Λ, integralPrimeNnrealDef p (AuxNs2241.aux_sym_2084 η l) (AuxNs2241.aux_sym_2084 η l) := by
    rw [aux_eq_lem_14871, mul_pow, ← aux_sym_2604, nnreal_of_zmod_lem_3 S h_step_4334 h_step_4334 hm hε hE s, AuxNs2241.sum_of_finset_lem_7 h_step_34015 hI]
    ring
  have aux_sym_8976 : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, integralPrimeNnrealDef p (AuxNs2241.aux_sym_2084 η l) (AuxNs2241.aux_sym_2084 η l) ≤
      aux_sym_6129 ξ (k • zmodNnrealDef_23 S n m ε (∑ l ∈ Λ, AuxNs2241.aux_sym_2084 η l) E₁ E₂ s) := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum h_step_16490).trans h_step_33816)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hS0 : 0 ≤ ∑ l ∈ Λ, integralPrimeNnrealDef p (AuxNs2241.aux_sym_2084 η l) (AuxNs2241.aux_sym_2084 η l) :=
    Finset.sum_nonneg fun l _ => hP0 l
  refine ⟨k • zmodNnrealDef_23 S n m ε (∑ l ∈ Λ, AuxNs2241.aux_sym_2084 η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    have aux_sym_5488 := dist_nnreal_of_zmod_lem_2 S h_step_36880 h_step_4334 hm aux_sym_3785 hE s
    have hsq := Real.sq_sqrt hc.le
    have hs0 := Real.sqrt_nonneg c
    have hd : dist (zmodNnrealDef_23 S n m ε (∑ l ∈ Λ, AuxNs2241.aux_sym_2084 η l) E₁ E₂ s)
        (zmodNnrealDef_23 S n m ε (aux_sym_9676 U) E₁ E₂ s) ≤ √c * t := by
      rw [dist_comm]
      by_contra hlt
      push_neg at hlt
      have hst : 0 ≤ √c * t := mul_nonneg hs0 aux_sym_9449.le
      have hmul := mul_lt_mul'' hlt hlt hst hst
      have hct : c * aux_decl_804 p (aux_sym_9676 U) (∑ l ∈ Λ, AuxNs2241.aux_sym_2084 η l) < c * t ^ 2 :=
        mul_lt_mul_of_pos_left h_step_18647 hc
      nlinarith
    calc (k : ℝ) * dist (zmodNnrealDef_23 S n m ε (∑ l ∈ Λ, AuxNs2241.aux_sym_2084 η l) E₁ E₂ s)
          (zmodNnrealDef_23 S n m ε (aux_sym_9676 U) E₁ E₂ s) ≤ k * (√c * t) := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg k)
      _ = (k * √c) * t := by ring
      _ ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) * t := mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_9449.le
  ·
    rw [h_step_49082]
    refine le_trans ?_ aux_sym_8976
    have h_step_48542 : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ h_step_48542] at hC
    have h_step_2179 := mul_le_mul_of_nonneg_right hC aux_sym_9449.le
    have hCS := mul_le_mul_of_nonneg_right h_step_2179 hS0
    nlinarith

end aux_sym_9833.Cone
