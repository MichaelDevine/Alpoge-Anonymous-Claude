import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.WittSubspace.ArtinGaloisNs60InfPlaceFin
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace ExplicitBounds

variable {F : Type} [Field F] [NumberField F]

def IsCoreArithmeticExistsPred22 (w : AbsoluteValue F ℝ) (a : F) : Fin 2 := if w a ≤ w (1 - a) then 0 else 1

open Classical in
def sum_mem_of_ideal_lem_10 (a : F) (w : FinitePlace F) : ℝ := if w a ≠ 1 ∨ w (1 - a) ≠ 1 then WittSubspaceNs1084.logNorm w else 0

lemma log_eq_lem_88 (w : AbsoluteValue F ℝ) {a : F} (z : Fin 2 → F) (ha : a ≠ 0) (polynomial_rings_lt_lem_106 : a ≠ 1) (ht : z 0 ≠ 0)
    (hz : z 1 = -z 0) :
    Real.log (w (z (IsCoreArithmeticExistsPred22 w a) / (![a, 1 - a] : Fin 2 → F) (IsCoreArithmeticExistsPred22 w a))) =
      Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) + Real.log (max (w a) (w (1 - a))) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm polynomial_rings_lt_lem_106)
  have pa := w.pos ha
  have p1 := w.pos h1
  have pt := w.pos ht
  unfold IsCoreArithmeticExistsPred22
  split_ifs with h
  · simp only [Matrix.cons_val_zero, map_div₀]
    rw [Real.log_div pt.ne' pa.ne', max_eq_right h]
    ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, hz, map_div₀, w.map_neg]
    rw [Real.log_div pt.ne' p1.ne', max_eq_left (not_le.1 h).le]
    ring

lemma log_le_lem_118 (w : AbsoluteValue F ℝ) {a : F} {κ : ℝ} (h_le_hyp_5262 : 0 < κ) (h_le_hyp_2576 : κ ≤ 1)
    (h : κ ≤ max (w a) (w (1 - a))) :
    Real.log (max (w a) 1) + Real.log κ ≤ Real.log (max (w a) (w (1 - a))) := by
  rw [← Real.log_mul (lt_max_of_lt_right one_pos).ne' h_le_hyp_5262.ne']
  apply Real.log_le_log (mul_pos (lt_max_of_lt_right one_pos) h_le_hyp_5262)
  rcases le_total 1 (w a) with h1 | h1
  · rw [max_eq_left h1]
    exact (mul_le_of_le_one_right (w.nonneg a) h_le_hyp_2576).trans (le_max_left _ _)
  · rw [max_eq_right h1, one_mul]
    exact h

lemma witt_subspace_le_lem_166 (w : AbsoluteValue F ℝ) (a : F) : 2⁻¹ ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rw [add_sub_cancel, w.map_one] at h
  have := le_max_left (w a) (w (1 - a))
  have := le_max_right (w a) (w (1 - a))
  linarith

lemma matrix_linear_eq_zero_of_coprime_lem_2 (w : FinitePlace F) (a : F) : 1 ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rwa [add_sub_cancel, map_one] at h

lemma fin_place_log_height_finrank_ne_lem (a : F) (ha : a ≠ 0) (polynomial_rings_lt_lem_106 : a ≠ 1) (z : Fin 2 → F) (ht : z 0 ≠ 0) (hz : z 1 = -z 0) :
    logHeight₁ a - finrank ℚ F * Real.log 2 -
        (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), WittSubspaceNs1084.logNorm w) ≤
      infPlaceFinPlaceDef_4 (fun l => z l / (![a, 1 - a] : Fin 2 → F) l) (fun l (_ : Unit) => (![a, 1 - a] : Fin 2 → F) l)
        (fun v => IsCoreArithmeticExistsPred22 v.1 a) (fun w => IsCoreArithmeticExistsPred22 w.1 a) := by
  classical
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm polynomial_rings_lt_lem_106)
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w ∉ S, w (z 0) = 1 ∧ w a = 1 ∧ w (1 - a) = 1 := by
    have h₁ : (Function.mulSupport fun w : FinitePlace F => w (z 0)).Finite := FinitePlace.hasFiniteMulSupport ht
    have h₂ : (Function.mulSupport fun w : FinitePlace F => w a).Finite := FinitePlace.hasFiniteMulSupport ha
    have h₃ : (Function.mulSupport fun w : FinitePlace F => w (1 - a)).Finite := FinitePlace.hasFiniteMulSupport h1
    refine ⟨(h₁.union (h₂.union h₃)).toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hw
    exact hw
  have hunit : ∀ w ∉ S, ∀ l, w ((![a, 1 - a] : Fin 2 → F) l) = 1 := fun w hw l => by
    fin_cases l
    · simpa using (hS w hw).2.1
    · simpa using (hS w hw).2.2
  have h_integral_hyp_2 : (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), WittSubspaceNs1084.logNorm w) = ∑ w ∈ S, sum_mem_of_ideal_lem_10 a w := by
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · exact Finset.sum_congr rfl fun w _ => by rw [finsum_eq_if]; rfl
    · intro w hw
      by_contra h_step_hyp_60128
      apply hw
      have := hS w h_step_hyp_60128
      simp [this.2.1, this.2.2]
  simp only [infPlaceFinPlaceDef_4]
  rw [h_integral_hyp_2, finsum_eq_sum_of_support_subset (s := S)]
  swap
  · intro w hw
    by_contra h_step_hyp_60128
    apply hw
    beta_reduce
    have e := log_eq_lem_88 w.1 z ha polynomial_rings_lt_lem_106 ht hz
    simp only [← FinitePlace.coe_apply] at e
    rw [e, (hS w h_step_hyp_60128).1, (hS w h_step_hyp_60128).2.1, (hS w h_step_hyp_60128).2.2]
    simp [hunit w h_step_hyp_60128]
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (z 0)) - Real.log (v a) - Real.log (v (1 - a)) +
      Real.log (max (v a) 1) - Real.log 2) ≤
        (v.mult : ℝ) * Real.log (v (z (IsCoreArithmeticExistsPred22 v.1 a) / (![a, 1 - a] : Fin 2 → F) (IsCoreArithmeticExistsPred22 v.1 a))) := fun v => by
    have e := log_eq_lem_88 v.1 z ha polynomial_rings_lt_lem_106 ht hz
    have k := log_le_lem_118 v.1 (a := a) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) (witt_subspace_le_lem_166 v.1 a)
    simp only [← InfinitePlace.coe_apply] at e k
    rw [Real.log_inv] at k
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have P0 := ArtinGaloisNs60.inf_place_log_eq_zero_of_fin_place_lem (z 0) ht S fun w hw => (hS w hw).1
  have ArtinGaloisNs1868 := ArtinGaloisNs60.inf_place_log_eq_zero_of_fin_place_lem a ha S fun w hw => (hS w hw).2.1
  have PolynomialRingsNs244 := ArtinGaloisNs60.inf_place_log_eq_zero_of_fin_place_lem (1 - a) h1 S fun w hw => (hS w hw).2.2
  have H := ArtinGaloisNs60.inf_place_log_mem_of_fin_place_log_height_lem a S fun w hw => by rw [(hS w hw).2.1, max_self]
  have D : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log 2 = finrank ℚ F * Real.log 2 := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast InfinitePlace.sum_mult_eq
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v)
    (Finset.sum_le_sum (f := fun w => Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) +
      Real.log (max (w a) 1) - sum_mem_of_ideal_lem_10 a w) fun w _ => ?_))
  · simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  · have e := log_eq_lem_88 w.1 z ha polynomial_rings_lt_lem_106 ht hz
    have k := log_le_lem_118 w.1 (a := a) one_pos le_rfl (matrix_linear_eq_zero_of_coprime_lem_2 w a)
    simp only [← FinitePlace.coe_apply] at e k
    rw [Real.log_one, add_zero] at k
    have hr0 : 0 ≤ sum_mem_of_ideal_lem_10 a w := by
      unfold sum_mem_of_ideal_lem_10 WittSubspaceNs1084.logNorm
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    try dsimp only
    rw [e]
    split_ifs with hc
    · have hr : sum_mem_of_ideal_lem_10 a w = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        unfold sum_mem_of_ideal_lem_10 WittSubspaceNs1084.logNorm
        rw [if_pos]
        by_contra hr
        push_neg at hr
        obtain ⟨_, hc⟩ := hc
        apply hc
        generalize IsCoreArithmeticExistsPred22 w.1 a = l
        fin_cases l
        · simpa using hr.1
        · simpa using hr.2
      linarith
    · linarith

end ExplicitBounds

open ExplicitBounds in
theorem core_arithmetic_eq_lem_19960 : IsPolynomialRingsEqPred886 := by
  intro G G' hGG' hT g F _ _ a hg ha polynomial_rings_lt_lem_106
  have hG := hGG'.1
  have core_arithmetic_exists_lem_828 : 0 < finrank ℚ F := Module.finrank_pos
  have hx : ∀ l, (![a, 1 - a] : Fin 2 → F) l ≠ 0 := by
    intro l
    fin_cases l
    · simpa using ha
    · simpa [sub_eq_zero] using Ne.symm polynomial_rings_lt_lem_106
  obtain ⟨u, h_step_hyp_43026, abs_sum_le_lem_246, h_step_hyp_31844⟩ :=
    hT (2 * g + 2) (Fin 2) F ![a, 1 - a] (by simp only [Fintype.card_fin]; omega) (by omega) hx
  have hB1 : 2 * g + 2 ≤ G^[1 + 1] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.artin_galois_le_lem_3310 1 g
    have := hG.log_le_lem_14 h1 h1
    omega
  have h_le_hyp_724 : G (2 * g + 2) ≤ G^[1 + 1 + 1] g := hG.abelian_heights_le_lem_2 hB1
  have h2g : 2 * g ≤ G^[1 + 1 + 1] g := hG.up (by omega : 2 * g ≤ G^[1 + 1] g) (by norm_num)
  have hg3 : g ≤ G^[1 + 1 + 1] g := hG.core_arithmetic_le_lem_262 _ g
  have hB : 2 * g + G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.log_le_lem_14 h2g h_le_hyp_724) (by norm_num)
  have val_fld_3706 : g * G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.tensor_liouville_le_lem_8 hg3 h_le_hyp_724) (by norm_num)
  have h_log_le_hyp_538 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), WittSubspaceNs1084.logNorm w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have infPlaceFinPlaceDiscrDef : 0 ≤ logHeight₁ a := zero_le_logHeight₁ a
  have matrix_linear_eq_lem_5466 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hg
  have polynomial_rings_eq_lem_1442 : 0 ≤ logHeight₁ a / ((g : ℝ) + 1) := by positivity
  by_cases hu : u 0 = 0
  · have h_eq_hyp_7622 : ht a ≤ G (2 * g + 2) := by simpa using (abs_sum_le_lem_246 0).resolve_left (not_not.2 hu)
    have coeff_ne_zero_of_val_lem : (finrank ℚ F : ℝ) ≠ 0 := by positivity
    have e : logHeight₁ a = finrank ℚ F * ht   a := by unfold ht; field_simp
    have h_le_hyp_11342 : 0 ≤ ht a := by unfold ht; positivity
    have : logHeight₁ a ≤ G' g := by
      rw [e]
      calc (finrank ℚ F : ℝ) * ht a ≤ g * G    (2 * g + 2) := mul_le_mul matrix_linear_eq_lem_5466 h_eq_hyp_7622 h_le_hyp_11342 (Nat.cast_nonneg _)
        _ ≤ G' g := by exact_mod_cast val_fld_3706
    linarith
  · have hp : Bounded2 (2 * g + 2) (X 0 + X 1 + C (-1) : MvPolynomial (Fin 2) ℤ) := by
      have hL := combinatorics_graph_eq_lem_6106 (Fin 2) (Fin 2)
      have hX : ∀ i, Bounded2 1 (X i : MvPolynomial (Fin 2) ℤ) := (hL 0 0 0 0).2.2.1
      have h2 : Bounded2 (1 + 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) := (hL 1 0 (X 0) (X 1)).2.2.2.2.2.1 (hX 0) (hX 1)
      have hc : Bounded2 (1 + 1) (C (-1) : MvPolynomial (Fin 2) ℤ) := (hL (1 + 1) 0 0 0).2.2.2.1 (-1) (by norm_num)
      have h3 := (hL (1 + 1) 0 (X 0 + X 1) (C (-1))).2.2.2.2.2.1 h2 hc
      exact (hL (1 + 1 + 1) (2 * g + 2) _ 0).1 (by omega) h3
    have hd := h_step_hyp_43026 _ hp (by simp)
    simp [derivDef_6, Fin.sum_univ_two, pderiv_X, Pi.single_apply] at hd
    have hz : u 1 = -u 0 := by linear_combination hd
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := fin_place_log_height_finrank_ne_lem a ha polynomial_rings_lt_lem_106 u hu hz
    have mvpoly_poly_ideal_exists_lem_42 := h_step_hyp_31844 (fun v => IsCoreArithmeticExistsPred22 v.1 a) (fun w => IsCoreArithmeticExistsPred22 w.1 a)
    have hsum : ∑ l, logHeight₁ ((![a, 1 - a] : Fin 2 → F) l) = logHeight₁ a + logHeight₁ (1 - a) := by
      simp [Fin.sum_univ_two]
    rw [hsum] at mvpoly_poly_ideal_exists_lem_42
    have h_step_hyp_62540 : logHeight₁ (1 - a) ≤ finrank ℚ F * Real.log 2 + logHeight₁ a := by
      have := logHeight₁_sub_le (1 : F) a
      rw [logHeight₁_one, totalWeight_eq_finrank] at this
      linarith
    have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h_log_le_hyp_998 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have h_le_hyp_4022 : 0 ≤ (finrank ℚ F : ℝ) * Real.log 2 := by positivity
    have hL2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ g := by nlinarith
    have hc : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hcast : (((2 * g + 2 : ℕ) : ℝ) + 1) = 2 * ((g : ℝ) + 1) + 1 := by push_cast; ring
    have h_eq_hyp_322 : (logHeight₁ a + logHeight₁ (1 - a)) / (((2 * g + 2 : ℕ) : ℝ) + 1) ≤
        logHeight₁ a / ((g : ℝ) + 1) + finrank ℚ F * Real.log 2 := by
      rw [hcast, div_le_iff₀ (by positivity), add_mul]
      have e : logHeight₁ a / ((g : ℝ) + 1) * (2 * ((g : ℝ) + 1) + 1) =
          2 * logHeight₁ a + logHeight₁ a / ((g : ℝ) + 1) := by
        field_simp
      rw [e]
      nlinarith [mul_nonneg h_le_hyp_4022 hc.le]
    have h_subset_hyp_210 : (2 * (g : ℝ) + G (2 * g + 2)) ≤ G' g := by exact_mod_cast hB
    linarith

end Arithmetic2.MatrixLinearNs136
