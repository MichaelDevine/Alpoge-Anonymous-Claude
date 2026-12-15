import Proofs.CombinatoricsGraph.ArtinGaloisNs304CombinatoricsGraphEq
import Proofs.CombinatoricsGraph.ArtinGaloisNs304NormNeZero

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Arithmetic2.CoreArithmeticNs2070 Classical
namespace CombinatoricsGraphNs606

section h_step_hyp_53812
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : MatrixLinearNs52 l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem CombinatoricsGraphNs12.sum_ne_zero_of_abs_lem {c : K} (h : CombinatoricsGraphNs12 c a ρ o) {x y : ℝ} (hx : x < ‖ρ‖) (hy : ‖ρ‖ < y) : ∃ r > 0, x ≤ r ∧ r ≤ y ∧
    (if o then ‖ρ‖ < r else r < ‖ρ‖) ∧ ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → ConvexMeasureNs1540 c a τ ∧
      if o then ‖ρ‖ < ‖τ‖ ∧ ‖τ‖ < y else x < ‖τ‖ ∧ ‖τ‖ < ‖ρ‖ := by
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have d := h.2.2
  cases o
  · rw [if_neg Bool.false_ne_true] at d
    have hc : (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) < ‖ρ‖ := by
      split_ifs with h'
      exacts [half_lt_self p0, max_lt ((lt_max_iff.1 d.2).resolve_left h') (half_lt_self p0)]
    have h0 : 0 < (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) := by
      split_ifs
      exacts [half_pos p0, lt_max_of_lt_right (half_pos p0)]
    have hm := max_lt hx hc
    refine ⟨_, lt_max_of_lt_right h0, le_max_left x _, (hm.trans hy).le, hm, fun τ t t' => ?_⟩
    rw [min_eq_left hm.le, max_lt_iff] at t
    rw [max_eq_right hm.le] at t'
    refine ⟨⟨h.1, norm_pos_iff.1 (h0.trans t.2), t'.trans_le d.1, ?_⟩, t.1, t'⟩
    have := t.2
    split_ifs at this with h'
    exacts [lt_max_of_lt_left h', lt_max_of_lt_right ((le_max_left _ _).trans_lt this)]
  · rw [if_pos rfl] at d
    have hm := lt_min hy d.1
    refine ⟨_, p0.trans hm, (hx.trans hm).le, min_le_left _ _, hm, fun τ t t' => ?_⟩
    rw [min_eq_right hm.le] at t
    rw [max_eq_left hm.le, lt_min_iff] at t'
    exact ⟨h.val_eq_lem_8 t t'.2, t, t'.1⟩

variable (A j) in
theorem core_arithmetic_prop_lem_1006 (hc : A.c j ≠ 0) (h : ConvexMeasureNs1540 (A.c j) 0 ρ) (S : CoreArithmeticNs212 p K F D) (d : S.Dir)
    (h0 : S.polynomial_rings_lt_lem_158 = (A.H j).v 0 ρ) (hw : SchemesCurvesNs40 A j 0 ρ o (S.w d)) : TensorRestricts S d := by
  obtain ⟨h_ne_zero_hyp_520, h_le_hyp_5262, hst⟩ := A.prop_fld_1790 j
  simp only [if_neg hc] at hst
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hd : CombinatoricsGraphNs12 (A.c j) 0 ρ o := ⟨h.1, h.2.1, by
    split_ifs
    exacts [⟨h.2.2.1, h.2.2.2.le⟩, ⟨h.2.2.1.le, h.2.2.2⟩]⟩
  have hconst : ∀ t : K, t ≠ 0 → matrixLinearDef_900 (S.w d (ι t)) = Real.log ‖t‖ := fun t _ => by rw [S.size, h0, (A.H j).norm]
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : K, ‖((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : K)‖ ≠ ‖τ‖ → D g / g - ι (h_ne_zero_hyp_520 * τ) ≠ 0 ∧
      Real.log (‖h_ne_zero_hyp_520‖ * max ‖((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : K)‖ ‖τ‖) ≤ matrixLinearDef_900 (S.w d (D g / g - ι (h_ne_zero_hyp_520 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P, Q, hs, -⟩ := (A.H j).split g hg
    obtain ⟨n1, polynomial_rings_not_lem_24⟩ := CombinatoricsGraphNs222.combinatorics_graph_ne_zero_of_prime_lem_14 _ _ g P Q (hs 0 ρ h)
    obtain ⟨ε, e, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, a1, a2⟩ := CombinatoricsGraphNs222.combinatorics_graph_lt_of_prime_lem_6 P (fun e => n1 (by simp [e])) _ p0
    obtain ⟨ε', e', -, k1', matrix_linear_eq_lem_1882, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := CombinatoricsGraphNs222.combinatorics_graph_lt_of_prime_lem_6 Q (fun e => polynomial_rings_not_lem_24 (by simp [e])) _ p0
    have m0 := lt_min e e'
    obtain ⟨k, k', dom⟩ : ∃ k k', ∀ t : ℝ, (if o then ‖ρ‖ < t ∧ t < ‖ρ‖ + min ε ε' else ‖ρ‖ - min ε ε' < t ∧ t < ‖ρ‖) →
        CombinatoricsGraphNs222.IsPrimeCoeffNormNePred P t k ∧ CombinatoricsGraphNs222.IsPrimeCoeffNormNePred Q t k' := by
      have l1 := min_le_left ε ε'
      have sqrtNormIntegralDef := min_le_right ε ε'
      cases o
      · exact ⟨linear_recurrence_eq_lem_500, matrix_linear_eq_lem_1882, fun t ⟨t1, t2⟩ => ⟨a2 t (by linarith) t2, polynomial_rings_eq_lem_4406 t (by linarith) t2⟩⟩
      · exact ⟨linear_recurrence_eq_lem_486, k1', fun t ⟨t1, t2⟩ => ⟨a1 t t1 (by linarith), mvpoly_poly_eq_lem_1986 t t1 (by linarith)⟩⟩
    obtain ⟨r, abelianHeightsDef_526, -, -, r1, r2⟩ := hd.sum_ne_zero_of_abs_lem (sub_lt_self _ m0) (lt_add_of_pos_right _ m0)
    have e1 := (hw.core_arithmetic_eq_lem_110 h.2.1 hg (n := (k : ℤ) - k') abelianHeightsDef_526 r1 fun σ t1 t2 => ⟨(r2 σ t1 t2).1,
      (CombinatoricsGraphNs222.log_coeff_eq_of_prime_lem (A.H j).toCoreArithmeticNs228 σ (r2 σ t1 t2).1 g P Q (hs 0 σ (r2 σ t1 t2).1) k k'
        (dom _ (r2 σ t1 t2).2).1 (dom _ (r2 σ t1 t2).2).2).trans (by push_cast; rfl)⟩).2
    have hn : ‖((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : K)‖ = ‖(((k : ℤ) - k' : ℤ) : K)‖ := by
      rw [e1]
      split_ifs
      exacts [by rw [Int.cast_neg, norm_neg], rfl]
    rw [hn] at hτ ⊢
    have ev : PolynomialRingsNs1928 (A.c j) 0 ρ o fun σ => D g / g - ι (h_ne_zero_hyp_520 * τ) ≠ 0 ∧
        Real.log (‖h_ne_zero_hyp_520‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) ≤ matrixLinearDef_900 ((A.H j).v 0 σ (D g / g - ι (h_ne_zero_hyp_520 * τ))) := by
      refine ⟨|Real.log r - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 fun e => ?_), fun σ s t1 t2 => ?_⟩
      · rw [Real.log_injOn_pos abelianHeightsDef_526 p0 e] at r1
        simp at r1
      have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s.2.1
      have : min r ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < max r ‖ρ‖ := by
        cases o
        · rw [abs_of_neg (sub_neg.2 (Real.log_lt_log abelianHeightsDef_526 r1)), abs_lt] at t2
          exact ⟨min_lt_of_left_lt ((Real.log_lt_log_iff abelianHeightsDef_526 s0).1 (by linarith [t2.1])), lt_max_of_lt_right t1⟩
        · rw [abs_of_pos (sub_pos.2 (Real.log_lt_log p0 r1)), abs_lt] at t2
          exact ⟨min_lt_of_right_lt t1, lt_max_of_lt_left ((Real.log_lt_log_iff s0 abelianHeightsDef_526).1 (by linarith [t2.2]))⟩
      have matrixLinearDef_510 := dom _ (r2 σ this.1 this.2).2
      exact CombinatoricsGraphNs222.combinatorics_graph_prop_of_prime_lem_6 (A.H j).toCoreArithmeticNs228 h_ne_zero_hyp_520 h_le_hyp_5262 hst σ s g hg P Q (hs 0 σ s) k k' matrixLinearDef_510.1 matrixLinearDef_510.2 τ hτ
    obtain ⟨-, -, -, x0, -⟩ := ev.core_arithmetic_exists_lem_24 h
    refine ⟨x0, not_lt.1 fun hlt => ?_⟩
    generalize D g / g - ι (h_ne_zero_hyp_520 * τ) = x at *
    generalize Real.log (‖h_ne_zero_hyp_520‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) = L at *
    have matrix_linear_le_lem_2338 : PolynomialRingsNs1928 (A.c j) 0 ρ o fun σ =>
        |Real.log ‖σ‖ - Real.log ‖ρ‖| < (L - matrixLinearDef_900 (S.w d x)) / (|(IsPolynomialRingsIffPred48 (S.w d x) : ℝ)| + 1) :=
      ⟨_, by have := sub_pos.2 hlt; positivity, fun _ _ _ t => t⟩
    obtain ⟨σ, -, t, ⟨c1, c2⟩, matrix_linear_eq_lem_12938⟩ := ((ev.core_arithmetic_eq_lem_264 matrix_linear_le_lem_2338).core_arithmetic_eq_lem_264 (hw x x0)).core_arithmetic_exists_lem_24 h
    have combinatoricsGraphDef_634 := (lt_div_iff₀ (by positivity)).1 c2
    have combinatoricsGraphDef_290 := c1.2
    rw [matrix_linear_eq_lem_12938] at combinatoricsGraphDef_290
    nlinarith [neg_abs_le (IsPolynomialRingsIffPred48 (S.w d x) : ℝ)]
  refine ⟨h_ne_zero_hyp_520, h_le_hyp_5262, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : IsPolynomialRingsIffPred48 (S.w d g) = 0
    · rw [hm]
      simp
    have h_nat_deg_hyp_70 : ((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 h_nat_deg_hyp_70
    obtain ⟨coeff_ne_zero_of_val_lem, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at coeff_ne_zero_of_val_lem hle
    have e1 : ((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 =
        algebraMap (PadicAlgCl p) F (((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520) := by
      rw [map_mul, map_intCast]
    have artin_galois_eq_lem_782 : ((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520 ≠ 0 := mul_ne_zero h_nat_deg_hyp_70 h_le_hyp_5262
    rw [e1, CombinatoricsGraphNs222.combinatorics_graph_iff_of_prime_lem_2 S d
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 artin_galois_eq_lem_782) coeff_ne_zero_of_val_lem, hconst _ artin_galois_eq_lem_782, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have h_step_hyp_19388 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have h_step_hyp_25076 : ‖((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p)‖ = ‖κ / h_ne_zero_hyp_520‖ := by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨hx, hle⟩ := hbound g hg (κ / h_ne_zero_hyp_520) coeff_ne_zero_of_val_lem
      rw [mul_div_cancel₀ _ h_le_hyp_5262] at hx hle
      have hle' : S.polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl p) F κ) ≤
          S.polynomial_rings_lt_lem_158 (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [CombinatoricsGraphNs222.combinatorics_graph_iff_of_prime_lem_2 S d h_step_hyp_19388 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖h_ne_zero_hyp_520‖ * ‖κ / h_ne_zero_hyp_520‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h_le_hyp_5262)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have h_nat_deg_hyp_70 : ((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at h_step_hyp_25076
      exact div_ne_zero hκ' h_le_hyp_5262 h_step_hyp_25076
    have artin_galois_eq_lem_782 : ((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520 ≠ 0 := mul_ne_zero h_nat_deg_hyp_70 h_le_hyp_5262
    have hnorm : ‖((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520‖ = ‖κ‖ := by
      rw [norm_mul, h_step_hyp_25076, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h_le_hyp_5262)]
    have e1 : ((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 =
        algebraMap (PadicAlgCl p) F (((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((IsPolynomialRingsIffPred48 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520)
        ≠ 0 := (_root_.map_ne_zero _).2 artin_galois_eq_lem_782
    rw [e1]
    apply le_antisymm
    · rw [CombinatoricsGraphNs222.combinatorics_graph_iff_of_prime_lem_2 S d hm0 h_step_hyp_19388, hconst _ artin_galois_eq_lem_782, hconst _ hκ', hnorm]
    · rw [CombinatoricsGraphNs222.combinatorics_graph_iff_of_prime_lem_2 S d h_step_hyp_19388 hm0, hconst _ artin_galois_eq_lem_782, hconst _ hκ', hnorm]
end h_step_hyp_53812

end CombinatoricsGraphNs606

end Arithmetic2.ArtinGaloisNs304
