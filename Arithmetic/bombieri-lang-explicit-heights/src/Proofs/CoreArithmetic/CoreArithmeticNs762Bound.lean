module

public import Proofs.CoreArithmetic.CoreArithmeticNs3798AbsLe1298
public import Proofs.CoreArithmetic.CoreArithmeticNs762CoreArithmetic408

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762

def bound (h s L p : ℝ) (n : ℕ) (R G bs discrDef_16 : ℝ) : ℝ :=
  (CoreArithmeticNs3798.combinatorics_graph_le_lem_538 R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (discrDef_16 ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem core_arithmetic_prop_of_matrix_lem_100 (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Nonempty A]
    [Nonempty ρ] (a : ι → TensorLiouvilleTellNs A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R)
    (ha : ∀ i, (a i).sum_mem_of_ideal_lem_10 ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p) (hc : c = 0) (hc' : c' = 0)
    {a' : ι ⊕ ρ → TensorLiouvilleTellNs A} (ha' : ∀ j, (IsAbsEqPred14 ρ a j).TensorLiouvilleNs146 (a' j))
    (hY : (poly_exists_lem_16 h (matrixDef_912 ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤ (poly_exists_lem_16 h (matrixDef_912 ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((poly_exists_lem_16 s (matrixDef_912 ρ A c') a v).ex F s)
        ((poly_exists_lem_16 h (matrixDef_912 ρ A c) a v).ex F h) := by
  have h_ne_zero_hyp_1506 : 0 < G := by nlinarith [Real.pi_pos]
  set Λ := Real.log (Fintype.card A) with hΛ
  set L := Real.log (Fintype.card ρ) with hL
  have hK : Real.log (Fintype.card (ρ × A)) = L + Λ := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul] <;> exact_mod_cast Fintype.card_ne_zero
  have hg : (coreArithmeticDef_4 a v).ex F h h h ≤ (poly_deriv_ne_zero_lem a v).ex F h h h + Real.exp (h * (Real.log p + Λ) / h) := by
    have h1 := ((tensor_liouville_prop_of_matrix_lem_8 (fun _ => TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) ha' _).combinatorics_graph_le_lem_722 F hh).trans hY
    rw [log_exp_card_eq_lem_4 _ _ _ F hc hh, log_exp_card_eq_lem_4 _ _ _ F hc hh, ← hΛ, neg_div, mul_div_cancel_left₀ _ hh.ne'] at h1
    rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_add, Real.exp_log hp]
    refine ((matrix_prop_lem_70 h a v h).combinatorics_graph_le_lem_722 F hh).trans (le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.exp_pos (-Λ)))
    rw [mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have key := CoreArithmeticNs3798.log_exp_le_of_norm_lem_12 (Y := coreArithmeticDef_4 a v) (J := Sum.inl) (core_arithmetic_eq_lem_22064 a v) hg hh hs hR
    (fun l => ((a l.1).norm_le_lem_1134 l.2).trans (ha l.1)) hG n
  rw [core_arithmetic_eq_lem_386, hK] at key
  have e1 := log_exp_card_eq_lem_4 s a v F hc' h_ne_zero_hyp_1506
  have e2 := log_exp_card_eq_lem_4 h a v F hc h_ne_zero_hyp_1506
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_2 F (hh.trans_le hs) h_ne_zero_hyp_1506, ← hΛ] at e1
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_2 F hh h_ne_zero_hyp_1506, ← hΛ] at e2
  have matrix_linear_eq_lem_9940 := CoreArithmeticNs3798.core_arithmetic_le_lem_1508 F (poly_deriv_ne_zero_lem a v) h s s h_ne_zero_hyp_1506
  rw [bound, e1, e2]
  have f1 : Real.exp (s * (L + Λ) / G) * Real.exp (-(s * Λ) / G) = Real.exp (s * L / G) := by
    rw [← Real.exp_add]; congr 1; ring
  have f2 : Real.exp ((s - h) * (L + Λ) / G) * Real.exp (-(s * Λ) / G) =
      Real.exp (-(h * Λ) / G) * Real.exp ((s - h) * L / G) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have linear_recurrence_eq_lem_228 : Real.exp (h * (Real.log p + Λ) / G) * Real.exp (-(h * Λ) / G) = Real.exp (h * Real.log p / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← f1, ← linear_recurrence_eq_lem_228, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940
    (mul_pos (Real.exp_pos (h * Real.log (n + 1) / G)) (Real.exp_pos (-(s * Λ) / G))).le
  linear_combination matrix_linear_eq_lem_662 + (Real.exp (h * Real.log (n + 1) / G) * Real.exp (h * (Real.log p + Λ) / G) +
    2 * (poly_deriv_ne_zero_lem a v).ex F h h G) * f2

theorem tendsto_eq_lem_582 {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ) (n : ℕ)
    {R G bs discrDef_16 : S → ℝ} {PolynomialRingsNs1864 h_step_hyp_9336 : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s)) (hbs : Tendsto bs 𝒰 (𝓝 PolynomialRingsNs1864))
    (h_tendsto_hyp_68 : Tendsto discrDef_16 𝒰 (𝓝 h_step_hyp_9336)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (discrDef_16 σ)) 𝒰 (𝓝 (bound h s L p n 0 s PolynomialRingsNs1864 h_step_hyp_9336)) := by
  have matrix_linear_eq_lem_5150 : ∀ c : ℝ, Tendsto (fun σ => Real.exp (c / G σ)) 𝒰 (𝓝 (Real.exp (c / s))) := fun c =>
    (tendsto_const_nhds.div hG hs.ne').rexp
  have h_tendsto_hyp_138 : Tendsto (fun σ => CoreArithmeticNs3798.combinatorics_graph_le_lem_538 (R σ) (G σ)) 𝒰 (𝓝 (CoreArithmeticNs3798.combinatorics_graph_le_lem_538 0 s)) :=
    (((hR.const_mul _).mul_const _).div hG hs.ne').rexp
  have h1 := hbs.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hs hs))
  have h2 := h_tendsto_hyp_68.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hh hs))
  exact ((h_tendsto_hyp_138.pow 2).pow _).mul
    (((matrix_linear_eq_lem_5150 _).mul (h1.add ((matrix_linear_eq_lem_5150 _).mul (matrix_linear_eq_lem_5150 _)))).add ((h2.mul (matrix_linear_eq_lem_5150 _)).const_mul 2))

theorem core_arithmetic_le_of_log_exp_lem {h s ϱ p PolynomialRingsNs1864 h_step_hyp_9336 : ℝ} (hh : 0 < h) (hs : 0 < s) (h_lt_hyp_82 : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s PolynomialRingsNs1864 h_step_hyp_9336) : ϱ ≤ PolynomialRingsNs1864 + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have e1 : Real.exp (s * Real.log ϱ / s) = ϱ := by rw [mul_div_cancel_left₀ _ hs.ne', Real.exp_log h_lt_hyp_82]
  have e2 : Real.exp (h * Real.log p / s) = p ^ (h / s) := by rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have matrix_linear_eq_lem_9940 : Real.exp ((s - h) * Real.log ϱ / s) = ϱ ^ (1 - h / s) := by
    rw [Real.rpow_def_of_pos h_lt_hyp_82]; congr 1; field_simp
  have matrix_linear_eq_lem_662 : CoreArithmeticNs3798.combinatorics_graph_le_lem_538 0 s = 1 := by simp [CoreArithmeticNs3798.combinatorics_graph_le_lem_538]
  simp only [bound, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, one_pow, one_mul, div_self hs.ne', Real.rpow_one] at H
  have hx : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hh).atTop_div_const hs)
  by_contra! hlt
  obtain ⟨n, hn⟩ := ((hx.atTop_mul_const (sub_pos.2 hlt)).eventually_gt_atTop
    (2 * (h_step_hyp_9336 ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  nlinarith [H n]

theorem tendsto_le_lem {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) : x ≤ y + c * D ^ e := by
  have h1 : Tendsto (fun p : ℝ => y + c * p ^ e) (𝓝[>] D) (𝓝 (y + c * D ^ e)) :=
    (((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add y).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall H)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
