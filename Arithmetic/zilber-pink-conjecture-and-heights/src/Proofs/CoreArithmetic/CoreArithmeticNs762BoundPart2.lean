module

public import Proofs.CoreArithmetic.CoreArithmeticNs3798ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs762CoreArithmetic408Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762

def bound (h s L p : ℝ) (n : ℕ) (R G bs discrDef_16 : ℝ) : ℝ :=
  (CoreArithmeticNs3798.combinatorics_graph_le_lem_538 R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (discrDef_16 ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem core_arithmetic_prop_of_matrix_lem_100 (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    [Nonempty A] [Nonempty ρ] (a : ι → TensorLiouvilleTellNs A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h)
    (hs : h ≤ s) (hR : 0 ≤ R) (ha : ∀ i, (a i).sum_mem_of_ideal_lem_10 ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p)
    (hc : c = 0) (hc' : c' = 0) {a' : ι ⊕ ρ → TensorLiouvilleTellNs A} (ha' : ∀ j, (IsAbsEqPred14 ρ a j).TensorLiouvilleNs146 (a' j))
    (hY : (poly_exists_lem_16 h (matrixDef_912 ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤
      (poly_exists_lem_16 h (matrixDef_912 ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((poly_exists_lem_16 s (matrixDef_912 ρ A c') a v).ex F s)
        ((poly_exists_lem_16 h (matrixDef_912 ρ A c) a v).ex F h) := by
  subst hc hc'
  have hs0 : 0 < s := hh.trans_le hs
  have h_ne_zero_hyp_1506 : 0 < G := by nlinarith [Real.pi_pos]
  have core_arithmetic_eq_lem_15176 : ∀ t, 0 < t → (poly_deriv_ne_zero_lem a v).ex F h t G = Real.exp (t * Real.log (Fintype.card A) / G) *
      (poly_exists_lem_16 t (matrixDef_912 ρ A 0) a v).ex F t ^ (t / G) := fun t ht => by
    rw [log_exp_card_eq_lem_4 t a v F rfl ht, le_antisymm (CoreArithmeticNs3798.core_arithmetic_le_lem_1508 F _ h t t h_ne_zero_hyp_1506)
      (CoreArithmeticNs3798.core_arithmetic_le_lem_1508 F _ t h t h_ne_zero_hyp_1506)]
    simp only [CoreArithmeticNs3798.ex]
    rw [CoreArithmeticNs3752.exp_eq_zero_lem_2 F ht h_ne_zero_hyp_1506, Real.mul_rpow (Real.exp_pos _).le (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _),
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    have : t * Real.log (Fintype.card A) / G + -(t * Real.log (Fintype.card A)) / t * (t / G) = 0 :=
      by field_simp; ring
    rw [this, Real.exp_zero, one_mul]
  have hg : (coreArithmeticDef_4 a v).ex F h h h ≤ ((coreArithmeticDef_4 a v).core_arithmetic_prop_lem_12 .inl).ex F h h h +
      Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) := by
    have core_arithmetic_le_lem_2850 := (tensor_liouville_prop_of_matrix_lem_8 (s := h) (b := matrixDef_912 ρ A 0) (fun k => TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) ha'
      (Matrix.fromCols v 1)).combinatorics_graph_le_lem_722 F hh
    rw [log_exp_card_eq_lem_4 h _ _ F rfl hh, log_exp_card_eq_lem_4 h _ _ F rfl hh] at core_arithmetic_le_lem_2850 hY
    have e1 : Real.exp (-(h * Real.log (Fintype.card A)) / h) *
        Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) = p := by
      rw [← Real.exp_add, neg_div, mul_div_cancel_left₀ _ hh.ne', mul_div_cancel_left₀ _ hh.ne',
        add_comm (Real.log p), neg_add_cancel_left, Real.exp_log hp]
    refine ((matrix_prop_lem_70 h a v h).combinatorics_graph_le_lem_722 F hh).trans (le_of_mul_le_mul_left ?_
      (Real.exp_pos (-(h * Real.log (Fintype.card A)) / h)))
    rw [mul_add, e1]
    exact core_arithmetic_le_lem_2850.trans hY
  have st := CoreArithmeticNs3798.log_exp_le_of_norm_lem_12 (core_arithmetic_eq_lem_22064 a v) hg hh hs hR
    (fun l => ((a l.1).norm_le_lem_1134 l.2).trans (ha l.1)) hG n
  rw [core_arithmetic_eq_lem_386, Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    core_arithmetic_eq_lem_15176 s hs0, core_arithmetic_eq_lem_15176 h hh] at st
  unfold bound
  generalize Real.log (Fintype.card ρ : ℝ) = L at st ⊢
  generalize Real.log (Fintype.card A : ℝ) = Λ at st
  have e : ∀ x y, Real.exp ((x + y) / G) = Real.exp (x / G) * Real.exp (y / G) := fun x y => by
    rw [add_div, Real.exp_add]
  have h4 : Real.exp (s * Λ / G) = Real.exp (h * Λ / G) * Real.exp ((s - h) * Λ / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add s, mul_add h, mul_add (s - h), e, e, e, h4] at st
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < Real.exp (h * Λ / G) *
    Real.exp ((s - h) * Λ / G))
  convert st using 1 <;> ring

theorem tendsto_eq_lem_582 {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ)
    (n : ℕ) {R G bs discrDef_16 : S → ℝ} {PolynomialRingsNs1864 h_step_hyp_9336 : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s))
    (hbs : Tendsto bs 𝒰 (𝓝 PolynomialRingsNs1864)) (h_tendsto_hyp_68 : Tendsto discrDef_16 𝒰 (𝓝 h_step_hyp_9336)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (discrDef_16 σ)) 𝒰
      (𝓝 (bound h s L p n 0 s PolynomialRingsNs1864 h_step_hyp_9336)) := by
  have e : ∀ x : ℝ, Tendsto (fun σ => x / G σ) 𝒰 (𝓝 (x / s)) := fun x =>
    tendsto_const_nhds.div hG hs.ne'
  exact ((((hR.const_mul Real.pi).mul_const (Real.log 2)).div hG hs.ne').rexp.pow 2 |>.pow _).mul
    (((e _).rexp.mul ((hbs.rpow (e s) (.inr (div_pos hs hs))).add ((e _).rexp.mul (e _).rexp))).add
      (((h_tendsto_hyp_68.rpow (e h) (.inr (div_pos hh hs))).mul (e _).rexp).const_mul 2))

theorem core_arithmetic_le_of_log_exp_lem {h s ϱ p PolynomialRingsNs1864 h_step_hyp_9336 : ℝ} (hh : 0 < h) (hs : 0 < s) (h_lt_hyp_82 : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s PolynomialRingsNs1864 h_step_hyp_9336) : ϱ ≤ PolynomialRingsNs1864 + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have k : ∀ {y : ℝ}, 0 < y → ∀ x, Real.exp (x * Real.log y / s) = y ^ (x / s) := fun hy x => by
    rw [Real.rpow_def_of_pos hy]; congr 1; ring
  have q : (s - h) / s = 1 - h / s := by field_simp
  by_contra hlt
  have X : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp <| ((Real.tendsto_log_atTop.comp <|
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hh
      |>.atTop_div_const hs)
  obtain ⟨n, hn⟩ := ((X.atTop_mul_const (sub_pos.2 (not_le.1 hlt))).eventually_gt_atTop
    (2 * (h_step_hyp_9336 ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  have := H n
  simp only [bound, CoreArithmeticNs3798.combinatorics_graph_le_lem_538, mul_zero, zero_mul, zero_div, Real.exp_zero, one_pow, one_mul, k h_lt_hyp_82,
    k hp, div_self hs.ne', Real.rpow_one, q] at this
  linarith

theorem tendsto_le_lem {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) :
    x ≤ y + c * D ^ e :=
  ge_of_tendsto ((((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add
    y).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] D) _)
    (eventually_nhdsWithin_of_forall fun p hp => H p hp)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
