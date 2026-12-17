import Mathlib
import Proofs.Matrix.MatrixDetLinIndep4
import Proofs.Matrix.MatrixContinuousDistLe
import Proofs.Matrix.MatrixComplexNorm19

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology aux_sym_9078.aux_sym_5475.MatrixContinuousNs aux_sym_9078.aux_sym_5475.MatrixComplexNs

variable {g : ℕ}

private def auxDef_11727 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private def aux_sym_4133 (n : Fin g → ℤ) : (complexDef_360 g × (Fin g → ℂ)) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => 2 * Real.pi * I * (auxDef_11727 n ⬝ᵥ sym e.1 *ᵥ auxDef_11727 n / 2 + auxDef_11727 n ⬝ᵥ e.2)
      map_add' := fun e e' => by
        simp only [Prod.fst_add, Prod.snd_add, aux_eq_lem_14727, add_mulVec, dotProduct_add]
        ring
      map_smul' := fun c e => by
        simp only [Prod.smul_fst, Prod.smul_snd, eq_of_complex_lem_64, smul_mulVec, dotProduct_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }

private lemma eq_of_complex_lem_1051 (n : Fin g → ℤ) (e : complexDef_360 g × (Fin g → ℂ)) :
    aux_sym_4133 n e = 2 * Real.pi * I * (auxDef_11727 n ⬝ᵥ sym e.1 *ᵥ auxDef_11727 n / 2 + auxDef_11727 n ⬝ᵥ e.2) :=
  rfl

private def aux_sym_3028 (y : aux_sym_8611 g → ℂ) : Fin g → ℂ := fun j => -y (.inr j)

private def aux_sym_9395 (y : aux_sym_8611 g → ℂ) : Fin g → ℂ := fun j => y (.inl j)

private def complexDef_41 (v : complexDef_360 g) (y : aux_sym_8611 g → ℂ) : ℂ :=
  ex (aux_sym_3028 y ⬝ᵥ sym v *ᵥ aux_sym_3028 y / 2 + aux_sym_3028 y ⬝ᵥ aux_sym_9395 y / 2)

private def aux_sym_7467 (v : complexDef_360 g) (y : aux_sym_8611 g → ℂ) : Fin g → ℂ :=
  sym v *ᵥ aux_sym_3028 y + aux_sym_9395 y

private lemma complex_analytic_lem_148 (k : aux_sym_6959 g) (q : complexDef_360 g × (aux_sym_8611 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => p.1 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (complexDef_360 g) (aux_sym_8611 g → ℂ))).analyticAt q

private lemma complex_analytic_lem_64 (k : aux_sym_8611 g) (q : complexDef_360 g × (aux_sym_8611 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => p.2 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (complexDef_360 g) (aux_sym_8611 g → ℂ))).analyticAt q

private lemma complex_analytic_lem_149 (i j : Fin g) (q : complexDef_360 g × (aux_sym_8611 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => sym p.1 i j) q := by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left h]
    exact complex_analytic_lem_148 _ q
  · simp only [sym, of_apply, dite_eq_right h]
    exact complex_analytic_lem_148 _ q

private lemma complex_analytic_lem_104 (q : complexDef_360 g × (aux_sym_8611 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => aux_sym_7467 p.1 p.2) q := by
  show AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => fun i => aux_sym_7467 p.1 p.2 i) q
  refine AnalyticAt.pi fun i => ?_
  have h1 := fun j => complex_analytic_lem_149 i j q
  have h2 := fun k => complex_analytic_lem_64 (g := g) k q
  simp only [aux_sym_7467, Pi.add_apply, mulVec, dotProduct, aux_sym_3028, aux_sym_9395]
  fun_prop

private lemma complex_analytic_lem_55 (q : complexDef_360 g × (aux_sym_8611 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => complexDef_41 p.1 p.2) q := by
  have h1 := fun i j => complex_analytic_lem_149 (g := g) i j q
  have h2 := fun k => complex_analytic_lem_64 (g := g) k q
  simp only [complexDef_41, ex, mulVec, dotProduct, aux_sym_3028, aux_sym_9395]
  fun_prop


private lemma norm_le_lem_125 (n : Fin g → ℤ) :
    ‖aux_sym_4133 n‖ ≤ 2 * Real.pi * ((g : ℝ) ^ 2 * ‖auxDef_11727 n‖ ^ 2 + g * ‖auxDef_11727 n‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [eq_of_complex_lem_1051]
  have hQ := (norm_le_lem_264 (auxDef_11727 n) (sym e.1 *ᵥ auxDef_11727 n)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_le_of_complex_lem_108 e.1 (auxDef_11727 n))
      (norm_nonneg _)) (Nat.cast_nonneg g))
  have hL := norm_le_lem_264 (auxDef_11727 n) e.2
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hN := norm_nonneg (auxDef_11727 n)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_48525 : (g : ℝ) ^ 2 * ‖auxDef_11727 n‖ ^ 2 * ‖e.1‖ ≤ (g : ℝ) ^ 2 * ‖auxDef_11727 n‖ ^ 2 * ‖e‖ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2' : (g : ℝ) * ‖auxDef_11727 n‖ * ‖e.2‖ ≤ (g : ℝ) * ‖auxDef_11727 n‖ * ‖e‖ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have aux_sym_1264 : ‖auxDef_11727 n ⬝ᵥ sym e.1 *ᵥ auxDef_11727 n / 2 + auxDef_11727 n ⬝ᵥ e.2‖ ≤
      ‖auxDef_11727 n ⬝ᵥ sym e.1 *ᵥ auxDef_11727 n‖ / 2 + ‖auxDef_11727 n ⬝ᵥ e.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
  have hnn : 0 ≤ ‖auxDef_11727 n ⬝ᵥ sym e.1 *ᵥ auxDef_11727 n‖ := norm_nonneg _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi := Real.pi_pos
  nlinarith

private lemma aux_eq_lem_10102 (A : aux_sym_3628 g) (n : Fin g → ℤ) :
    (auxDef_11727 n ⬝ᵥ A *ᵥ auxDef_11727 n).im = (fun j => (n j : ℝ)) ⬝ᵥ A.map im *ᵥ fun j => (n j : ℝ) := by
  simp [dotProduct, mulVec, auxDef_11727, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

private lemma norm_eq_lem_143 (n : Fin g → ℤ) : ‖(fun j => (n j : ℝ))‖ = ‖auxDef_11727 n‖ := by
  have h : ∀ j, ‖(n j : ℝ)‖ = ‖auxDef_11727 n j‖ := fun j => by simp [auxDef_11727]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · rw [h j]
    exact norm_le_pi_norm (auxDef_11727 n) j
  · rw [← h j]
    exact norm_le_pi_norm (fun j => (n j : ℝ)) j

private lemma norm_le_of_complex_lem_105 {v : complexDef_360 g} {m : ℝ}
    (hm : ∀ x : Fin g → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (sym v).map im *ᵥ x) (n : Fin g → ℤ) (z : Fin g → ℂ) :
    (aux_sym_4133 n (v, z)).re ≤ -(Real.pi * m * ‖auxDef_11727 n‖ ^ 2) + 2 * Real.pi * g * ‖z‖ * ‖auxDef_11727 n‖ := by
  have aux_sym_8919 : (aux_sym_4133 n (v, z)).re = -(Real.pi * (auxDef_11727 n ⬝ᵥ sym v *ᵥ auxDef_11727 n).im) -
      2 * Real.pi * (auxDef_11727 n ⬝ᵥ z).im := by
    rw [eq_of_complex_lem_1051]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hQ := hm (fun j => (n j : ℝ))
  rw [norm_eq_lem_143, ← aux_eq_lem_10102] at hQ
  have hL : -(auxDef_11727 n ⬝ᵥ z).im ≤ g * (‖auxDef_11727 n‖ * ‖z‖) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_le_lem_264 _ _))
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hQ hpi.le
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [aux_sym_8919]
  nlinarith

private lemma eq_of_complex_lem_141 (v : complexDef_360 g) (y η : aux_sym_8611 g → ℂ) (s : ℂ) :
    aux_sym_7467 v (y + s • η) = aux_sym_7467 v y + s • aux_sym_7467 v η := by
  have h1 : aux_sym_3028 (y + s • η) = aux_sym_3028 y + s • aux_sym_3028 η := by
    ext j; simp only [aux_sym_3028, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : aux_sym_9395 (y + s • η) = aux_sym_9395 y + s • aux_sym_9395 η := by
    ext j; simp only [aux_sym_9395, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [aux_sym_7467, h1, h2, mulVec_add, mulVec_smul, smul_add]
  abel

private lemma exp_eq_of_complex_lem_3 (v : complexDef_360 g) (y η : aux_sym_8611 g → ℂ) (s : ℂ) :
    complexDef_41 v (y + s • η) = exp (2 * Real.pi * I *
      ((aux_sym_3028 y ⬝ᵥ sym v *ᵥ aux_sym_3028 y / 2 + aux_sym_3028 y ⬝ᵥ aux_sym_9395 y / 2) +
        s * (aux_sym_3028 η ⬝ᵥ sym v *ᵥ aux_sym_3028 y +
          (aux_sym_3028 η ⬝ᵥ aux_sym_9395 y + aux_sym_3028 y ⬝ᵥ aux_sym_9395 η) / 2) +
        s ^ 2 * (aux_sym_3028 η ⬝ᵥ sym v *ᵥ aux_sym_3028 η / 2 + aux_sym_3028 η ⬝ᵥ aux_sym_9395 η / 2))) := by
  have h1 : aux_sym_3028 (y + s • η) = aux_sym_3028 y + s • aux_sym_3028 η := by
    ext j; simp only [aux_sym_3028, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : aux_sym_9395 (y + s • η) = aux_sym_9395 y + s • aux_sym_9395 η := by
    ext j; simp only [aux_sym_9395, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := eq_of_complex_lem_152 (aux_lem_21210 v) (aux_sym_3028 y) (aux_sym_3028 η)
  rw [complexDef_41, ex, h1, h2]
  congr 1
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hc]
  ring

private lemma matrix_complex_eq_lem_46 (η X : aux_sym_8611 g → ℂ) :
    η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ X = (fun j => η (.inr j)) ⬝ᵥ (fun j => X (.inl j)) -
      (fun j => η (.inl j)) ⬝ᵥ (fun j => X (.inr j)) := by
  simp only [Matrix.J, dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    zero_mulVec, neg_mulVec, one_mulVec, Pi.neg_apply, zero_add, add_zero,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  ring
private lemma exp_eq_of_complex_lem_12 (v : complexDef_360 g) (y : aux_sym_8611 g → ℂ) (n : Fin g → ℤ) :
    auxDef_2845 (sym v) y n = complexDef_41 v y * exp (aux_sym_4133 n (v, aux_sym_7467 v y)) := by
  have hs := aux_lem_21210 v
  have e1 : aux_sym_3028 y = fun j => -y (.inr j) := rfl
  have e2 : aux_sym_9395 y = fun j => y (.inl j) := rfl
  have aux_sym_7858 : auxDef_11727 n = fun j => (n j : ℂ) := rfl
  simp only [auxDef_2845, complexDef_41, eq_of_complex_lem_1051, aux_sym_7467, ex, e1, e2, aux_sym_7858]
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ u w : Fin g → ℂ, u ⬝ᵥ sym v *ᵥ w = w ⬝ᵥ sym v *ᵥ u := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  set a : Fin g → ℂ := fun j => -y (.inr j)
  set b : Fin g → ℂ := fun j => y (.inl j)
  set m : Fin g → ℂ := fun j => (n j : ℂ)
  have hu : (fun j => (n j : ℂ) - y (.inr j)) = m + a := by
    ext j; simp [m, a, sub_eq_add_neg]
  have hy : (fun j => y (.inr j)) = -a := by ext j; simp [a]
  rw [hu, hy, key (m + a) (m + a)]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, neg_dotProduct]
  rw [key a m]
  ring

private lemma exp_sum_eq_of_complex_lem_2 (v : complexDef_360 g) (y : aux_sym_8611 g → ℂ) :
    auxDef_12410 (sym v) y = complexDef_41 v y * ∑' n, exp (aux_sym_4133 n (v, aux_sym_7467 v y)) := by
  simp only [auxDef_12410, exp_eq_of_complex_lem_12, tsum_mul_left]

private lemma norm_exp_exists_of_complex_lem {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) (z : Fin g → ℂ) :
    ∃ r > 0, Summable fun n : Fin g → ℤ =>
      (1 + ‖auxDef_11727 n‖) * Real.exp ((aux_sym_4133 n (v, z)).re + r * ‖aux_sym_4133 n‖) := by
  obtain ⟨-, hY⟩ : sym v ∈ aux_sym_5808 g := aux_sym_6589
  obtain ⟨m, hm, h_step_50965⟩ := norm_le_of_matrix_lem hY
  set r : ℝ := m / (4 * ((g : ℝ) ^ 2 + 1)) with hr
  have hr0 : 0 < r := by positivity
  have h_step_47391 : r * (g : ℝ) ^ 2 ≤ m / 4 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (g : ℝ)]
  set D : ℝ := 2 * Real.pi * g * (‖z‖ + r) with hD
  set c : ℝ := 1 / ((g : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcg : c * g ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  set K : ℝ := (D + 2) ^ 2 / (2 * Real.pi * m) with hK
  have hpi := Real.pi_pos
  refine ⟨r, hr0, ((prod_lem_80 (fun x => (Real.exp_pos _).le)
    (exp_lem_19 hc0) g).mul_left (Real.exp K)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_⟩
  have aux_sym_6804 : 0 ≤ ‖auxDef_11727 n‖ := norm_nonneg _
  have hnorm := norm_le_lem_125 n
  have aux_sym_8919 := norm_le_of_complex_lem_105 h_step_50965 n z
  have hsum : c * ∑ j, |(n j : ℝ)| ≤ ‖auxDef_11727 n‖ := by
    have hs1 : ∑ j, |(n j : ℝ)| ≤ g * ‖auxDef_11727 n‖ :=
      calc ∑ j, |(n j : ℝ)| ≤ ∑ _j : Fin g, ‖auxDef_11727 n‖ := Finset.sum_le_sum fun j _ => by
            have hj : |(n j : ℝ)| = ‖auxDef_11727 n j‖ := by simp [auxDef_11727]
            rw [hj]
            exact norm_le_pi_norm (auxDef_11727 n) j
        _ = g * ‖auxDef_11727 n‖ := by simp
    nlinarith [mul_le_mul_of_nonneg_left hs1 hc0.le, mul_le_mul_of_nonneg_right hcg aux_sym_6804]
  have aux_sym_8200 : ∏ j, Real.exp (-(c * |(n j : ℝ)|)) = Real.exp (-(c * ∑ j, |(n j : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [aux_sym_8200, ← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left hnorm hr0.le
  have h2 : 2 * Real.pi * (r * (g : ℝ) ^ 2) * ‖auxDef_11727 n‖ ^ 2 ≤
      2 * Real.pi * (m / 4) * ‖auxDef_11727 n‖ ^ 2 := by gcongr
  have hsq : -(Real.pi * m / 2) * ‖auxDef_11727 n‖ ^ 2 + (D + 2) * ‖auxDef_11727 n‖ ≤ K := by
    rw [← sub_nonneg]
    have h : K - (-(Real.pi * m / 2) * ‖auxDef_11727 n‖ ^ 2 + (D + 2) * ‖auxDef_11727 n‖) =
        (Real.pi * m * ‖auxDef_11727 n‖ - (D + 2)) ^ 2 / (2 * Real.pi * m) := by
      rw [hK]
      field_simp
      ring
    rw [h]
    positivity
  calc (1 + ‖auxDef_11727 n‖) * Real.exp ((aux_sym_4133 n (v, z)).re + r * ‖aux_sym_4133 n‖)
      ≤ Real.exp ‖auxDef_11727 n‖ * Real.exp ((aux_sym_4133 n (v, z)).re + r * ‖aux_sym_4133 n‖) := by
        gcongr
        linarith [Real.add_one_le_exp ‖auxDef_11727 n‖]
    _ = Real.exp (‖auxDef_11727 n‖ + ((aux_sym_4133 n (v, z)).re + r * ‖aux_sym_4133 n‖)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (K + -(c * ∑ j, |(n j : ℝ)|)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hD] at hsq
        nlinarith

private lemma exp_of_complex_dist_lem {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ι → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {e e' : E} {r : ℝ}
    (hs : Summable fun n => ‖c n‖ * Real.exp ((ℓ n e).re + r * ‖ℓ n‖)) (he : e' ∈ Metric.ball e r) :
    Summable fun n => c n * exp (ℓ n e') := by
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have h1 : (ℓ n e').re = (ℓ n e).re + (ℓ n (e' - e)).re := by simp [map_sub]
  have h2 : (ℓ n (e' - e)).re ≤ ‖ℓ n‖ * ‖e' - e‖ :=
    (re_le_norm _).trans ((ℓ n).le_opNorm _)
  have h3 : ‖e' - e‖ < r := by rwa [← dist_eq_norm]
  nlinarith [norm_nonneg (ℓ n), norm_nonneg (e' - e)]

private lemma aux_eq_lem_5885 (v : complexDef_360 g) (y : aux_sym_8611 g → ℂ) (j : Fin g)
    (h1 : Summable fun n => exp (aux_sym_4133 n (v, aux_sym_7467 v y)))
    (h2 : Summable fun n => auxDef_11727 n j * exp (aux_sym_4133 n (v, aux_sym_7467 v y))) :
    aux_sym_10000 (sym v) y j = complexDef_41 v y * (∑' n, auxDef_11727 n j * exp (aux_sym_4133 n (v, aux_sym_7467 v y)) +
      aux_sym_3028 y j * ∑' n, exp (aux_sym_4133 n (v, aux_sym_7467 v y))) := by
  have h_step_12338 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * auxDef_2845 (sym v) y n =
      complexDef_41 v y * (auxDef_11727 n j * exp (aux_sym_4133 n (v, aux_sym_7467 v y)) +
        aux_sym_3028 y j * exp (aux_sym_4133 n (v, aux_sym_7467 v y))) := by
    intro n
    rw [exp_eq_of_complex_lem_12]
    simp only [auxDef_11727, aux_sym_3028]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * auxDef_2845 (sym v) y n = _
  simp_rw [h_step_12338]
  rw [tsum_mul_left, h2.tsum_add (h1.mul_left _), tsum_mul_left]

private lemma complex_eq_lem_717 (τ : aux_sym_3628 g) (y : aux_sym_8611 g → ℚ) : aux_sym_5344 τ y = auxDef_12410 τ fun i => (y i : ℂ) := by
  simp only [aux_sym_5344, auxDef_12410, auxDef_2845]
  congr 1
  ext n
  congr 1
  have hu : (fun j => (n j : ℂ) + -((y (.inr j) : ℚ) : ℂ)) = fun j => (n j : ℂ) - ((y (.inr j) : ℚ) : ℂ) := by
    ext j; ring
  have ha : (fun j => -((y (.inr j) : ℚ) : ℂ)) = -fun j => ((y (.inr j) : ℚ) : ℂ) := rfl
  rw [hu, ha, neg_dotProduct]
  ring

private lemma complex_analytic_lem_89 (hM : complexAnalyticDerivDef_4) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) (y : aux_sym_8611 g → ℂ) :
    AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => auxDef_12410 (sym p.1) p.2) (v, y) := by
  obtain ⟨r, hr, hs⟩ := norm_exp_exists_of_complex_lem aux_sym_6589 (aux_sym_7467 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((aux_sym_4133 n (v, aux_sym_7467 v y)).re + r * ‖aux_sym_4133 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (auxDef_11727 n)]
  have hG := (hM (complexDef_360 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) aux_sym_4133
    (v, aux_sym_7467 v y) r hr hs1).1
  have hcomp : AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => (p.1, aux_sym_7467 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (complex_analytic_lem_104 _)
  refine ((complex_analytic_lem_55 (v, y)).mul (hG.comp_of_eq hcomp rfl)).congr
    (Eventually.of_forall fun p => ?_)
  show complexDef_41 p.1 p.2 * ∑' n, 1 * exp (aux_sym_4133 n (p.1, aux_sym_7467 p.1 p.2)) =
    auxDef_12410 (sym p.1) p.2
  rw [exp_sum_eq_of_complex_lem_2]
  simp only [one_mul]

private lemma complex_analytic_lem_46 (hM : complexAnalyticDerivDef_4) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) (y : aux_sym_8611 g → ℂ) (j : Fin g) :
    AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => aux_sym_10000 (sym p.1) p.2 j) (v, y) := by
  obtain ⟨r, hr, hs⟩ := norm_exp_exists_of_complex_lem aux_sym_6589 (aux_sym_7467 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((aux_sym_4133 n (v, aux_sym_7467 v y)).re + r * ‖aux_sym_4133 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (auxDef_11727 n)]
  have hsj : Summable fun n : Fin g → ℤ =>
      ‖auxDef_11727 n j‖ * Real.exp ((aux_sym_4133 n (v, aux_sym_7467 v y)).re + r * ‖aux_sym_4133 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      gcongr
      linarith [norm_le_pi_norm (auxDef_11727 n) j]
  have hG := (hM (complexDef_360 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) aux_sym_4133
    (v, aux_sym_7467 v y) r hr hs1).1
  have hH := (hM (complexDef_360 g × (Fin g → ℂ)) (Fin g → ℤ) (fun n => auxDef_11727 n j) aux_sym_4133
    (v, aux_sym_7467 v y) r hr hsj).1
  have hcomp : AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => (p.1, aux_sym_7467 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (complex_analytic_lem_104 _)
  have hu : AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => aux_sym_3028 p.2 j) (v, y) :=
    (complex_analytic_lem_64 _ (v, y)).neg
  refine ((complex_analytic_lem_55 (v, y)).mul ((hH.comp_of_eq hcomp rfl).add
    (hu.mul (hG.comp_of_eq hcomp rfl)))).congr ?_
  have hball : ∀ᶠ p in 𝓝 (v, y), (p.1, aux_sym_7467 p.1 p.2) ∈ Metric.ball (v, aux_sym_7467 v y) r :=
    hcomp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hball] with p hp
  rw [aux_eq_lem_5885 p.1 p.2 j (by simpa using exp_of_complex_dist_lem hs1 hp) (exp_of_complex_dist_lem hsj hp)]
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, one_mul]

private lemma matrix_complex_eq_lem_42 (hM : complexAnalyticDerivDef_4) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) (y : aux_sym_8611 g → ℂ) (η : aux_sym_8611 g → ℂ) :
    fderiv ℂ (auxDef_12410 (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : aux_sym_3628 g) *ᵥ aux_sym_10000 (sym v) y + (auxDef_12410 (sym v) y / 2) • y)) := by
  have hτ := aux_lem_21210 v
  obtain ⟨r, hr, hs⟩ := norm_exp_exists_of_complex_lem aux_sym_6589 (aux_sym_7467 v y)
  set e0 : complexDef_360 g × (Fin g → ℂ) := (v, aux_sym_7467 v y) with he0
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(fun _ => (1 : ℂ)) n‖ * Real.exp ((aux_sym_4133 n e0).re + r * ‖aux_sym_4133 n‖) := by
    refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rw [norm_one]
    gcongr
    linarith [norm_nonneg (auxDef_11727 n)]
  obtain ⟨hA, hD⟩ := hM (complexDef_360 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => 1) aux_sym_4133 e0 r hr hs1
  simp only [one_mul] at hA hD
  set G : complexDef_360 g × (Fin g → ℂ) → ℂ := fun e => ∑' n, exp (aux_sym_4133 n e) with hG
  have hsj : ∀ j, Summable fun n => auxDef_11727 n j * exp (aux_sym_4133 n e0) := fun j =>
    exp_of_complex_dist_lem (c := fun n => auxDef_11727 n j) (hs.of_nonneg_of_le (fun n => by positivity)
      (fun n => by gcongr; exact (norm_le_pi_norm (auxDef_11727 n) j).trans (le_add_of_nonneg_left zero_le_one)))
      (Metric.mem_ball_self hr)
  have hs0 : Summable fun n => exp (aux_sym_4133 n e0) := by
    simpa using exp_of_complex_dist_lem hs1 (Metric.mem_ball_self hr)
  set S : Fin g → ℂ := fun j => ∑' n, auxDef_11727 n j * exp (aux_sym_4133 n e0) with hS
  set P := complexDef_41 v y with hP
  have hW : aux_sym_10000 (sym v) y = P • (S + G e0 • aux_sym_3028 y) := by
    ext j
    rw [aux_eq_lem_5885 v y j hs0 (hsj j)]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS, hG]
    ring
  have hT : auxDef_12410 (sym v) y = P * G e0 := exp_sum_eq_of_complex_lem_2 v y
  set w : complexDef_360 g × (Fin g → ℂ) := (0, aux_sym_7467 v η) with hw
  have h_step_10580 : fderiv ℂ G e0 w = 2 * Real.pi * I * (aux_sym_7467 v η ⬝ᵥ S) := by
    refine (hD w).unique ?_
    have hsum := (hasSum_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsj j).hasSum.mul_left (aux_sym_7467 v η j))).mul_left (2 * Real.pi * I)
    convert hsum using 1
    swap
    · simp only [dotProduct, hS]
    funext n
    rw [eq_of_complex_lem_1051, hw, aux_eq_zero_lem_1419, zero_mulVec, dotProduct_zero, zero_div, zero_add, dotProduct,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [auxDef_11727]
    ring
  have hdiff : DifferentiableAt ℂ (auxDef_12410 (sym v)) y := by
    have h := (complex_analytic_lem_89 hM aux_sym_6589 y).differentiableAt
    have hc : DifferentiableAt ℂ (fun y' : aux_sym_8611 g → ℂ => ((v, y') : complexDef_360 g × (aux_sym_8611 g → ℂ))) y := by fun_prop
    exact h.comp y hc
  have h_step_39849 : HasDerivAt (fun s : ℂ => y + s • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add y
  have h1 : HasDerivAt (fun s : ℂ => auxDef_12410 (sym v) (y + s • η)) (fderiv ℂ (auxDef_12410 (sym v)) y η) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_step_39849 (by simp)
  set aux_sym_9284 := aux_sym_3028 y ⬝ᵥ sym v *ᵥ aux_sym_3028 y / 2 + aux_sym_3028 y ⬝ᵥ aux_sym_9395 y / 2 with h_step_17208
  set aux_sym_4884 := aux_sym_3028 η ⬝ᵥ sym v *ᵥ aux_sym_3028 y +
    (aux_sym_3028 η ⬝ᵥ aux_sym_9395 y + aux_sym_3028 y ⬝ᵥ aux_sym_9395 η) / 2 with h_step_8187
  set aux_sym_6486 := aux_sym_3028 η ⬝ᵥ sym v *ᵥ aux_sym_3028 η / 2 + aux_sym_3028 η ⬝ᵥ aux_sym_9395 η / 2 with h_step_21208
  have h_step_55675 : (fun s : ℂ => auxDef_12410 (sym v) (y + s • η)) =
      fun s => exp (2 * Real.pi * I * (aux_sym_9284 + s * aux_sym_4884 + s ^ 2 * aux_sym_6486)) * G (e0 + s • w) := by
    funext s
    rw [exp_sum_eq_of_complex_lem_2, exp_eq_of_complex_lem_3, eq_of_complex_lem_141]
    simp only [he0, hw, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hG]
    rfl
  have hE : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (aux_sym_9284 + s * aux_sym_4884 + s ^ 2 * aux_sym_6486)))
      (exp (2 * Real.pi * I * aux_sym_9284) * (2 * Real.pi * I * aux_sym_4884)) 0 := by
    have hq : HasDerivAt (fun s : ℂ => 2 * Real.pi * I * (aux_sym_9284 + s * aux_sym_4884 + s ^ 2 * aux_sym_6486))
        (2 * Real.pi * I * aux_sym_4884) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).mul_const aux_sym_4884).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul_const aux_sym_6486)).const_add aux_sym_9284).const_mul (2 * Real.pi * I)
      convert this using 1
      · funext s; simp only [id, Pi.add_apply]; ring
      · simp
    convert hq.cexp using 1
    simp
  have h_step_8205 : HasDerivAt (fun s : ℂ => e0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add e0
  have h_step_46039 : HasDerivAt (fun s : ℂ => G (e0 + s • w)) (fderiv ℂ G e0 w) 0 :=
    hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_step_8205 (by simp)
  have h2 : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (aux_sym_9284 + s * aux_sym_4884 + s ^ 2 * aux_sym_6486)) * G (e0 + s • w))
      (exp (2 * Real.pi * I * aux_sym_9284) * (2 * Real.pi * I * aux_sym_4884) * G e0 +
        exp (2 * Real.pi * I * aux_sym_9284) * fderiv ℂ G e0 w) 0 := by
    convert hE.mul h_step_46039 using 1
    simp
  rw [← h_step_55675] at h2
  rw [h1.unique h2, h_step_10580, hW, hT]
  have hPQ : exp (2 * Real.pi * I * aux_sym_9284) = P := rfl
  rw [hPQ, matrix_complex_eq_lem_46]
  have e1 : (fun j => η (Sum.inr j)) = -aux_sym_3028 η := by ext j; simp [aux_sym_3028]
  have e2 : (fun j => η (Sum.inl j)) = aux_sym_9395 η := rfl
  have aux_sym_7858 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : aux_sym_3628 g) *ᵥ V + c • y) (Sum.inl j)) =
      sym v *ᵥ V + c • aux_sym_9395 y := by
    intro V c; ext j; simp [fromRows_mulVec, aux_sym_9395]
  have aux_sym_755 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : aux_sym_3628 g) *ᵥ V + c • y) (Sum.inr j)) =
      V - c • aux_sym_3028 y := by
    intro V c; ext j; simp [fromRows_mulVec, aux_sym_3028, sub_eq_add_neg]
  rw [e1, e2, aux_sym_7858, aux_sym_755, h_step_8187]
  have aux_sym_5336 : (sym v *ᵥ aux_sym_3028 η) ⬝ᵥ S = aux_sym_3028 η ⬝ᵥ sym v *ᵥ S := by
    rw [dotProduct_comm, eq_of_complex_lem_152 hτ]
  have aux_sym_5555 : aux_sym_3028 y ⬝ᵥ aux_sym_9395 η = aux_sym_9395 η ⬝ᵥ aux_sym_3028 y := dotProduct_comm _ _
  simp only [aux_sym_7467, add_dotProduct, dotProduct_add, dotProduct_sub, neg_dotProduct, dotProduct_smul,
    mulVec_add, mulVec_smul, smul_eq_mul, aux_sym_5336, aux_sym_5555]
  ring

private lemma complex_ne_zero_lem_78 {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) (y : aux_sym_8611 g → ℂ) (t : Fin g → ℂ) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      aux_sym_10000 (sym v) (y + fromRows (sym v) (1 : aux_sym_3628 g) *ᵥ t) = κ • (aux_sym_10000 (sym v) y - auxDef_12410 (sym v) y • t) := by
  obtain ⟨r, hr, hS⟩ := norm_exp_exists_of_complex_lem aux_sym_6589 (aux_sym_7467 v y)
  have hle : ∀ (c : (Fin g → ℤ) → ℂ), (∀ n, ‖c n‖ ≤ 1 + ‖auxDef_11727 n‖) →
      Summable fun n => c n * exp (aux_sym_4133 n (v, aux_sym_7467 v y)) := fun c hc =>
    exp_of_complex_dist_lem (hS.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le)) (Metric.mem_ball_self hr)
  have h1 : Summable fun n => exp (aux_sym_4133 n (v, aux_sym_7467 v y)) := by
    simpa using hle (fun _ => 1) (fun n => by simp)
  have h2 : ∀ j, Summable fun n => auxDef_11727 n j * exp (aux_sym_4133 n (v, aux_sym_7467 v y)) := fun j =>
    hle (fun n => auxDef_11727 n j) (fun n => (norm_le_pi_norm (auxDef_11727 n) j).trans (le_add_of_nonneg_left zero_le_one))
  have s1 : Summable fun n => auxDef_2845 (sym v) y n := by
    simp_rw [exp_eq_of_complex_lem_12]
    exact h1.mul_left _
  have s2 : ∀ j, Summable fun n : Fin g → ℤ => ((n j : ℂ) - y (.inr j)) * auxDef_2845 (sym v) y n := by
    intro j
    have h_step_12338 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * auxDef_2845 (sym v) y n =
        complexDef_41 v y * (auxDef_11727 n j * exp (aux_sym_4133 n (v, aux_sym_7467 v y)) +
          aux_sym_3028 y j * exp (aux_sym_4133 n (v, aux_sym_7467 v y))) := by
      intro n
      rw [exp_eq_of_complex_lem_12]
      simp only [auxDef_11727, aux_sym_3028]
      ring
    simp_rw [h_step_12338]
    exact ((h2 j).add (h1.mul_left _)).mul_left _
  set τ := sym v
  set y' := y + fromRows τ (1 : aux_sym_3628 g) *ᵥ t with hy'
  set b : Fin g → ℂ := fun j => y (.inl j)
  set c : Fin g → ℂ := fun j => y (.inr j)
  have hsymm : ∀ p q : Fin g → ℂ, p ⬝ᵥ τ *ᵥ q = q ⬝ᵥ τ *ᵥ p := by
    intro p q
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, (aux_lem_21210 v).eq]
  refine ⟨ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2), Complex.exp_ne_zero _, ?_⟩
  have hT : ∀ n : Fin g → ℤ, auxDef_2845 τ y' n = ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) * auxDef_2845 τ y n := by
    intro n
    set u : Fin g → ℂ := fun j => (n j : ℂ) - y (.inr j)
    have hu' : (fun j => (n j : ℂ) - y' (.inr j)) = u - t := by
      funext j
      simp [hy', u, fromRows_mulVec]
      ring
    have hb' : (fun j => y' (.inl j)) = b + τ *ᵥ t := by
      funext j
      simp [hy', b, fromRows_mulVec]
    have hc' : (fun j => y' (.inr j)) = c + t := by
      funext j
      simp [hy', c, fromRows_mulVec]
    simp only [auxDef_2845, ex]
    rw [hu', hb', hc', ← Complex.exp_add]
    congr 1
    have h3 := hsymm t u
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub]
    linear_combination (-(2 * Real.pi * I) / 2) * h3
  funext j
  have hw : ∀ n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * auxDef_2845 τ y' n =
      ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) *
        (((n j : ℂ) - y (.inr j)) * auxDef_2845 τ y n - t j * auxDef_2845 τ y n) := by
    intro n
    rw [hT]
    simp [hy', fromRows_mulVec]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * auxDef_2845 τ y' n = _
  simp_rw [hw]
  rw [tsum_mul_left, (s2 j).tsum_sub (s1.mul_left _), tsum_mul_left]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, aux_sym_10000, auxDef_12410]
  ring

theorem aux_lem_4323 : auxDef_7577 := fun hM _ =>
  ⟨fun τ y => complex_eq_lem_717 τ y, fun _ aux_sym_6589 y =>
    ⟨complex_analytic_lem_89 hM aux_sym_6589 y, fun j => complex_analytic_lem_46 hM aux_sym_6589 y j, fun η => matrix_complex_eq_lem_42 hM aux_sym_6589 y η,
      fun t => complex_ne_zero_lem_78 aux_sym_6589 y t⟩⟩

end aux_sym_9078.aux_sym_5475
