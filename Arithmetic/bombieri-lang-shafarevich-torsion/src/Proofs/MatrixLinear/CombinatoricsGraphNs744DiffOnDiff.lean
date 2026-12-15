import Mathlib
import Proofs.CoreArithmetic.ACoreArithmeticLe
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228
import Proofs.MatrixLinear.MatrixLinearNs778SchemesCurvesNs4
import Proofs.CoreArithmetic.CombinatoricsGraphNs744TensorLiouvilleEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs744NormSumLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs744

open Complex Metric Polynomial

theorem diff_on_diff_prop_lem_26 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (w : Fin (δ + 1) → Fin N → ℂ) : DifferentiableOn ℂ (sumDef_542 g w) MatrixLinearNs4 := by
  intro u hu
  have h_ne_zero_hyp_298 : ∀ j, DifferentiableAt ℂ (fun v => g j (complexAnalyticDef_42 v)) u := fun j =>
    ((hg j).differentiableAt (isOpen_ball.mem_nhds (core_arithmetic_lt_lem_606 hu))).comp u (diff_eq_lem_44 u)
  apply DifferentiableAt.differentiableWithinAt
  unfold sumDef_542
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact DifferentiableAt.fun_sum (fun j _ => (h_ne_zero_hyp_298 j).const_mul _)

theorem matrix_linear_prop_lem_646 {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ}
    (h : IsDiffOnDiffNormExistsPred μ κ ρ (fun v => f (ζ + v)) 0) : IsDiffOnDiffNormExistsPred μ κ ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  have matrix_linear_eq_lem_13314 : ∀ m, artinGaloisDef_152 m (fun v => f (ζ + v)) 0 = artinGaloisDef_152 m f ζ := by
    intro m
    unfold artinGaloisDef_152
    rw [iteratedDeriv_comp_const_add]
    simp
  refine ⟨h1, ?_, l, hl, by rwa [← matrix_linear_eq_lem_13314], fun t ht => ?_⟩
  · have hc := hd.comp (s := ball ζ (2 * ρ)) (f := fun t => t - ζ) (by fun_prop)
      (fun t ht => by simpa [mem_ball, dist_eq_norm] using ht)
    exact hc.congr (fun t _ => by simp)
  · have := hb (t - ζ) (by simpa [mem_closedBall, dist_eq_norm] using ht)
    rw [← matrix_linear_eq_lem_13314]
    simpa using this

theorem matrix_linear_eq_of_diff_on_diff_lem_2 {f g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) {ζ : ℂ} (hζ : ζ ∈ s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) (l : ℕ) :
    artinGaloisDef_152 l (fun v => f v + g v) ζ = artinGaloisDef_152 l f ζ + artinGaloisDef_152 l g ζ := by
  unfold artinGaloisDef_152
  rw [iteratedDeriv_fun_add ((hf.contDiffOn hs).contDiffAt (hs.mem_nhds hζ))
    ((hg.contDiffOn hs).contDiffAt (hs.mem_nhds hζ)), smul_add]

theorem matrix_linear_prop_of_sum_lem_100 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (ζ : ℂ) :
    ∃ w' : Fin (δ + 1) → Fin N → ℂ, ∀ v : ℂ,
      sumDef_542 g w (ζ + v) = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * coreArithmeticDef_2214 g w' j (complexAnalyticDef_42 ζ * complexAnalyticDef_42 v) := by
  set P : Fin (δ + 1) → Fin (δ + 1) → ℂ := fun i j => ((X + C ζ) ^ (i : ℕ)).coeff j with hP
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (i : Fin (δ + 1)) (v : ℂ),
      (ζ + v) ^ (i : ℕ) = ∑ j : Fin (δ + 1), P i j * v ^ (j : ℕ) := by
    intro i v
    have h := eval_eq_sum_range' (p := (X + C ζ) ^ (i : ℕ)) (n := δ + 1)
      (by rw [natDegree_pow_X_add_C]; omega) v
    have h2 := Fin.sum_univ_eq_sum_range (fun j => ((X + C ζ) ^ (i : ℕ)).coeff j * v ^ j) (δ + 1)
    rw [← h2] at h
    simp only [eval_pow, eval_add, eval_X, eval_C] at h
    rw [add_comm]
    exact h
  refine ⟨fun j k => ∑ i, P i j * w i k, fun v => ?_⟩
  calc sumDef_542 g w (ζ + v)
      = ∑ i : Fin (δ + 1), ∑ k : Fin N, ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (complexAnalyticDef_42 ζ * complexAnalyticDef_42 v)) := by
        simp only [sumDef_542, tensor_liouville_eq_lem_242, deriv_coeff_nat_deg_le_lem_6, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun j _ => by ring)))
    _ = ∑ k : Fin N, ∑ i : Fin (δ + 1), ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (complexAnalyticDef_42 ζ * complexAnalyticDef_42 v)) := Finset.sum_comm
    _ = ∑ k : Fin N, ∑ j : Fin (δ + 1), ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (complexAnalyticDef_42 ζ * complexAnalyticDef_42 v)) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ j : Fin (δ + 1), ∑ k : Fin N, ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (complexAnalyticDef_42 ζ * complexAnalyticDef_42 v)) := Finset.sum_comm
    _ = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * coreArithmeticDef_2214 g (fun j k => ∑ i, P i j * w i k) j (complexAnalyticDef_42 ζ * complexAnalyticDef_42 v) := by
        simp only [coreArithmeticDef_2214, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun i _ => by ring)))

noncomputable def matrixMatrixDef_114 (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) (v : ℂ) : ℂ :=
  v ^ ((finProdFinEquiv.symm i).1 : ℕ) * complexAnalyticDef_42 ((((finProdFinEquiv.symm i).2 : ℕ) : ℂ) * v)

theorem diff_sum_eq_lem (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) : Differentiable ℂ (matrixMatrixDef_114 δ K i) := by
  unfold matrixMatrixDef_114 complexAnalyticDef_42
  fun_prop

theorem matrix_linear_prop_of_sum_lem_74 (δ K : ℕ) (c : Fin ((δ + 1) * (K + 1)) → ℂ) (v : ℂ) :
    ∑ i, c i * matrixMatrixDef_114 δ K i v = ∑ j : Fin (δ + 1),
      v ^ (j : ℕ) * ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * complexAnalyticDef_42 v ^ (k : ℕ) := by
  rw [← finProdFinEquiv.sum_comp (fun i => c i * matrixMatrixDef_114 δ K i v), Fintype.sum_prod_type]
  simp only [matrixMatrixDef_114, Equiv.symm_apply_apply, core_arithmetic_eq_lem_900, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

theorem abs_lt_lem_326 : IsOpen {v : ℂ | -1 < v.im} := isOpen_lt continuous_const Complex.continuous_im

theorem abs_lt_lem_10 : IsConnected {v : ℂ | -1 < v.im} :=
  ⟨⟨0, by simp⟩, (convex_halfSpace_im_gt (r := -1)).isPreconnected⟩

theorem norm_abs_lt_lem : ball (0 : ℂ) (2 * (1 / 4)) ⊆ {v : ℂ | -1 < v.im} := by
  intro v core_arithmetic_eq_lem_15176
  have h1 : ‖v‖ < 2 * (1 / 4) := by simpa using core_arithmetic_eq_lem_15176
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show -1 < v.im
  linarith

theorem lin_indep_abs_lt_lem (δ K : ℕ) :
    LinearIndependent ℂ (fun i => fun u : ({v : ℂ | -1 < v.im} : Set ℂ) => matrixMatrixDef_114 δ K i u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : ∀ u ∈ MatrixLinearNs4, ∑ j : Fin (δ + 1), u ^ (j : ℕ) *
      (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) j (complexAnalyticDef_42 u) = 0 := by
    intro u hu
    have h0 : 0 < u.im := hu
    have hu' : -1 < u.im := by linarith
    have h := congrFun hc ⟨u, hu'⟩
    have h' : ∑ i, c i * matrixMatrixDef_114 δ K i u = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    rw [matrix_linear_prop_of_sum_lem_74] at h'
    exact h'
  have h7 := PolynomialRingsNs360.A.core_arithmetic_eq_lem_606 δ
    (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) hz
  intro i
  have hc0 := core_arithmetic_eq_zero_of_sum_lem_14
    (fun k => c (finProdFinEquiv ((finProdFinEquiv.symm i).1, k))) _ core_arithmetic_eq_lem_15586 (by
      rintro z ⟨m, rfl⟩
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine h7 (finProdFinEquiv.symm i).1 _ ?_
      show 0 < (Complex.I * ((m : ℂ) + 1)).im
      simpa [Complex.mul_im] using hm)
  have hh := hc0 (finProdFinEquiv.symm i).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hh
  exact hh

noncomputable def sumDef_588 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (p : Fin ((δ + 1) * N)) (u : ℂ) : ℂ :=
  u ^ ((finProdFinEquiv.symm p).1 : ℕ) * g (finProdFinEquiv.symm p).2 (complexAnalyticDef_42 u)

theorem sum_prop_lem {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 * sumDef_588 (δ := δ) g p u =
      sumDef_542 g w u := by
  rw [← finProdFinEquiv.sum_comp (fun p => w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
    sumDef_588 (δ := δ) g p u), Fintype.sum_prod_type]
  simp only [sumDef_588, Equiv.symm_apply_apply, sumDef_542, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem diff_on_diff_prop_lem_6 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (p : Fin ((δ + 1) * N)) : DifferentiableOn ℂ (sumDef_588 (δ := δ) g p) MatrixLinearNs4 := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  unfold sumDef_588
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact ((hg _).differentiableAt (isOpen_ball.mem_nhds (core_arithmetic_lt_lem_606 hu))).comp u
    (diff_eq_lem_44 u)

theorem matrix_linear_eq_lem_6564 : IsConnected MatrixLinearNs4 :=
  ⟨⟨Complex.I, by simp [MatrixLinearNs4]⟩, PolynomialRingsNs360.A.ComplexAnalyticNs116.convex_abs_lt_lem⟩

def MatrixLinearNs650 (S : ℝ) : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im ∧ u.im ≤ S}

theorem compact_abs_eq_lem_8 (S : ℝ) : IsCompact (MatrixLinearNs650 S) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [MatrixLinearNs650, Set.ofPred_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  · refine isBounded_iff_forall_norm_le.2 ⟨2 + |S|, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    have core_arithmetic_eq_of_has_deriv_lem_2 : |u.re| ≤ 2 := abs_le.2 ⟨by linarith, h2⟩
    have core_arithmetic_eq_of_has_deriv_lem : |u.im| ≤ |S| := by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans h4 (le_abs_self S)
    linarith [Complex.norm_le_abs_re_add_abs_im u]

theorem norm_lt_lem_14 {ζ v : ℂ} (hζ : 3 / 4 ≤ ζ.im) (core_arithmetic_eq_lem_15176 : v ∈ ball (0 : ℂ) (1 / 2)) : ζ + v ∈ MatrixLinearNs4 := by
  have h1 : ‖v‖ < 1 / 2 := by simpa using core_arithmetic_eq_lem_15176
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show 0 < (ζ + v).im
  rw [Complex.add_im]
  linarith

theorem matrix_linear_subset_lem_2 (S : ℝ) {ζ : ℂ} (hζ : ζ ∈ MatrixLinearNs650 S) : ball ζ (2 * (1 / 4)) ⊆ MatrixLinearNs4 := by
  intro z hz
  have h : z = ζ + (z - ζ) := by ring
  rw [h]
  have hz' : ‖z - ζ‖ < 2 * (1 / 4) := by simpa [dist_eq_norm] using hz
  exact norm_lt_lem_14 hζ.2.2.1 (by rw [mem_ball_zero_iff]; linarith)

end PolynomialRingsNs360.A.CombinatoricsGraphNs744
