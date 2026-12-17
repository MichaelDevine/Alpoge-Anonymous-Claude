import Mathlib
import Proofs.Calculus.ComplexDerivDist4
import Proofs.Convex.ConvexComplexDerivLe
import Proofs.Submodule.SubmoduleLinearMapRingHom
import Proofs.Polynomial.PolyComplexDerivEq
import Proofs.Calculus.ComplexDerivDistEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs4696

open Complex Metric Polynomial

theorem complex_deriv_of_dist_lem_7 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (w : Fin (δ + 1) → Fin N → ℂ) : DifferentiableOn ℂ (complexSumDef_57 g w) AuxNs14 := by
  intro u hu
  have h_step_9107 : ∀ j, DifferentiableAt ℂ (fun v => g j (aux_sym_2758 v)) u := fun j =>
    ((hg j).differentiableAt (isOpen_ball.mem_nhds (complex_dist_mem_lem_9 hu))).comp u (complex_deriv_lem_104 u)
  apply DifferentiableAt.differentiableWithinAt
  unfold complexSumDef_57
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact DifferentiableAt.fun_sum (fun j _ => (h_step_9107 j).const_mul _)

theorem of_complex_lem_235 {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ}
    (h : aux_sym_2685 μ κ ρ (fun v => f (ζ + v)) 0) : aux_sym_2685 μ κ ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  have aux_sym_10452 : ∀ m, aux_sym_905 m (fun v => f (ζ + v)) 0 = aux_sym_905 m f ζ := by
    intro m
    unfold aux_sym_905
    rw [iteratedDeriv_comp_const_add]
    simp
  refine ⟨h1, ?_, l, hl, by rwa [← aux_sym_10452], fun t ht => ?_⟩
  · have hc := hd.comp (s := ball ζ (2 * ρ)) (f := fun t => t - ζ) (by fun_prop)
      (fun t ht => by simpa [mem_ball, dist_eq_norm] using ht)
    exact hc.congr (fun t _ => by simp)
  · have := hb (t - ζ) (by simpa [mem_closedBall, dist_eq_norm] using ht)
    rw [← aux_sym_10452]
    simpa using this

theorem eq_of_complex_deriv_lem_10 {f g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) {ζ : ℂ} (hζ : ζ ∈ s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) (l : ℕ) :
    aux_sym_905 l (fun v => f v + g v) ζ = aux_sym_905 l f ζ + aux_sym_905 l g ζ := by
  unfold aux_sym_905
  rw [iteratedDeriv_fun_add ((hf.contDiffOn hs).contDiffAt (hs.mem_nhds hζ))
    ((hg.contDiffOn hs).contDiffAt (hs.mem_nhds hζ)), smul_add]

theorem complex_sum_eq_lem_73 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (ζ : ℂ) :
    ∃ w' : Fin (δ + 1) → Fin N → ℂ, ∀ v : ℂ,
      complexSumDef_57 g w (ζ + v) = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * complexSumDef_53 g w' j (aux_sym_2758 ζ * aux_sym_2758 v) := by
  set P : Fin (δ + 1) → Fin (δ + 1) → ℂ := fun i j => ((X + C ζ) ^ (i : ℕ)).coeff j with hP
  have aux_sym_5406 : ∀ (i : Fin (δ + 1)) (v : ℂ),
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
  calc complexSumDef_57 g w (ζ + v)
      = ∑ i : Fin (δ + 1), ∑ k : Fin N, ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (aux_sym_2758 ζ * aux_sym_2758 v)) := by
        simp only [complexSumDef_57, aux_eq_lem_4171, aux_sym_5406, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun j _ => by ring)))
    _ = ∑ k : Fin N, ∑ i : Fin (δ + 1), ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (aux_sym_2758 ζ * aux_sym_2758 v)) := Finset.sum_comm
    _ = ∑ k : Fin N, ∑ j : Fin (δ + 1), ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (aux_sym_2758 ζ * aux_sym_2758 v)) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ j : Fin (δ + 1), ∑ k : Fin N, ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (aux_sym_2758 ζ * aux_sym_2758 v)) := Finset.sum_comm
    _ = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * complexSumDef_53 g (fun j k => ∑ i, P i j * w i k) j (aux_sym_2758 ζ * aux_sym_2758 v) := by
        simp only [complexSumDef_53, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun i _ => by ring)))

noncomputable def aux_sym_3597 (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) (v : ℂ) : ℂ :=
  v ^ ((finProdFinEquiv.symm i).1 : ℕ) * aux_sym_2758 ((((finProdFinEquiv.symm i).2 : ℕ) : ℂ) * v)

theorem complex_deriv_lem_93 (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) : Differentiable ℂ (aux_sym_3597 δ K i) := by
  unfold aux_sym_3597 aux_sym_2758
  fun_prop

theorem sum_lem_159 (δ K : ℕ) (c : Fin ((δ + 1) * (K + 1)) → ℂ) (v : ℂ) :
    ∑ i, c i * aux_sym_3597 δ K i v = ∑ j : Fin (δ + 1),
      v ^ (j : ℕ) * ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * aux_sym_2758 v ^ (k : ℕ) := by
  rw [← finProdFinEquiv.sum_comp (fun i => c i * aux_sym_3597 δ K i v), Fintype.sum_prod_type]
  simp only [aux_sym_3597, Equiv.symm_apply_apply, complex_eq_lem_30, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

theorem complex_lt_lem_18 : IsOpen {v : ℂ | -1 < v.im} := isOpen_lt continuous_const Complex.continuous_im

theorem complex_lt_lem : IsConnected {v : ℂ | -1 < v.im} :=
  ⟨⟨0, by simp⟩, (convex_halfSpace_im_gt (r := -1)).isPreconnected⟩

theorem complex_dist_lt_lem : ball (0 : ℂ) (2 * (1 / 4)) ⊆ {v : ℂ | -1 < v.im} := by
  intro v aux_sym_6589
  have h1 : ‖v‖ < 2 * (1 / 4) := by simpa using aux_sym_6589
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show -1 < v.im
  linarith

theorem lin_indep_complex_lt_lem (δ K : ℕ) :
    LinearIndependent ℂ (fun i => fun u : ({v : ℂ | -1 < v.im} : Set ℂ) => aux_sym_3597 δ K i u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : ∀ u ∈ AuxNs14, ∑ j : Fin (δ + 1), u ^ (j : ℕ) *
      (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) j (aux_sym_2758 u) = 0 := by
    intro u hu
    have h0 : 0 < u.im := hu
    have hu' : -1 < u.im := by linarith
    have h := congrFun hc ⟨u, hu'⟩
    have h' : ∑ i, c i * aux_sym_3597 δ K i u = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    rw [sum_lem_159] at h'
    exact h'
  have h7 := aux_sym_1422.A.aux_lem_972 δ
    (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) hz
  intro i
  have hc0 := eq_zero_of_complex_sum_lem_7
    (fun k => c (finProdFinEquiv ((finProdFinEquiv.symm i).1, k))) _ complex_lem_222 (by
      rintro z ⟨m, rfl⟩
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine h7 (finProdFinEquiv.symm i).1 _ ?_
      show 0 < (Complex.I * ((m : ℂ) + 1)).im
      simpa [Complex.mul_im] using hm)
  have hh := hc0 (finProdFinEquiv.symm i).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hh
  exact hh

noncomputable def aux_sym_9871 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (p : Fin ((δ + 1) * N)) (u : ℂ) : ℂ :=
  u ^ ((finProdFinEquiv.symm p).1 : ℕ) * g (finProdFinEquiv.symm p).2 (aux_sym_2758 u)

theorem sum_of_complex_lem_2 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 * aux_sym_9871 (δ := δ) g p u =
      complexSumDef_57 g w u := by
  rw [← finProdFinEquiv.sum_comp (fun p => w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
    aux_sym_9871 (δ := δ) g p u), Fintype.sum_prod_type]
  simp only [aux_sym_9871, Equiv.symm_apply_apply, complexSumDef_57, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem complex_deriv_of_dist_lem {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (p : Fin ((δ + 1) * N)) : DifferentiableOn ℂ (aux_sym_9871 (δ := δ) g p) AuxNs14 := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  unfold aux_sym_9871
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact ((hg _).differentiableAt (isOpen_ball.mem_nhds (complex_dist_mem_lem_9 hu))).comp u
    (complex_deriv_lem_104 u)

theorem aux_lem_15448 : IsConnected AuxNs14 :=
  ⟨⟨Complex.I, by simp [AuxNs14]⟩, aux_sym_1422.A.AuxNs4138.aux_lem_17023⟩

def aux_sym_2312 (S : ℝ) : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im ∧ u.im ≤ S}

theorem compact_lem_7 (S : ℝ) : IsCompact (aux_sym_2312 S) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [aux_sym_2312, Set.ofPred_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  · refine isBounded_iff_forall_norm_le.2 ⟨2 + |S|, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    have aux_sym_8919 : |u.re| ≤ 2 := abs_le.2 ⟨by linarith, h2⟩
    have aux_sym_6739 : |u.im| ≤ |S| := by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans h4 (le_abs_self S)
    linarith [Complex.norm_le_abs_re_add_abs_im u]

theorem mem_of_complex_dist_lem {ζ v : ℂ} (hζ : 3 / 4 ≤ ζ.im) (aux_sym_6589 : v ∈ ball (0 : ℂ) (1 / 2)) : ζ + v ∈ AuxNs14 := by
  have h1 : ‖v‖ < 1 / 2 := by simpa using aux_sym_6589
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show 0 < (ζ + v).im
  rw [Complex.add_im]
  linarith

theorem dist_subset_of_complex_lem_2 (S : ℝ) {ζ : ℂ} (hζ : ζ ∈ aux_sym_2312 S) : ball ζ (2 * (1 / 4)) ⊆ AuxNs14 := by
  intro z hz
  have h : z = ζ + (z - ζ) := by ring
  rw [h]
  have hz' : ‖z - ζ‖ < 2 * (1 / 4) := by simpa [dist_eq_norm] using hz
  exact mem_of_complex_dist_lem hζ.2.2.1 (by rw [mem_ball_zero_iff]; linarith)

end aux_sym_1422.A.AuxNs4696
