import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.ComplexAnalytic.ComplexAnalyticNs102MvpolyPolyCont

noncomputable section

open Metric Set Filter Topology MvPolynomial

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs2882

def mvpolyPolyMvpolyDef_382 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space2 R) :
    Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) • pderiv l

theorem mvpoly_poly_deriv_eq_lem_78 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space2 R)
    (P : MvPolynomial (Fin N) ℂ) :
    mvpolyPolyMvpolyDef_382 σ c P = ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) * pderiv l P := by
  simp [mvpolyPolyMvpolyDef_382]

theorem matrix_linear_eq_of_mvpoly_poly_lem_14 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space2 R)
    (P : MvPolynomial (Fin N) ℂ) (z : Space2 N) :
    eval z (mvpolyPolyMvpolyDef_382 σ c P) = deriv_sum_eq_lem_42 P z ⬝ᵥ schemes_curves_prop_lem_8 σ z c := by
  simp only [mvpoly_poly_deriv_eq_lem_78, map_sum, map_mul, eval_C, deriv_sum_eq_lem_42, schemes_curves_prop_lem_8, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem deriv_sum_eq_of_mvpoly_poly_lem_64 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Space2 R) (P : MvPolynomial (Fin N) ℂ) (z : Space2 N) :
    eval z (mvpolyPolyMvpolyDef_382 σ c P) = ∑ i, c i * eval z (∑ j, σ i j * pderiv j P) := by
  simp only [mvpoly_poly_deriv_eq_lem_78, map_sum, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem has_deriv_eq_of_mvpoly_poly_lem_4 {N : ℕ} {g : ℂ → Space2 N} {V : Space2 N} {t : ℂ} (hg : HasDerivAt g V t)
    (P : MvPolynomial (Fin N) ℂ) : HasDerivAt (fun s => eval (g s) P) (deriv_sum_eq_lem_42 P (g t) ⬝ᵥ V) t := by
  obtain ⟨L, hL, h_step_hyp_62280⟩ := ComplexAnalyticNs102.mvpoly_poly_eq_lem_106 P (g t)
  have h := hL.hasFDerivAt.comp_hasDerivAt t hg
  rw [h_step_hyp_62280] at h
  exact h

private theorem mvpoly_poly_mem_lem_98 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space2 R)
    {g : ℂ → Space2 N} {U : Set ℂ} (hU : IsOpen U) (hg : ∀ t ∈ U, HasDerivAt g (schemes_curves_prop_lem_8 σ (g t) c) t)
    (k : ℕ) : ∀ (P : MvPolynomial (Fin N) ℂ), ∀ t ∈ U,
      iteratedDeriv k (fun s => eval (g s) P) t = eval (g t) ((mvpolyPolyMvpolyDef_382 σ c)^[k] P) := by
  induction k with
  | zero => intro P t _; simp
  | succ k ih =>
    intro P t ht
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (mvpolyPolyMvpolyDef_382 σ c P) t ht]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [hU.mem_nhds ht] with s hs
    rw [(has_deriv_eq_of_mvpoly_poly_lem_4 (hg s hs) P).deriv, matrix_linear_eq_of_mvpoly_poly_lem_14]

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_138 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space2 R)
    {g : ℂ → Space2 N} (hg : ∀ t ∈ ball (0 : ℂ) 3, HasDerivAt g (schemes_curves_prop_lem_8 σ (g t) c) t)
    (P : MvPolynomial (Fin N) ℂ) {a b : ℂ} {r : ℝ} (hsub : ball a r ⊆ ball 0 3) (hb : b ∈ ball a r)
    (h : ∀ k, eval (g a) ((mvpolyPolyMvpolyDef_382 σ c)^[k] P) = 0) : eval (g b) P = 0 := by
  have ha : a ∈ ball (0 : ℂ) 3 := hsub (mem_ball_self (pos_of_mem_ball hb))
  have hd : DifferentiableOn ℂ (fun s => eval (g s) P) (ball a r) := fun s hs =>
    (has_deriv_eq_of_mvpoly_poly_lem_4 (hg s (hsub hs)) P).differentiableAt.differentiableWithinAt
  rw [← Complex.taylorSeries_eq_on_ball' hb hd]
  simp [mvpoly_poly_mem_lem_98 σ c isOpen_ball hg _ P a ha, h]

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_52 (hC : IsMvpolyPolyCompactIffPred) {N n : ℕ} (C : Cone N n) {P : MvPolynomial (Fin N) ℂ}
    (hP : ∀ z ∈ C.matrix_linear_nonempty_lem_12, eval z P = 0) {z : Space2 N} (hz : z ∈ C.matrix_linear_nonempty_lem_12) {V : Space2 N} (hV : C.ConvexMeasureConeNs6 z V) :
    deriv_sum_eq_lem_42 P z ⬝ᵥ V = 0 := by
  obtain ⟨nat_deg_eq_of_mvpoly_poly_lem_12, ⟨V₀, hframe⟩, h_mem_hyp_2074, coreArithmeticDef_1500, -⟩ := (hC N n C).2.2 z hz
  obtain ⟨L, hL, h_step_hyp_62280⟩ := ComplexAnalyticNs102.mvpoly_poly_eq_lem_106 P z
  obtain ⟨χ, hχ, h_eq_hyp_5496, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := coreArithmeticDef_1500 V₀ hframe
  have h_le_hyp_8654 : χ 0 = z := by simpa [derivDef_128] using congrFun h_eq_hyp_5496 0
  have det_exists_lem_30 : ∀ a, L ((Fin.cons z V₀ : Fin (n + 1) → Space2 N) a) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · have h1 : HasDerivAt (fun s : ℂ => s • z) z 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
      have hd : HasDerivAt (fun s : ℂ => eval (s • z) P) (L z) 1 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℂ) h1 (by simp)
      have witt_subspace_eq_zero_lem_174 : (fun s : ℂ => eval (s • z) P) =ᶠ[𝓝 1] fun _ => 0 := by
        filter_upwards [eventually_ne_nhds one_ne_zero] with s hs
        exact hP _ (nat_deg_eq_of_mvpoly_poly_lem_12 s hs).1
      simpa using hd.unique ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq witt_subspace_eq_zero_lem_174)
    · have hj : fderiv ℂ χ 0 (convexMeasureDef_898 j) = V₀ j := by simpa [derivDef_128] using congrFun h_eq_hyp_5496 j.succ
      have h1 : HasDerivAt (fun s : ℂ => s • (convexMeasureDef_898 j : Space2 n)) (convexMeasureDef_898 j) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (convexMeasureDef_898 j : Space2 n)
      have h2 : HasDerivAt (fun s : ℂ => χ (s • convexMeasureDef_898 j)) (fderiv ℂ χ 0 (convexMeasureDef_898 j)) 0 :=
        hχ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 (by simp)
      have hd : HasDerivAt (fun s : ℂ => eval (χ (s    • convexMeasureDef_898 j)) P) (L (fderiv ℂ χ 0 (convexMeasureDef_898 j))) 0 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)   h2 (by simp [h_le_hyp_8654])
      have ht : Tendsto (fun s : ℂ => s • (convexMeasureDef_898 j : Space2 n)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun s : ℂ => s • (convexMeasureDef_898 j : Space2 n) := continuous_id.smul continuous_const
        simpa using hc.tendsto 0
      have witt_subspace_eq_zero_lem_174 : (fun s : ℂ => eval (χ (s • convexMeasureDef_898 j)) P) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ht.eventually matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs
        exact hP _ hs.1
      have := hd.unique ((hasDerivAt_const (0 : ℂ) (0  : ℂ)).congr_of_eventuallyEq witt_subspace_eq_zero_lem_174)
      simpa [hj] using this
  have hle : Submodule.span ℂ (Set.range (Fin.cons z V₀ : Fin (n + 1) → Space2 N)) ≤
      LinearMap.ker (L : Space2 N →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact det_exists_lem_30 a
  rw [← h_step_hyp_62280]
  exact hle (h_mem_hyp_2074 _ hframe V hV)

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_134 (hC : IsMvpolyPolyCompactIffPred) {N n : ℕ} (C : Pair N n) (c : Space2 C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : ∀ z ∈ C.matrix_linear_nonempty_lem_12, eval z P = 0) :
    ∀ z ∈ C.matrix_linear_nonempty_lem_12, eval z (mvpolyPolyMvpolyDef_382 C.field c P) = 0 := fun z hz => by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_14]
  exact matrix_linear_eq_zero_of_mvpoly_poly_lem_52 hC C.toCone hP hz ((C.fibre z hz).1 c)

private theorem mvpoly_poly_eq_zero_lem_234 (hC : IsMvpolyPolyCompactIffPred) {N n : ℕ} (C : Pair N n) (c : Space2 C.R) (k : ℕ) :
    ∀ {P : MvPolynomial (Fin N) ℂ}, (∀ z ∈ C.matrix_linear_nonempty_lem_12, eval z P = 0) →
      ∀ z ∈ C.matrix_linear_nonempty_lem_12, eval z ((mvpolyPolyMvpolyDef_382 C.field c)^[k] P) = 0 := by
  induction k with
  | zero => intro P hP; simpa using hP
  | succ k ih =>
    intro P hP
    rw [Function.iterate_succ_apply]
    exact ih (matrix_linear_eq_zero_of_mvpoly_poly_lem_134 hC C c hP)

theorem matrix_linear_mem_of_has_deriv_lem_2 (hC : IsMvpolyPolyCompactIffPred) {N n : ℕ} (C : Pair N n) (c : Space2 C.R) (g : ℂ → Space2 N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (schemes_curves_prop_lem_8 C.field (g t) c) t) (h0 : g 0 ∈ C.matrix_linear_nonempty_lem_12) :
    g 1 ∈ insert 0 C.matrix_linear_nonempty_lem_12 := by
  by_cases h1 : g 1 = 0
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, fun j => ?_⟩)
  have hmem : (1 : ℂ) ∈ ball (0 : ℂ) 3 := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
  exact matrix_linear_eq_zero_of_mvpoly_poly_lem_138 C.field c hg _ subset_rfl hmem fun k =>
    mvpoly_poly_eq_zero_lem_234 hC C c k (fun z hz => hz.2 j) _ h0

private def IsMvpolyPolyIdealExistsPred62 {N n : ℕ} (C : Pair N n) : Set (MvPolynomial (Fin N) ℂ) :=
  {P | ∃ Q ∈ Ideal.span (Set.range C.idealAbsDef_24), ∀ z ∈ C.matrix_linear_nonempty_lem_12, eval z P = eval z Q}

private theorem matrix_linear_mem_of_mvpoly_poly_lem_222 {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.idealAbsDef_24)) : Q ∈ IsMvpolyPolyIdealExistsPred62 C :=
  ⟨Q, hQ, fun _ _ => rfl⟩

private theorem matrix_linear_mem_of_mvpoly_poly_lem_162 {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ IsMvpolyPolyIdealExistsPred62 C) (h : ∀ z ∈ C.matrix_linear_nonempty_lem_12, eval z P' = eval z P) : P' ∈ IsMvpolyPolyIdealExistsPred62 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨Q, hQ, fun z hz => (h z hz).trans (hPQ z hz)⟩

private theorem matrix_linear_mem_of_mvpoly_poly_lem_110 {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ IsMvpolyPolyIdealExistsPred62 C) (hP' : P' ∈ IsMvpolyPolyIdealExistsPred62 C) : P + P' ∈ IsMvpolyPolyIdealExistsPred62 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  obtain ⟨Q', hQ', hPQ'⟩ := hP'
  exact ⟨Q + Q', add_mem hQ hQ', fun z hz => by simp [hPQ z hz, hPQ' z hz]⟩

private theorem matrix_linear_mem_of_mvpoly_poly_lem_112 {N n : ℕ} {C : Pair N n} (A : MvPolynomial (Fin N) ℂ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ IsMvpolyPolyIdealExistsPred62 C) : A * P ∈ IsMvpolyPolyIdealExistsPred62 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨A * Q, Ideal.mul_mem_left _ A hQ, fun z hz => by simp [hPQ z hz]⟩

private theorem matrix_linear_mem_lem_350 {N n : ℕ} (C : Pair N n) (c : Space2 C.R) (l : Fin C.s) :
    mvpolyPolyMvpolyDef_382 C.field c (C.idealAbsDef_24 l) ∈ IsMvpolyPolyIdealExistsPred62 C := by
  choose A hA using fun i => C.polynomial_rings_prop_lem_2038 i l
  refine matrix_linear_mem_of_mvpoly_poly_lem_162 (P := ∑ i, MvPolynomial.C (c i) * ∑ l', A i l' * C.idealAbsDef_24 l')
    (matrix_linear_mem_of_mvpoly_poly_lem_222 (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.sum_mem _ fun l' _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l', rfl⟩)))) fun z hz => ?_
  rw [deriv_sum_eq_of_mvpoly_poly_lem_64, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA i z hz, map_mul, eval_C]

private theorem matrix_linear_mem_of_mvpoly_poly_lem_68 {N n : ℕ} (C : Pair N n) (c : Space2 C.R)
    {Q : MvPolynomial (Fin N) ℂ} (hQ : Q ∈ Ideal.span (Set.range C.idealAbsDef_24)) :
    mvpolyPolyMvpolyDef_382 C.field c Q ∈ IsMvpolyPolyIdealExistsPred62 C := by
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact matrix_linear_mem_lem_350 C c l
  | zero => simpa using matrix_linear_mem_of_mvpoly_poly_lem_222 (Ideal.zero_mem _)
  | add x y _ _ hx hy => simpa using matrix_linear_mem_of_mvpoly_poly_lem_110 hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact matrix_linear_mem_of_mvpoly_poly_lem_110 (matrix_linear_mem_of_mvpoly_poly_lem_112 a ih)
      (matrix_linear_mem_of_mvpoly_poly_lem_222 (Ideal.mul_mem_right _ _ hx))

private theorem matrix_linear_mem_of_mvpoly_poly_lem_42 {N n : ℕ} (hC : IsMvpolyPolyCompactIffPred) (C : Pair N n) (c : Space2 C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ IsMvpolyPolyIdealExistsPred62 C) : mvpolyPolyMvpolyDef_382 C.field c P ∈ IsMvpolyPolyIdealExistsPred62 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  have hsplit : mvpolyPolyMvpolyDef_382 C.field c P = mvpolyPolyMvpolyDef_382 C.field c (P - Q) + mvpolyPolyMvpolyDef_382 C.field c Q := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  refine matrix_linear_mem_of_mvpoly_poly_lem_110 (matrix_linear_mem_of_mvpoly_poly_lem_162 (matrix_linear_mem_of_mvpoly_poly_lem_222 (Ideal.zero_mem _))
    fun z hz => ?_) (matrix_linear_mem_of_mvpoly_poly_lem_68 C c hQ)
  rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_134 hC C c (fun w hw => by simp [hPQ w hw]) z hz, map_zero]

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_2 {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.idealAbsDef_24)) {z : Space2 N} (hz : ∀ l, eval z (C.idealAbsDef_24 l) = 0) : eval z Q = 0 := by
  have hle : Ideal.span (Set.range C.idealAbsDef_24) ≤ RingHom.ker (eval z) := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hz l
  exact hle hQ

theorem matrix_linear_mem_of_has_deriv_lem_4 (hC : IsMvpolyPolyCompactIffPred) {N n : ℕ} (C : Pair N n) (c : Space2 C.R) (g : ℂ → Space2 N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (schemes_curves_prop_lem_8 C.field (g t) c) t) (h0 : g 0 ∈ C.tot_deg_ne_zero_lem_2) :
    g 1 ∈ insert 0 C.tot_deg_ne_zero_lem_2 := by
  rcases Set.mem_insert_iff.mp (matrix_linear_mem_of_has_deriv_lem_2 hC C c g hg h0.1) with h1 | h1
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, ?_⟩)
  by_contra hb
  simp only [not_exists, ne_eq, not_not] at hb
  obtain ⟨l, hl⟩ := h0.2
  apply hl
  have hsub : ball (1 : ℂ) 2 ⊆ ball 0 3 := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht
    rw [mem_ball, dist_zero_right]
    have := norm_sub_norm_le t 1
    rw [norm_one] at this
    linarith
  have hmem : (0 : ℂ) ∈ ball (1 : ℂ) 2 := by rw [mem_ball, dist_comm, dist_zero_right, norm_one]; norm_num
  have h_step_hyp_28920 : ∀ k, (mvpolyPolyMvpolyDef_382 C.field c)^[k] (C.idealAbsDef_24 l) ∈ IsMvpolyPolyIdealExistsPred62 C := by
    intro k
    induction k with
    | zero => exact matrix_linear_mem_of_mvpoly_poly_lem_222 (Ideal.subset_span ⟨l, rfl⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact matrix_linear_mem_of_mvpoly_poly_lem_42 hC C c ih
  refine matrix_linear_eq_zero_of_mvpoly_poly_lem_138 C.field c hg (C.idealAbsDef_24 l) hsub hmem fun k => ?_
  obtain ⟨Q, hQ, hPQ⟩ := h_step_hyp_28920 k
  rw [hPQ _ h1, matrix_linear_eq_zero_of_mvpoly_poly_lem_2 hQ hb]

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs2882
