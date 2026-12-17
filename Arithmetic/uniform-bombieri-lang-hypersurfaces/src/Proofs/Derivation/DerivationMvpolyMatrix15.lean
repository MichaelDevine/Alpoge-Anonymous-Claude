import Proofs.General.AuxLemmas649
import Proofs.Derivation.DerivationMvpolyMatrix9

noncomputable section

open Metric Set Filter Topology MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs376.DerivationMvpolyNs43

def derivationMvpolyComplexDef_2 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : AuxStruct22 R) :
    Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) • pderiv l

theorem mvpoly_sum_eq_of_complex_lem {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : AuxStruct22 R)
    (P : MvPolynomial (Fin N) ℂ) :
    derivationMvpolyComplexDef_2 σ c P = ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) * pderiv l P := by
  simp [derivationMvpolyComplexDef_2]

theorem eval_eq_of_mvpoly_complex_lem {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : AuxStruct22 R)
    (P : MvPolynomial (Fin N) ℂ) (z : AuxStruct22 N) :
    eval z (derivationMvpolyComplexDef_2 σ c P) = aux_sym_5438 P z ⬝ᵥ aux_decl_119 σ z c := by
  simp only [mvpoly_sum_eq_of_complex_lem, map_sum, map_mul, eval_C, aux_sym_5438, aux_decl_119, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem mvpoly_eval_eq_of_complex_lem_10 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : AuxStruct22 R) (P : MvPolynomial (Fin N) ℂ) (z : AuxStruct22 N) :
    eval z (derivationMvpolyComplexDef_2 σ c P) = ∑ i, c i * eval z (∑ j, σ i j * pderiv j P) := by
  simp only [mvpoly_sum_eq_of_complex_lem, map_sum, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem deriv_eval_of_mvpoly_lem_2 {N : ℕ} {g : ℂ → AuxStruct22 N} {V : AuxStruct22 N} {t : ℂ} (hg : HasDerivAt g V t)
    (P : MvPolynomial (Fin N) ℂ) : HasDerivAt (fun s => eval (g s) P) (aux_sym_5438 P (g t) ⬝ᵥ V) t := by
  obtain ⟨L, hL, h_step_55136⟩ := DerivationMvpolyNs21.mvpoly_complex_lem_5 P (g t)
  have h := hL.hasFDerivAt.comp_hasDerivAt t hg
  rw [h_step_55136] at h
  exact h

private theorem mvpoly_complex_eq_lem_10 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : AuxStruct22 R)
    {g : ℂ → AuxStruct22 N} {U : Set ℂ} (hU : IsOpen U) (hg : ∀ t ∈ U, HasDerivAt g (aux_decl_119 σ (g t) c) t)
    (k : ℕ) : ∀ (P : MvPolynomial (Fin N) ℂ), ∀ t ∈ U,
      iteratedDeriv k (fun s => eval (g s) P) t = eval (g t) ((derivationMvpolyComplexDef_2 σ c)^[k] P) := by
  induction k with
  | zero => intro P t _; simp
  | succ k ih =>
    intro P t ht
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (derivationMvpolyComplexDef_2 σ c P) t ht]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [hU.mem_nhds ht] with s hs
    rw [(deriv_eval_of_mvpoly_lem_2 (hg s hs) P).deriv, eval_eq_of_mvpoly_complex_lem]

private theorem eval_eq_zero_of_mvpoly_complex_lem_33 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : AuxStruct22 R)
    {g : ℂ → AuxStruct22 N} (hg : ∀ t ∈ ball (0 : ℂ) 3, HasDerivAt g (aux_decl_119 σ (g t) c) t)
    (P : MvPolynomial (Fin N) ℂ) {a b : ℂ} {r : ℝ} (hsub : ball a r ⊆ ball 0 3) (hb : b ∈ ball a r)
    (h : ∀ k, eval (g a) ((derivationMvpolyComplexDef_2 σ c)^[k] P) = 0) : eval (g b) P = 0 := by
  have ha : a ∈ ball (0 : ℂ) 3 := hsub (mem_ball_self (pos_of_mem_ball hb))
  have hd : DifferentiableOn ℂ (fun s => eval (g s) P) (ball a r) := fun s hs =>
    (deriv_eval_of_mvpoly_lem_2 (hg s (hsub hs)) P).differentiableAt.differentiableWithinAt
  rw [← Complex.taylorSeries_eq_on_ball' hb hd]
  simp [mvpoly_complex_eq_lem_10 σ c isOpen_ball hg _ P a ha, h]

private theorem eq_zero_of_mvpoly_complex_lem_6 (hC : complexDef_582) {N n : ℕ} (C : Cone N n) {P : MvPolynomial (Fin N) ℂ}
    (hP : ∀ z ∈ C.aux_sym_8060, eval z P = 0) {z : AuxStruct22 N} (hz : z ∈ C.aux_sym_8060) {V : AuxStruct22 N} (hV : C.AuxNs410 z V) :
    aux_sym_5438 P z ⬝ᵥ V = 0 := by
  obtain ⟨aux_sym_3318, ⟨V₀, hframe⟩, h_step_26873, aux_sym_5649, -⟩ := (hC N n C).2.2 z hz
  obtain ⟨L, hL, h_step_55136⟩ := DerivationMvpolyNs21.mvpoly_complex_lem_5 P z
  obtain ⟨χ, hχ, h_step_31635, aux_sym_398⟩ := aux_sym_5649 V₀ hframe
  have h_step_30991 : χ 0 = z := by simpa [complexDerivDef_41] using congrFun h_step_31635 0
  have aux_sym_5181 : ∀ a, L ((Fin.cons z V₀ : Fin (n + 1) → AuxStruct22 N) a) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · have h1 : HasDerivAt (fun s : ℂ => s • z) z 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
      have hd : HasDerivAt (fun s : ℂ => eval (s • z) P) (L z) 1 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℂ) h1 (by simp)
      have aux_sym_6647 : (fun s : ℂ => eval (s • z) P) =ᶠ[𝓝 1] fun _ => 0 := by
        filter_upwards [eventually_ne_nhds one_ne_zero] with s hs
        exact hP _ (aux_sym_3318 s hs).1
      simpa using hd.unique ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq aux_sym_6647)
    · have hj : fderiv ℂ χ 0 (aux_decl_1015 j) = V₀ j := by simpa [complexDerivDef_41] using congrFun h_step_31635 j.succ
      have h1 : HasDerivAt (fun s : ℂ => s • (aux_decl_1015 j : AuxStruct22 n)) (aux_decl_1015 j) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (aux_decl_1015 j : AuxStruct22 n)
      have h2 : HasDerivAt (fun s : ℂ => χ (s • aux_decl_1015 j)) (fderiv ℂ χ 0 (aux_decl_1015 j)) 0 :=
        hχ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 (by simp)
      have hd : HasDerivAt (fun s : ℂ => eval (χ (s    • aux_decl_1015 j)) P) (L (fderiv ℂ χ 0 (aux_decl_1015 j))) 0 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)   h2 (by simp [h_step_30991])
      have ht : Tendsto (fun s : ℂ => s • (aux_decl_1015 j : AuxStruct22 n)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun s : ℂ => s • (aux_decl_1015 j : AuxStruct22 n) := continuous_id.smul continuous_const
        simpa using hc.tendsto 0
      have aux_sym_6647 : (fun s : ℂ => eval (χ (s • aux_decl_1015 j)) P) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ht.eventually aux_sym_398] with s hs
        exact hP _ hs.1
      have := hd.unique ((hasDerivAt_const (0 : ℂ) (0  : ℂ)).congr_of_eventuallyEq aux_sym_6647)
      simpa [hj] using this
  have hle : Submodule.span ℂ (Set.range (Fin.cons z V₀ : Fin (n + 1) → AuxStruct22 N)) ≤
      LinearMap.ker (L : AuxStruct22 N →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact aux_sym_5181 a
  rw [← h_step_55136]
  exact hle (h_step_26873 _ hframe V hV)

private theorem eval_eq_zero_of_mvpoly_complex_lem_32 (hC : complexDef_582) {N n : ℕ} (C : Pair N n) (c : AuxStruct22 C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : ∀ z ∈ C.aux_sym_8060, eval z P = 0) :
    ∀ z ∈ C.aux_sym_8060, eval z (derivationMvpolyComplexDef_2 C.field c P) = 0 := fun z hz => by
  rw [eval_eq_of_mvpoly_complex_lem]
  exact eq_zero_of_mvpoly_complex_lem_6 hC C.toCone hP hz ((C.fibre z hz).1 c)

private theorem mvpoly_complex_eq_zero_lem_16 (hC : complexDef_582) {N n : ℕ} (C : Pair N n) (c : AuxStruct22 C.R) (k : ℕ) :
    ∀ {P : MvPolynomial (Fin N) ℂ}, (∀ z ∈ C.aux_sym_8060, eval z P = 0) →
      ∀ z ∈ C.aux_sym_8060, eval z ((derivationMvpolyComplexDef_2 C.field c)^[k] P) = 0 := by
  induction k with
  | zero => intro P hP; simpa using hP
  | succ k ih =>
    intro P hP
    rw [Function.iterate_succ_apply]
    exact ih (eval_eq_zero_of_mvpoly_complex_lem_32 hC C c hP)

theorem aux_sym_2383 (hC : complexDef_582) {N n : ℕ} (C : Pair N n) (c : AuxStruct22 C.R) (g : ℂ → AuxStruct22 N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (aux_decl_119 C.field (g t) c) t) (h0 : g 0 ∈ C.aux_sym_8060) :
    g 1 ∈ insert 0 C.aux_sym_8060 := by
  by_cases h1 : g 1 = 0
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, fun j => ?_⟩)
  have hmem : (1 : ℂ) ∈ ball (0 : ℂ) 3 := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
  exact eval_eq_zero_of_mvpoly_complex_lem_33 C.field c hg _ subset_rfl hmem fun k =>
    mvpoly_complex_eq_zero_lem_16 hC C c k (fun z hz => hz.2 j) _ h0

private def mvpolyIdealComplexDef_22 {N n : ℕ} (C : Pair N n) : Set (MvPolynomial (Fin N) ℂ) :=
  {P | ∃ Q ∈ Ideal.span (Set.range C.aux_sym_5934), ∀ z ∈ C.aux_sym_8060, eval z P = eval z Q}

private theorem mem_of_mvpoly_ideal_lem_39 {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.aux_sym_5934)) : Q ∈ mvpolyIdealComplexDef_22 C :=
  ⟨Q, hQ, fun _ _ => rfl⟩

private theorem mem_of_mvpoly_complex_lem_20 {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ mvpolyIdealComplexDef_22 C) (h : ∀ z ∈ C.aux_sym_8060, eval z P' = eval z P) : P' ∈ mvpolyIdealComplexDef_22 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨Q, hQ, fun z hz => (h z hz).trans (hPQ z hz)⟩

private theorem mem_of_mvpoly_complex_lem_12 {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ mvpolyIdealComplexDef_22 C) (hP' : P' ∈ mvpolyIdealComplexDef_22 C) : P + P' ∈ mvpolyIdealComplexDef_22 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  obtain ⟨Q', hQ', hPQ'⟩ := hP'
  exact ⟨Q + Q', add_mem hQ hQ', fun z hz => by simp [hPQ z hz, hPQ' z hz]⟩

private theorem mem_of_mvpoly_complex_lem_13 {N n : ℕ} {C : Pair N n} (A : MvPolynomial (Fin N) ℂ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ mvpolyIdealComplexDef_22 C) : A * P ∈ mvpolyIdealComplexDef_22 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨A * Q, Ideal.mul_mem_left _ A hQ, fun z hz => by simp [hPQ z hz]⟩

private theorem aux_mem_lem_362 {N n : ℕ} (C : Pair N n) (c : AuxStruct22 C.R) (l : Fin C.s) :
    derivationMvpolyComplexDef_2 C.field c (C.aux_sym_5934 l) ∈ mvpolyIdealComplexDef_22 C := by
  choose A hA using fun i => C.aux_sym_10934 i l
  refine mem_of_mvpoly_complex_lem_20 (P := ∑ i, MvPolynomial.C (c i) * ∑ l', A i l' * C.aux_sym_5934 l')
    (mem_of_mvpoly_ideal_lem_39 (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.sum_mem _ fun l' _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l', rfl⟩)))) fun z hz => ?_
  rw [mvpoly_eval_eq_of_complex_lem_10, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA i z hz, map_mul, eval_C]

private theorem mem_of_mvpoly_ideal_lem_13 {N n : ℕ} (C : Pair N n) (c : AuxStruct22 C.R)
    {Q : MvPolynomial (Fin N) ℂ} (hQ : Q ∈ Ideal.span (Set.range C.aux_sym_5934)) :
    derivationMvpolyComplexDef_2 C.field c Q ∈ mvpolyIdealComplexDef_22 C := by
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact aux_mem_lem_362 C c l
  | zero => simpa using mem_of_mvpoly_ideal_lem_39 (Ideal.zero_mem _)
  | add x y _ _ hx hy => simpa using mem_of_mvpoly_complex_lem_12 hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact mem_of_mvpoly_complex_lem_12 (mem_of_mvpoly_complex_lem_13 a ih)
      (mem_of_mvpoly_ideal_lem_39 (Ideal.mul_mem_right _ _ hx))

private theorem mem_of_mvpoly_complex_lem_6 {N n : ℕ} (hC : complexDef_582) (C : Pair N n) (c : AuxStruct22 C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ mvpolyIdealComplexDef_22 C) : derivationMvpolyComplexDef_2 C.field c P ∈ mvpolyIdealComplexDef_22 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  have hsplit : derivationMvpolyComplexDef_2 C.field c P = derivationMvpolyComplexDef_2 C.field c (P - Q) + derivationMvpolyComplexDef_2 C.field c Q := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  refine mem_of_mvpoly_complex_lem_12 (mem_of_mvpoly_complex_lem_20 (mem_of_mvpoly_ideal_lem_39 (Ideal.zero_mem _))
    fun z hz => ?_) (mem_of_mvpoly_ideal_lem_13 C c hQ)
  rw [eval_eq_zero_of_mvpoly_complex_lem_32 hC C c (fun w hw => by simp [hPQ w hw]) z hz, map_zero]

private theorem eval_eq_zero_of_mvpoly_ideal_lem {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.aux_sym_5934)) {z : AuxStruct22 N} (hz : ∀ l, eval z (C.aux_sym_5934 l) = 0) : eval z Q = 0 := by
  have hle : Ideal.span (Set.range C.aux_sym_5934) ≤ RingHom.ker (eval z) := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hz l
  exact hle hQ

theorem mem_of_complex_deriv_lem_3 (hC : complexDef_582) {N n : ℕ} (C : Pair N n) (c : AuxStruct22 C.R) (g : ℂ → AuxStruct22 N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (aux_decl_119 C.field (g t) c) t) (h0 : g 0 ∈ C.aux_decl_300) :
    g 1 ∈ insert 0 C.aux_decl_300 := by
  rcases Set.mem_insert_iff.mp (aux_sym_2383 hC C c g hg h0.1) with h1 | h1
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
  have h_step_25556 : ∀ k, (derivationMvpolyComplexDef_2 C.field c)^[k] (C.aux_sym_5934 l) ∈ mvpolyIdealComplexDef_22 C := by
    intro k
    induction k with
    | zero => exact mem_of_mvpoly_ideal_lem_39 (Ideal.subset_span ⟨l, rfl⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_of_mvpoly_complex_lem_6 hC C c ih
  refine eval_eq_zero_of_mvpoly_complex_lem_33 C.field c hg (C.aux_sym_5934 l) hsub hmem fun k => ?_
  obtain ⟨Q, hQ, hPQ⟩ := h_step_25556 k
  rw [hPQ _ h1, eval_eq_zero_of_mvpoly_ideal_lem hQ hb]

end aux_sym_5167.AuxNs5459.AuxNs376.DerivationMvpolyNs43
