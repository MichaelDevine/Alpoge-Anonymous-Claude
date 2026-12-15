import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1906WittSubspaceExists
import Proofs.MatrixLinear.MatrixLinearNs1116MatrixLinearEq

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace Arithmetic2.Hyperbolic

open ConvexMeasureNs1906 MatrixLinearNs1116

variable {N n : ℕ}

private lemma matrix_linear_prop_lem_1978 (C : Cone N n) {y V W : Space2 N} (hV : C.ConvexMeasureConeNs6 y V) (hW : C.ConvexMeasureConeNs6 y W) :
    C.ConvexMeasureConeNs6 y (V + W) := fun j => by rw [dotProduct_add, hV j, hW j, add_zero]

private lemma matrix_linear_prop_lem_478 (C : Cone N n) {y V : Space2 N} (c : ℂ) (hV : C.ConvexMeasureConeNs6 y V) :
    C.ConvexMeasureConeNs6 y (c • V) := fun j => by rw [dotProduct_smul, hV j, smul_zero]

private lemma matrix_linear_prop_lem_1998 (C : Cone N n) {y V W : Space2 N} (hV : C.ConvexMeasureConeNs6 y V) (hW : C.ConvexMeasureConeNs6 y W) :
    C.ConvexMeasureConeNs6 y (V - W) := fun j => by rw [dotProduct_sub, hV j, hW j, sub_zero]

private lemma sum_prop_lem_80 (C : Cone N n) {y : Space2 N} {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (V : ι → Space2 N) (hV : ∀ i, C.ConvexMeasureConeNs6 y (V i)) : C.ConvexMeasureConeNs6 y (∑ i ∈ s, c i • V i) :=
  Finset.sum_induction _ (C.ConvexMeasureConeNs6 y) (fun _ _ => matrix_linear_prop_lem_1978 C) (fun j => by simp)
    fun i _ => matrix_linear_prop_lem_478 C (c i) (hV i)

private lemma matrix_eq_lem_206 {A B : Matrix (Fin N) (Fin N) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma lin_indep_prop_lem_96 {m : ℕ} {F L : Fin m → Space2 N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma matrix_eq_lem_2400 {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → Space2 N} (hM : ConvexMeasureAlgebraNs M) (core_arithmetic_eq_lem_15176 : ConvexMeasureAlgebraNs v) :
    ConvexMeasureAlgebraNs (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine has_deriv_deriv_card_eq_lem fun k => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact sum_mem_lem_222 _ fun l _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hM k) l) (convex_measure_eq_lem_3754 core_arithmetic_eq_lem_15176 l)

private lemma matrix_eq_lem_1408 {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → Space2 N} (hM : ConvexMeasureAlgebraNs M) (core_arithmetic_eq_lem_15176 : ConvexMeasureAlgebraNs v) :
    ConvexMeasureAlgebraNs (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine has_deriv_deriv_card_eq_lem fun k => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact sum_mem_lem_222 _ fun l _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 core_arithmetic_eq_lem_15176 l) (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hM l) k)

private lemma matrix_eq_lem_1684 {M M' : ℂ → Fin N → Fin N → ℂ} (hM : ConvexMeasureAlgebraNs M) (hM' : ConvexMeasureAlgebraNs M') :
    ConvexMeasureAlgebraNs (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine has_deriv_deriv_card_eq_lem fun k => has_deriv_deriv_card_eq_lem fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact sum_mem_lem_222 _ fun j _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hM k) j) (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hM' j) l)

private lemma matrix_mem_lem_212 (h_step_hyp_29298 : MatrixLinearStruct330) (C : Cone N n) {X : ℂ → Space2 N}
    (hX : ConvexMeasureAlgebraNs X) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ R : ℂ → Fin N → Fin N → ℂ, ConvexMeasureAlgebraNs R ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      (∀ V, C.ConvexMeasureConeNs6 (X z) (Matrix.of (R z) *ᵥ V)) ∧
      ∀ V, C.ConvexMeasureConeNs6 (X z) V → Matrix.of (R z) *ᵥ V = V := by
  obtain ⟨ι, _, m, Q, hQ⟩ := MvpolyPolyMatrixStruct40 C
  obtain ⟨g, hg, hg1⟩ := h_step_hyp_29298 ι (fun z i => MvPolynomial.eval (X z) (m i))
    (has_deriv_deriv_card_eq_lem fun i => mvpoly_poly_eq_lem_1038 hX (m i)) (by
      intro z hz h
      obtain ⟨i, hi⟩ := (hQ _ (hXC z hz)).1
      exact hi (congrFun h i))
  refine ⟨fun z k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l), ?_, ?_⟩
  · exact has_deriv_deriv_card_eq_lem fun k => has_deriv_deriv_card_eq_lem fun l =>
      sum_mem_lem_222 _ fun i _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 hg i) (mvpoly_poly_eq_lem_1038 hX _)
  intro z hz
  have key : ∀ V, Matrix.of (fun k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l)) *ᵥ V =
      ∑ i, g z i • (Matrix.of (fun k l => MvPolynomial.eval (X z) (Q i k l)) *ᵥ V) := by
    intro V
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨-, hT, hF⟩ := hQ _ (hXC z hz)
  refine ⟨fun V => ?_, fun V hV => ?_⟩
  · rw [key]
    exact sum_prop_lem_80 C _ _ _ fun i => hT i V
  · rw [key]
    simp_rw [hF _ V hV, smul_smul, ← Finset.sum_smul]
    have h1 := hg1 z hz
    simp only [dotProduct] at h1
    rw [h1, one_smul]

theorem matrix_linear_eq_lem_532 : IsCoreArithmeticEqPred194 := by
  intro h_step_hyp_47220 h_step_hyp_29298 h_step_hyp_51614 N n C X hX hXC
  obtain ⟨R, hR, hRT⟩ := matrix_mem_lem_212 h_step_hyp_29298 C hX hXC
  obtain ⟨a, ha, polynomial_rings_lt_lem_106⟩ := h_step_hyp_29298 (Fin N) X hX fun z hz => (hXC z hz).1
  have h_le_hyp_470 : ∀ z ∈ closedBall (0 : ℂ) 1, C.ConvexMeasureConeNs6 (X z) (X z) := by
    intro z hz
    obtain ⟨V, hV⟩ := ((h_step_hyp_47220 N n C).2.2 (X z) (hXC z hz)).2.1
    simpa using hV.2.1 0
  set P : ℂ → Fin N → Fin N → ℂ := fun z k l => R z k l - X z k * ∑ j, a z j * R z j l with h_step_hyp_50862
  have h_step_hyp_25710 : ∀ z V, Matrix.of (P z) *ᵥ V = Matrix.of (R z) *ᵥ V - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ V)) • X z := by
    intro z V
    ext k
    simp only [h_step_hyp_50862, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_step_hyp_50318 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, C.ConvexMeasureConeNs6 (X z) (Matrix.of (P z) *ᵥ V) := fun z hz V => by
    rw [h_step_hyp_25710]; exact matrix_linear_prop_lem_1998 C ((hRT z hz).1 V) (matrix_linear_prop_lem_478 C _ (h_le_hyp_470 z hz))
  have h_supp_mem_hyp_66 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, a z ⬝ᵥ (Matrix.of (P z) *ᵥ V) = 0 := fun z hz V => by
    rw [h_step_hyp_25710, dotProduct_sub, dotProduct_smul, polynomial_rings_lt_lem_106 z hz, smul_eq_mul, mul_one, sub_self]
  have h_eq_hyp_7576 : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ X z = 0 := fun z hz => by
    rw [h_step_hyp_25710, (hRT z hz).2 _ (h_le_hyp_470 z hz), polynomial_rings_lt_lem_106 z hz, one_smul, sub_self]
  have h_eq_hyp_7050 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ V) = Matrix.of (P z) *ᵥ V := fun z hz V => by
    rw [h_step_hyp_25710 (z := z) (V := Matrix.of (P z) *ᵥ V), (hRT z hz).2 _ (h_step_hyp_50318 z hz V), h_supp_mem_hyp_66 z hz V, zero_smul, sub_zero]
  have h_step_hyp_6752 : ConvexMeasureAlgebraNs P := has_deriv_deriv_card_eq_lem fun k => has_deriv_deriv_card_eq_lem fun l => deriv_eq_lem_244 (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hR k) l)
    (convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 hX k) (sum_mem_lem_222 _ fun j _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 ha j)
      (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hR j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := h_step_hyp_51614 N P h_step_hyp_6752 fun z hz =>
    matrix_eq_lem_206 fun V => by rw [← Matrix.mulVec_mulVec, h_eq_hyp_7050 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, hV⟩ := ((h_step_hyp_47220 N n C).2.2 (X 0) (hXC 0 h0)).2.1
  obtain ⟨ℓ, hℓ⟩ := matrix_linear_eq_of_lin_indep_lem_14 _ hV.2.2
  set f : Fin n → Space2 N := fun j => Matrix.of (P 0) *ᵥ V j with h_step_hyp_24744
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => h_eq_hyp_7050 0 h0 (V j)
  have h_step_hyp_6766 : ∀ j k, ℓ j.succ ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have h_le_hyp_12146 : C.ConvexMeasureConeNs6 (X 0) (V k) := by simpa using hV.2.1 k.succ
    have e1 := hℓ j.succ k.succ
    have e0 := hℓ j.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_inj, Fin.succ_ne_zero, ite_false] at e1 e0
    rw [h_step_hyp_24744]
    simp only
    rw [h_step_hyp_25710, (hRT 0 h0).2 _ h_le_hyp_12146, dotProduct_sub, dotProduct_smul, e0, e1, smul_zero, sub_zero]
  set B : ℂ → Fin n → Space2 N := fun z j => Matrix.of (U z) *ᵥ f j with h_step_hyp_21066
  set L : ℂ → Fin (n + 1) → Space2 N := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j.succ ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with h_log_abs_hyp_20
  have h_step_hyp_40716 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [h_step_hyp_21066]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have h_step_hyp_48474 : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (X z) (Fin.cons (X z) (B z)) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space2 N) b = if a = b then 1 else 0 := by
    intro z hz
    have h_le_hyp_9770 : ∀ j, C.ConvexMeasureConeNs6 (X z) (B z j) := fun j => by rw [h_step_hyp_40716 z hz j]; exact h_step_hyp_50318 z hz _
    have h_sum_hyp_218 : ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space2 N) b = if a = b then 1 else 0 := by
      intro b c
      refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) c
      · simp only [h_log_abs_hyp_20, Fin.cons_zero, ite_true]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_le_hyp_470 z hz), polynomial_rings_lt_lem_106 z hz]
      · simp only [h_log_abs_hyp_20, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_le_hyp_9770 k), h_step_hyp_40716 z hz k, h_supp_mem_hyp_66 z hz]
      · simp only [h_log_abs_hyp_20, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, h_eq_hyp_7576 z hz, Matrix.mulVec_zero, dotProduct_zero]
      · simp only [h_log_abs_hyp_20, Fin.cons_succ, Fin.succ_inj]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← h_step_hyp_40716 z hz k, h_step_hyp_21066]
        simp only
        rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, h_step_hyp_6766]
    refine ⟨⟨hXC z hz, fun b => ?_, lin_indep_prop_lem_96 h_sum_hyp_218⟩, h_sum_hyp_218⟩
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa using h_le_hyp_470 z hz
    · simpa using h_le_hyp_9770 j
  have h_step_hyp_32860 : ConvexMeasureAlgebraNs B := has_deriv_deriv_card_eq_lem fun j => matrix_eq_lem_2400 hU (convex_measure_eq_lem_2134 (f j))
  have h_step_hyp_36102 : ConvexMeasureAlgebraNs L := by
    refine has_deriv_deriv_card_eq_lem fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [h_log_abs_hyp_20] using matrix_eq_lem_1408 hR ha
    · have h := matrix_eq_lem_1408 (matrix_eq_lem_1684 hW h_step_hyp_6752) (convex_measure_eq_lem_2134 (E := Space2 N) (ℓ j.succ))
      simp only [h_log_abs_hyp_20, Fin.cons_succ]
      exact h
  obtain ⟨T1, val_fld_5822⟩ := convex_measure_exists_lem_118 hX
  obtain ⟨MatrixLinearNs352, val_fld_6406⟩ := convex_measure_exists_lem_118 h_step_hyp_32860
  obtain ⟨PolynomialRingsNs1402, val_fld_5644⟩ := convex_measure_exists_lem_118 h_step_hyp_36102
  refine ⟨max (max T1 MatrixLinearNs352) PolynomialRingsNs1402, fun r hr => ⟨fun z => B (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have h_ne_zero_hyp_1034 : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact h_step_hyp_48474 _ h_ne_zero_hyp_1034
  · exact convex_measure_exists_lem_132 (val_fld_5822 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact convex_measure_exists_lem_132 (val_fld_6406 r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact convex_measure_exists_lem_132 (val_fld_5644 r hr) (le_max_right _ _)

end Arithmetic2.Hyperbolic
