import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1906WittSubspaceExists
import Proofs.MatrixLinear.MatrixLinearNs1116MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2228DetEqMatrix
import Proofs.MatrixLinear.MatrixLinearNs2908LinIndepSubmodule

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace Arithmetic2.Hyperbolic.Log2

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.ConvexMeasureNs1906 Arithmetic2.Hyperbolic.MatrixLinearNs1116 MatrixLinearNs2228 MatrixLinearNs2908

variable {N n : ℕ}

private lemma mvpoly_poly_submodule_mem_lem_28 (C : Pair N n) (y : Space2 N) (c : Space2 C.R) :
    schemes_curves_prop_lem_8 C.value y c ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, by ext l; simp [schemes_curves_prop_lem_8]⟩

private lemma mvpoly_poly_submodule_mem_lem_22 (C : Pair N n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    (fun a => MvPolynomial.eval y (C.euler a)) ∈
      Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) := by
  obtain ⟨c, -, hc⟩ := (C.fibre y hy).2.2.2.1
  rw [← hc]
  exact mvpoly_poly_submodule_mem_lem_28 C y c

private lemma mvpoly_poly_ne_zero_lem_288 (C : Pair N n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    (fun a => MvPolynomial.eval y (C.euler a)) ≠ 0 := by
  intro h0
  obtain ⟨c, hf, hc⟩ := (C.fibre y hy).2.2.2.1
  have := (C.fibre y hy).2.2.1 c (hc.trans h0)
  exact hy.1 (hf.symm.trans this)

private lemma prod_mem_lem_88 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, ConvexMeasureAlgebraNs (f i)) :
    ConvexMeasureAlgebraNs (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convex_measure_eq_lem_2134 (1 : ℂ)
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact convex_measure_eq_lem_3026 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma det_eq_of_matrix_lem_86 {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (hM : ∀ i j, ConvexMeasureAlgebraNs fun z => M z i j) :
    ConvexMeasureAlgebraNs fun z => (M z).det := by
  simp only [Matrix.det_apply']
  exact sum_mem_lem_222 _ fun σ _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_2134 _) (prod_mem_lem_88 _ fun i _ => hM _ _)

private lemma mvpoly_poly_finrank_eq_lem (C : Pair N n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l))) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma mvpoly_poly_sum_eq_lem_90 (C : Pair N n) (y : Space2 N) (c : Space2 C.R) :
    schemes_curves_prop_lem_8 C.value y c = ∑ i, c i • fun l => MvPolynomial.eval y (C.value i l) := by
  ext l; simp [schemes_curves_prop_lem_8]

private lemma mvpoly_poly_submodule_mem_lem_2 (h_step_hyp_29298 : MatrixLinearStruct330) (C : Pair N n) {X : ℂ → Space2 N} (hX : ConvexMeasureAlgebraNs X)
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ S : ℂ → Fin C.R → Fin C.P → ℂ, ConvexMeasureAlgebraNs S ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ∀ w ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)),
        schemes_curves_prop_lem_8 C.value (X z) (Matrix.of (S z) *ᵥ w) = w := by
  classical
  set V : ℂ → Fin C.R → Space2 C.P := fun z i l => MvPolynomial.eval (X z) (C.value i l) with h_step_hyp_56340
  have h_ne_hyp_236 : ∀ i l, ConvexMeasureAlgebraNs fun z => V z i l := fun i l => mvpoly_poly_eq_lem_1038 hX _
  set IsMvpolyPolyCardExistsPred10 : (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ → Fin (n + 1) → Space2 C.P → ℂ :=
    fun p z a w => (matrixDef_92 (fun a' => V z (p.1 (a.succAbove a'))) p.2 w).det with supp_coeff_le_of_mvpoly_poly_lem_80
  have h_step_hyp_4500 : ∀ p a w, ConvexMeasureAlgebraNs fun z => IsMvpolyPolyCardExistsPred10 p z a w := by
    intro p a w
    refine det_eq_of_matrix_lem_86 fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [matrixDef_92] using convex_measure_eq_lem_2134 (w (p.2 j))
    · simpa [matrixDef_92] using h_ne_hyp_236 (p.1 (a.succAbove i)) (p.2 j)
  set m : ℂ → (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ :=
    fun z p => (Matrix.of fun a b => V z (p.1 a) (p.2 b)).det with hm
  have hmt : ConvexMeasureAlgebraNs m := has_deriv_deriv_card_eq_lem fun p => det_eq_of_matrix_lem_86 fun a b => h_ne_hyp_236 _ _
  obtain ⟨g, hg, hg1⟩ := h_step_hyp_29298 _ m hmt fun z hz h => by
    obtain ⟨p, hp⟩ := matrix_det_ne_zero_of_finrank_submodule_lem (V z) (mvpoly_poly_finrank_eq_lem C (hXC z hz))
    exact hp (congrFun h p)
  refine ⟨fun z i k => ∑ p, g z p * ∑ a : Fin (n + 1), (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) *
    IsMvpolyPolyCardExistsPred10 p z a (Pi.single k 1), ?_, ?_⟩
  · exact has_deriv_deriv_card_eq_lem fun i => has_deriv_deriv_card_eq_lem fun k => sum_mem_lem_222 _ fun p _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 hg p)
      (sum_mem_lem_222 _ fun a _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_2134 _) (h_step_hyp_4500 p a _))
  intro z hz w hw
  obtain ⟨s, hs⟩ := submodule_eq_of_finrank_lem _ (mvpoly_poly_finrank_eq_lem C (hXC z hz))
  have key : ∀ p, m z p • w = ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * IsMvpolyPolyCardExistsPred10 p z a w) • V z (p.1 a) := fun p =>
    det_eq_of_submodule_matrix_lem (fun a => V z (p.1 a)) p.2 s w
      (fun a => hs ▸ Submodule.subset_span ⟨p.1 a, rfl⟩) (hs ▸ hw)
  have matrixLinearDef_1242 : ∀ p a, IsMvpolyPolyCardExistsPred10 p z a w = ∑ k, w k * IsMvpolyPolyCardExistsPred10 p z a (Pi.single k 1) := fun p a => by
    simp only [supp_coeff_le_of_mvpoly_poly_lem_80]
    rw [det_eq_lem_302]
    rfl
  have hS : schemes_curves_prop_lem_8 C.value (X z) (Matrix.of (fun i k => ∑ p, g z p * ∑ a : Fin (n + 1),
      (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) * IsMvpolyPolyCardExistsPred10 p z a (Pi.single k 1)) *ᵥ w) =
      ∑ p, g z p • ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * IsMvpolyPolyCardExistsPred10 p z a w) • V z (p.1 a) := by
    rw [mvpoly_poly_sum_eq_lem_90]
    ext l
    simp only [matrixLinearDef_1242, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]; arg 2; ext p; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [h_step_hyp_56340]
    ring
  rw [hS]
  simp_rw [← key, smul_smul, ← Finset.sum_smul]
  have := hg1 z hz
  simp only [dotProduct] at this
  rw [this, one_smul]

private lemma lin_indep_prop_lem_96 {m P : ℕ} {F L : Fin m → Space2 P}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma matrix_eq_lem_206 {P : ℕ} {A B : Matrix (Fin P) (Fin P) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma matrix_eq_lem_2400 {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → Space2 k} (hM : ConvexMeasureAlgebraNs M)
    (core_arithmetic_eq_lem_15176 : ConvexMeasureAlgebraNs v) : ConvexMeasureAlgebraNs (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine has_deriv_deriv_card_eq_lem fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact sum_mem_lem_222 _ fun l _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hM i) l) (convex_measure_eq_lem_3754 core_arithmetic_eq_lem_15176 l)

private lemma matrix_eq_lem_1408 {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → Space2 m} (hM : ConvexMeasureAlgebraNs M)
    (core_arithmetic_eq_lem_15176 : ConvexMeasureAlgebraNs v) : ConvexMeasureAlgebraNs (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine has_deriv_deriv_card_eq_lem fun i => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact sum_mem_lem_222 _ fun l _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 core_arithmetic_eq_lem_15176 l) (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hM l) i)

private lemma matrix_eq_lem_1684 {P : ℕ} {M M' : ℂ → Fin P → Fin P → ℂ} (hM : ConvexMeasureAlgebraNs M) (hM' : ConvexMeasureAlgebraNs M') :
    ConvexMeasureAlgebraNs (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine has_deriv_deriv_card_eq_lem fun k => has_deriv_deriv_card_eq_lem fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact sum_mem_lem_222 _ fun j _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hM k) j) (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hM' j) l)

theorem submodule_eq_lem_14 : IsCoreArithmeticEqPred2166 := by
  intro h_step_hyp_29298 h_step_hyp_51614 N n C X hX hXC
  set complex_analytic_eq_lem_662 : ℂ → Submodule ℂ (Space2 C.P) := fun z =>
    Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)) with h_eq_hyp_5796
  obtain ⟨S, hS, h_mem_hyp_1024⟩ := mvpoly_poly_submodule_mem_lem_2 h_step_hyp_29298 C hX hXC
  set e : ℂ → Space2 C.P := fun z l => MvPolynomial.eval (X z) (C.euler l) with h_step_hyp_48986
  have he : ConvexMeasureAlgebraNs e := has_deriv_deriv_card_eq_lem fun l => mvpoly_poly_eq_lem_1038 hX _
  have h_step_hyp_45142 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ complex_analytic_eq_lem_662 z := fun z hz => mvpoly_poly_submodule_mem_lem_22 C (hXC z hz)
  obtain ⟨a, ha, polynomial_rings_lt_lem_106⟩ := h_step_hyp_29298 (Fin C.P) e he fun z hz => mvpoly_poly_ne_zero_lem_288 C (hXC z hz)
  set R : ℂ → Fin C.P → Fin C.P → ℂ := fun z l k => ∑ i, MvPolynomial.eval (X z) (C.value i l) * S z i k
    with h_eq_hyp_7114
  have h_supp_mem_hyp_58 : ∀ z w, Matrix.of (R z) *ᵥ w = schemes_curves_prop_lem_8 C.value (X z) (Matrix.of (S z) *ᵥ w) := by
    intro z w
    ext l
    simp only [h_eq_hyp_7114, schemes_curves_prop_lem_8, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_step_hyp_39874 : ConvexMeasureAlgebraNs R := has_deriv_deriv_card_eq_lem fun l => has_deriv_deriv_card_eq_lem fun k =>
    sum_mem_lem_222 _ fun i _ => convex_measure_eq_lem_3026 (mvpoly_poly_eq_lem_1038 hX _) (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 hS i) k)
  have hRT : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w, Matrix.of (R z) *ᵥ w ∈ complex_analytic_eq_lem_662 z) ∧
      ∀ w ∈ complex_analytic_eq_lem_662 z, Matrix.of (R z) *ᵥ w = w := fun z hz =>
    ⟨fun w => by rw [h_supp_mem_hyp_58]; exact mvpoly_poly_submodule_mem_lem_28 C _ _, fun w hw => by rw [h_supp_mem_hyp_58]; exact h_mem_hyp_1024 z hz w hw⟩
  set P : ℂ → Fin C.P → Fin C.P → ℂ := fun z k l => R z k l - e z k * ∑ j, a z j * R z j l with h_step_hyp_50862
  have h_step_hyp_25710 : ∀ z w, Matrix.of (P z) *ᵥ w = Matrix.of (R z) *ᵥ w - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ w)) • e z := by
    intro z w
    ext k
    simp only [h_step_hyp_50862, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_step_hyp_50318 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, Matrix.of (P z) *ᵥ w ∈ complex_analytic_eq_lem_662 z := fun z hz w => by
    rw [h_step_hyp_25710]; exact Submodule.sub_mem _ ((hRT z hz).1 w) (Submodule.smul_mem _ _ (h_step_hyp_45142 z hz))
  have h_supp_mem_hyp_66 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, a z ⬝ᵥ (Matrix.of (P z) *ᵥ w) = 0 := fun z hz w => by
    rw [h_step_hyp_25710, dotProduct_sub, dotProduct_smul, polynomial_rings_lt_lem_106 z hz, smul_eq_mul, mul_one, sub_self]
  have hPe : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ e z = 0 := fun z hz => by
    rw [h_step_hyp_25710, (hRT z hz).2 _ (h_step_hyp_45142 z hz), polynomial_rings_lt_lem_106 z hz, one_smul, sub_self]
  have h_eq_hyp_7050 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ w) = Matrix.of (P z) *ᵥ w := fun z hz w => by
    rw [h_step_hyp_25710 (z := z) (w := Matrix.of (P z) *ᵥ w), (hRT z hz).2 _ (h_step_hyp_50318 z hz w), h_supp_mem_hyp_66 z hz w, zero_smul, sub_zero]
  have h_step_hyp_6752 : ConvexMeasureAlgebraNs P := has_deriv_deriv_card_eq_lem fun k => has_deriv_deriv_card_eq_lem fun l => deriv_eq_lem_244 (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 h_step_hyp_39874 k) l)
    (convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 he k) (sum_mem_lem_222 _ fun j _ => convex_measure_eq_lem_3026 (convex_measure_eq_lem_3754 ha j)
      (convex_measure_eq_lem_3754 (convex_measure_eq_lem_3754 h_step_hyp_39874 j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := h_step_hyp_51614 C.P P h_step_hyp_6752 fun z hz =>
    matrix_eq_lem_206 fun w => by rw [← Matrix.mulVec_mulVec, h_eq_hyp_7050 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨f, h_lin_indep_hyp_64, h_mem_hyp_3396⟩ := lin_indep_eq_zero_of_finrank_submodule_lem (complex_analytic_eq_lem_662 0) (mvpoly_poly_finrank_eq_lem C (hXC 0 h0)) (a 0) (e 0)
    (h_step_hyp_45142 0 h0) (polynomial_rings_lt_lem_106 0 h0)
  obtain ⟨ℓ, hℓ⟩ := matrix_linear_eq_of_lin_indep_lem_14 f h_lin_indep_hyp_64
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => by
    rw [h_step_hyp_25710, (hRT 0 h0).2 _ (h_mem_hyp_3396 j).1, (h_mem_hyp_3396 j).2, zero_smul, sub_zero]
  set B : ℂ → Fin n → Space2 C.P := fun z j => Matrix.of (U z) *ᵥ f j with h_step_hyp_21066
  set L : ℂ → Fin (n + 1) → Space2 C.P := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with h_log_abs_hyp_20
  set c : ℂ → Fin n → Space2 C.R := fun z j => Matrix.of (S z) *ᵥ B z j with h_step_hyp_53444
  have h_step_hyp_40716 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [h_step_hyp_21066]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have h_mem_hyp_3230 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j ∈ complex_analytic_eq_lem_662 z := fun z hz j => by
    rw [h_step_hyp_40716 z hz j]; exact h_step_hyp_50318 z hz _
  have h_step_hyp_18382 : ∀ z ∈ closedBall (0 : ℂ) 1, C.mvpolyPolyCoeffDef (X z) (c z) = Fin.cons (e z) (B z) := by
    intro z hz
    refine funext fun b => Fin.cases ?_ (fun j => ?_) b
    · rfl
    · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ, h_step_hyp_53444]
      rw [h_mem_hyp_1024 z hz _ (h_mem_hyp_3230 z hz j)]
  have h_sum_hyp_218 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ b d,
      L z b ⬝ᵥ C.mvpolyPolyCoeffDef (X z) (c z) d = if b = d then 1 else 0 := by
    intro z hz b d
    rw [h_step_hyp_18382 z hz]
    refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) d
    · simp only [h_log_abs_hyp_20, Fin.cons_zero, ite_true]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_step_hyp_45142 z hz), polynomial_rings_lt_lem_106 z hz]
    · simp only [h_log_abs_hyp_20, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_mem_hyp_3230 z hz k), h_step_hyp_40716 z hz k, h_supp_mem_hyp_66 z hz]
    · simp only [h_log_abs_hyp_20, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPe z hz, Matrix.mulVec_zero, dotProduct_zero]
    · simp only [h_log_abs_hyp_20, Fin.cons_succ, Fin.succ_inj]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← h_step_hyp_40716 z hz k, h_step_hyp_21066]
      simp only
      rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, hℓ]
  have h_step_hyp_32860 : ConvexMeasureAlgebraNs B := has_deriv_deriv_card_eq_lem fun j => matrix_eq_lem_2400 hU (convex_measure_eq_lem_2134 (f j))
  have h_step_hyp_9212 : ConvexMeasureAlgebraNs c := has_deriv_deriv_card_eq_lem fun j => matrix_eq_lem_2400 hS (convex_measure_eq_lem_3754 h_step_hyp_32860 j)
  have h_step_hyp_36102 : ConvexMeasureAlgebraNs L := by
    refine has_deriv_deriv_card_eq_lem fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [h_log_abs_hyp_20] using matrix_eq_lem_1408 h_step_hyp_39874 ha
    · have h := matrix_eq_lem_1408 (matrix_eq_lem_1684 hW h_step_hyp_6752) (convex_measure_eq_lem_2134 (E := Space2 C.P) (ℓ j))
      simp only [h_log_abs_hyp_20, Fin.cons_succ]
      exact h
  obtain ⟨T1, val_fld_5822⟩ := convex_measure_exists_lem_118 hX
  obtain ⟨MatrixLinearNs352, val_fld_6406⟩ := convex_measure_exists_lem_118 h_step_hyp_9212
  obtain ⟨PolynomialRingsNs1402, val_fld_5644⟩ := convex_measure_exists_lem_118 h_step_hyp_36102
  refine ⟨max (max T1 MatrixLinearNs352) PolynomialRingsNs1402, fun r hr => ⟨fun z => c (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have h_ne_zero_hyp_1034 : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact ⟨hXC _ h_ne_zero_hyp_1034, h_sum_hyp_218 _ h_ne_zero_hyp_1034⟩
  · exact convex_measure_exists_lem_132 (val_fld_5822 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact convex_measure_exists_lem_132 (val_fld_6406 r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact convex_measure_exists_lem_132 (val_fld_5644 r hr) (le_max_right _ _)

end Arithmetic2.Hyperbolic.Log2
