import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.ComplexAnalytic.ComplexAnalyticNs102MvpolyPolyCont
import Proofs.MatrixLinear.MatrixLinearNs40ArtinGaloisIff

noncomputable section

open Metric Set Filter Topology Module

namespace Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

private def mvpolyPolyDef_1406 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N) :
    Space2 R →ₗ[ℂ] Space2 P where
  toFun := schemes_curves_prop_lem_8 σ y
  map_add' c d := by
    funext l
    simp [schemes_curves_prop_lem_8, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext l
    simp [schemes_curves_prop_lem_8, Finset.mul_sum, mul_assoc]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_214 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N) (c : Space2 R) :
    mvpolyPolyDef_1406 σ y c = schemes_curves_prop_lem_8 σ y c := rfl

private def submoduleDef_72 (C : Cone N n) (y : Space2 N) : Submodule ℂ (Space2 N) where
  carrier := {V | C.ConvexMeasureConeNs6 y V}
  add_mem' {V W} hV hW j := by
    have h1 : deriv_sum_eq_lem_42 (C.eqn j) y ⬝ᵥ V = 0 := hV j
    have h2 : deriv_sum_eq_lem_42 (C.eqn j) y ⬝ᵥ W = 0 := hW j
    show deriv_sum_eq_lem_42 (C.eqn j) y ⬝ᵥ (V + W) = 0
    rw [dotProduct_add, h1, h2, add_zero]
  zero_mem' j := dotProduct_zero _
  smul_mem' a V hV j := by
    have h1 : deriv_sum_eq_lem_42 (C.eqn j) y ⬝ᵥ V = 0 := hV j
    show deriv_sum_eq_lem_42 (C.eqn j) y ⬝ᵥ (a • V) = 0
    rw [dotProduct_smul, h1, smul_zero]

private lemma lin_indep_eq_lem_88 {V W₁ W₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W₁]
    [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] (f : V →ₗ[ℂ] W₁) (g : V →ₗ[ℂ] W₂)
    (h : LinearMap.ker f ≤ LinearMap.ker g) {ι : Type} [Fintype ι] (d : ι → V)
    (hg : LinearIndependent ℂ fun i => g (d i)) : LinearIndependent ℂ fun i => f (d i) := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro w hw
  refine hg w ?_
  have h1 : f (∑ i, w i • d i) = 0 := by
    rw [map_sum]
    simp_rw [map_smul]
    exact hw
  have h2 := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr h1))
  rw [map_sum] at h2
  simp_rw [map_smul] at h2
  exact h2

namespace Pair
variable (C : Pair N n)

private lemma matrix_linear_le_lem_1542 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    LinearMap.ker (mvpolyPolyDef_1406 C.value y) ≤ LinearMap.ker (mvpolyPolyDef_1406 C.field y) := by
  intro c hc
  rw [LinearMap.mem_ker, matrix_linear_eq_of_mvpoly_poly_lem_214] at hc ⊢
  exact (C.fibre y hy).2.2.1 c hc

private lemma finrank_eq_lem_154 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    finrank ℂ (LinearMap.range (mvpolyPolyDef_1406 C.value y)) = n + 1 := by
  have h : mvpolyPolyDef_1406 C.value y =
      Fintype.linearCombination ℂ (Matrix.of fun i a => MvPolynomial.eval y (C.value i a)).row := by
    refine LinearMap.ext fun c => funext fun l => ?_
    rw [Fintype.linearCombination_apply, matrix_linear_eq_of_mvpoly_poly_lem_214, Finset.sum_apply]
    simp [schemes_curves_prop_lem_8, Matrix.row]
  rw [h, Fintype.range_linearCombination, ← Matrix.rank_eq_finrank_span_row]
  exact (C.fibre y hy).2.1

private lemma matrix_linear_le_lem_2036 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    LinearMap.range (mvpolyPolyDef_1406 C.field y) ≤ submoduleDef_72 C.toCone y := by
  rintro V ⟨c, rfl⟩
  exact (C.fibre y hy).1 c

private lemma finrank_eq_lem_124 (hC : IsMvpolyPolyCompactIffPred) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    finrank ℂ (submoduleDef_72 C.toCone y) = n + 1 := by
  obtain ⟨-, ⟨V, hV⟩, h_mem_hyp_2074, -⟩ := ((hC N n C.toCone).2.2 y hy)
  have h : submoduleDef_72 C.toCone y = Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space2 N)) :=
    le_antisymm (fun W hW => h_mem_hyp_2074 _ hV W hW)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hV.2.1 a))
  rw [h, finrank_span_eq_card hV.2.2, Fintype.card_fin]

private lemma matrix_linear_eq_lem_8204 {y : Space2 N} (hy : y ∈ C.tot_deg_ne_zero_lem_2) :
    LinearMap.range (mvpolyPolyDef_1406 C.field y) = submoduleDef_72 C.toCone y := by
  refine le_antisymm (C.matrix_linear_le_lem_2036 hy.1) fun V hV => ?_
  obtain ⟨c, hc⟩ := (C.fibre y hy.1).2.2.2.2.mpr hy.2 V hV
  exact ⟨c, hc⟩

private lemma matrix_linear_mem_lem_2012 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12)
    (h : submoduleDef_72 C.toCone y ≤ LinearMap.range (mvpolyPolyDef_1406 C.field y)) : y ∈ C.tot_deg_ne_zero_lem_2 := by
  refine ⟨hy, (C.fibre y hy).2.2.2.2.mp fun V hV => ?_⟩
  obtain ⟨c, hc⟩ := h hV
  exact ⟨c, hc⟩

private lemma matrix_linear_le_lem_2184 (hC : IsMvpolyPolyCompactIffPred) {y : Space2 N} (hy : y ∈ C.tot_deg_ne_zero_lem_2) :
    LinearMap.ker (mvpolyPolyDef_1406 C.field y) ≤ LinearMap.ker (mvpolyPolyDef_1406 C.value y) := by
  have hf := LinearMap.finrank_range_add_finrank_ker (mvpolyPolyDef_1406 C.field y)
  have core_arithmetic_eq_lem_15176 := LinearMap.finrank_range_add_finrank_ker (mvpolyPolyDef_1406 C.value y)
  rw [C.matrix_linear_eq_lem_8204 hy, C.finrank_eq_lem_124 hC hy.1] at hf
  rw [C.finrank_eq_lem_154 hy.1] at core_arithmetic_eq_lem_15176
  exact (Submodule.eq_of_le_of_finrank_eq (C.matrix_linear_le_lem_1542 hy.1) (by omega)).symm.le

private lemma mvpoly_poly_eq_lem_1878 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) : ∃ d : Space2 C.R,
    schemes_curves_prop_lem_8 C.field y d = y ∧ schemes_curves_prop_lem_8 C.value y d = fun a => MvPolynomial.eval y (C.euler a) :=
  (C.fibre y hy).2.2.2.1

private lemma schemes_curves_mem_lem_6 {y : Space2 N} {d : Space2 C.R}
    (hd : schemes_curves_prop_lem_8 C.value y d = fun a => MvPolynomial.eval y (C.euler a)) (c : Fin n → Space2 C.R) :
    C.mvpolyPolyCoeffDef y c = fun a => schemes_curves_prop_lem_8 C.value y ((Fin.cons d c : Fin (n + 1) → Space2 C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [Pair.mvpolyPolyCoeffDef, hd]

private lemma matrix_linear_eq_lem_10630 {y : Space2 N} {d : Space2 C.R} (hd : schemes_curves_prop_lem_8 C.field y d = y)
    (c : Fin n → Space2 C.R) : (Fin.cons y fun j => schemes_curves_prop_lem_8 C.field y (c j) : Fin (n + 1) → Space2 N) =
      fun a => schemes_curves_prop_lem_8 C.field y ((Fin.cons d c : Fin (n + 1) → Space2 C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [hd]

private lemma sum_eq_of_matrix_lem_30 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) {m : ℕ} (d d' : Fin m → Space2 C.R)
    (M : Matrix (Fin m) (Fin m) ℂ) (h : ∀ a, schemes_curves_prop_lem_8 C.value y (d a) = ∑ b, M a b • schemes_curves_prop_lem_8 C.value y (d' b)) (a : Fin m) :
    schemes_curves_prop_lem_8 C.field y (d a) = ∑ b, M a b • schemes_curves_prop_lem_8 C.field y (d' b) := by
  have h1 : mvpolyPolyDef_1406 C.value y (d a - ∑ b, M a b • d' b) = 0 := by
    rw [map_sub, map_sum]
    simp_rw [map_smul, matrix_linear_eq_of_mvpoly_poly_lem_214]
    rw [h a, sub_self]
  have h2 := LinearMap.mem_ker.mp (C.matrix_linear_le_lem_1542 hy (LinearMap.mem_ker.mpr h1))
  rw [map_sub, map_sum] at h2
  simp_rw [map_smul, matrix_linear_eq_of_mvpoly_poly_lem_214] at h2
  exact sub_eq_zero.mp h2

private lemma submodule_eq_lem_78 {y : Space2 N} {c : Fin n → Space2 C.R} (hc : C.LinearRecurrenceNs4 y c) :
    Submodule.span ℂ (Set.range (C.mvpolyPolyCoeffDef y c)) = LinearMap.range (mvpolyPolyDef_1406 C.value y) := by
  obtain ⟨d, -, hd⟩ := C.mvpoly_poly_eq_lem_1878 hc.1
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => ?_)) ?_
  · rw [C.schemes_curves_mem_lem_6 hd]
    exact ⟨_, rfl⟩
  · rw [finrank_span_eq_card hc.2, Fintype.card_fin, C.finrank_eq_lem_154 hc.1]

private lemma matrix_linear_exists_lem_2 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) : ∃ c, C.LinearRecurrenceNs4 y c := by
  obtain ⟨d₀, hf, core_arithmetic_eq_lem_15176⟩ := C.mvpoly_poly_eq_lem_1878 hy
  have he : schemes_curves_prop_lem_8 C.value y d₀ ≠ 0 := by
    intro h0
    have hk : d₀ ∈ LinearMap.ker (mvpolyPolyDef_1406 C.value y) := h0
    have := C.matrix_linear_le_lem_1542 hy hk
    rw [LinearMap.mem_ker, matrix_linear_eq_of_mvpoly_poly_lem_214, hf] at this
    exact hy.1 this
  have key : ∀ m ≤ n, ∃ c : Fin m → Space2 C.R,
      LinearIndependent ℂ fun a => schemes_curves_prop_lem_8 C.value y ((Fin.cons d₀ c : Fin (m + 1) → Space2 C.R) a) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.mpr ?_
      have h0 : ∀ i : Fin (0 + 1), (Fin.cons d₀ Fin.elim0 : Fin (0 + 1) → Space2 C.R) i = d₀ := fun i => by
        rw [Subsingleton.elim i 0, Fin.cons_zero]
      rw [h0]
      exact he
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      set W := LinearMap.range (mvpolyPolyDef_1406 C.value y)
      let v : Fin (m + 1) → W := fun a => ⟨schemes_curves_prop_lem_8 C.value y ((Fin.cons d₀ c : Fin (m + 1) → Space2 C.R) a),
        LinearMap.mem_range_self (mvpolyPolyDef_1406 C.value y) _⟩
      have hv' : LinearIndependent ℂ v := LinearIndependent.of_comp W.subtype hc
      have hlt : m + 1 < finrank ℂ W := by rw [C.finrank_eq_lem_154 hy]; omega
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv' hlt
      obtain ⟨d, hd⟩ := LinearMap.mem_range.mp x.2
      refine ⟨Fin.snoc c d, ?_⟩
      have mvpoly_poly_coeff_eq_lem_106 := hx.map' W.subtype (Submodule.ker_subtype W)
      convert mvpoly_poly_coeff_eq_lem_106 using 1
      funext a
      rw [Fin.cons_snoc_eq_snoc_cons]
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp [Fin.snoc_last, ← hd, matrix_linear_eq_of_mvpoly_poly_lem_214]
      · simp [Fin.snoc_castSucc, v]
  obtain ⟨c, hc⟩ := key n le_rfl
  exact ⟨c, hy, by rw [C.schemes_curves_mem_lem_6 core_arithmetic_eq_lem_15176 c]; exact hc⟩

private lemma analytic_norm_exists_lem {y : Space2 N} {c : Fin n → Space2 C.R} (hc : C.LinearRecurrenceNs4 y c) (b : Space2 C.R) :
    ∃ (a₀ : ℂ) (a : Fin n → ℂ), schemes_curves_prop_lem_8 C.value y b = a₀ • C.mvpolyPolyCoeffDef y c 0 + ∑ j, a j • schemes_curves_prop_lem_8 C.value y (c j) ∧
      schemes_curves_prop_lem_8 C.field y b = a₀ • y + ∑ j, a j • schemes_curves_prop_lem_8 C.field y (c j) := by
  obtain ⟨d₀, hf, core_arithmetic_eq_lem_15176⟩ := C.mvpoly_poly_eq_lem_1878 hc.1
  have hb : schemes_curves_prop_lem_8 C.value y b ∈ Submodule.span ℂ (Set.range (C.mvpolyPolyCoeffDef y c)) := by
    rw [C.submodule_eq_lem_78 hc]
    exact LinearMap.mem_range_self (mvpolyPolyDef_1406 C.value y) b
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hb
  have zmodDef_48 : ∀ a : Fin (n + 1), schemes_curves_prop_lem_8 C.value y ((fun _ => b) a) =
      ∑ b', (Matrix.of fun (_ : Fin (n + 1)) b' => l b') a b' •
        schemes_curves_prop_lem_8 C.value y ((Fin.cons d₀ c : Fin (n + 1) → Space2 C.R) b') := by
    intro a
    simp only [Matrix.of_apply]
    rw [← hl, C.schemes_curves_mem_lem_6 core_arithmetic_eq_lem_15176 c]
  have h_step_hyp_18522 := C.sum_eq_of_matrix_lem_30 hc.1 (fun _ => b) (Fin.cons d₀ c) _ zmodDef_48 0
  refine ⟨l 0, fun j => l j.succ, ?_, ?_⟩
  · rw [← hl, Fin.sum_univ_succ]
    simp [Pair.mvpolyPolyCoeffDef]
  · rw [h_step_hyp_18522, Fin.sum_univ_succ]
    simp [hf]

private lemma matrix_linear_iff_lem_1158 (hC : IsMvpolyPolyCompactIffPred) {y : Space2 N} {c : Fin n → Space2 C.R} (hc : C.LinearRecurrenceNs4 y c) :
    y ∈ C.tot_deg_ne_zero_lem_2 ↔ C.IsFrame y (Fin.cons y fun j => schemes_curves_prop_lem_8 C.field y (c j)) := by
  obtain ⟨d₀, hf, core_arithmetic_eq_lem_15176⟩ := C.mvpoly_poly_eq_lem_1878 hc.1
  rw [C.matrix_linear_eq_lem_10630 hf c]
  constructor
  · intro hi
    refine ⟨hc.1, fun a => C.matrix_linear_le_lem_2036 hc.1 (LinearMap.mem_range_self _ _), ?_⟩
    have hli := hc.2
    rw [C.schemes_curves_mem_lem_6 core_arithmetic_eq_lem_15176 c] at hli
    exact lin_indep_eq_lem_88 (mvpolyPolyDef_1406 C.field y) (mvpolyPolyDef_1406 C.value y) (C.matrix_linear_le_lem_2184 hC hi)
      (Fin.cons d₀ c) hli
  · intro hF
    apply C.matrix_linear_mem_lem_2012 hc.1
    have hle : Submodule.span ℂ (Set.range fun a => schemes_curves_prop_lem_8 C.field y ((Fin.cons d₀ c : Fin (n + 1) → Space2 C.R) a))
        ≤ submoduleDef_72 C.toCone y := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hF.2.1 a)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hF.2.2, Fintype.card_fin, C.finrank_eq_lem_124 hC hc.1])
    rw [← heq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => LinearMap.mem_range_self (mvpolyPolyDef_1406 C.field y) _)

private lemma polynomial_rings_mem_lem_632 (hC : IsMvpolyPolyCompactIffPred) {y : Space2 N} (hy : y ∈ C.tot_deg_ne_zero_lem_2) {a : ℂ} (ha : a ≠ 0) :
    a • y ∈ C.tot_deg_ne_zero_lem_2 := by
  have hs := ((hC N n C.toCone).2.2 y hy.1).1
  have hay : a • y ∈ C.matrix_linear_nonempty_lem_12 := (hs a ha).1
  apply C.matrix_linear_mem_lem_2012 hay
  intro V hV
  have h_step_hyp_29564 : C.ConvexMeasureConeNs6 y V := by
    have := ((hC N n C.toCone).2.2 (a • y) hay).1 a⁻¹ (inv_ne_zero ha)
    have h2 := this.2 V hV
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
  have hmem : V ∈ LinearMap.range (mvpolyPolyDef_1406 C.field y) := by
    rw [C.matrix_linear_eq_lem_8204 hy]
    exact h_step_hyp_29564
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hmem
  refine ⟨(a ^ C.e)⁻¹ • c, ?_⟩
  funext l
  have deriv_coeff_nat_deg_le_lem_6 : a ^ C.e ≠ 0 := pow_ne_zero _ ha
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_214, schemes_curves_prop_lem_8, Pi.smul_apply, smul_eq_mul,
    Arithmetic2.Hyperbolic.ComplexAnalyticNs102.matrix_linear_eq_lem_136 (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private lemma cont_matrix_det_ne_zero_lem {k M : ℕ} : Continuous (matrixMatrixDef_4 : (Fin k → Space2 M) → ℝ) := by
  unfold matrixMatrixDef_4
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun B : Fin k → Space2 M => star (B a) ⬝ᵥ B b
  exact (continuous_apply a).star.dotProduct (continuous_apply b)

private lemma cont_eq_lem_56 {M : ℕ} : Continuous (matrixNormSumDef : Space2 M → ℝ) := by
  unfold matrixNormSumDef
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma tensor_liouville_lt_lem_26 {M : ℕ} {y : Space2 M} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold matrixNormSumDef
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_758 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (c : Space2 R) :
    Continuous fun y : Space2 N => schemes_curves_prop_lem_8 σ y c := by
  unfold schemes_curves_prop_lem_8
  exact continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval _)

private lemma polynomial_rings_eq_of_cont_lem_6 (c : Fin n → Space2 C.R) : Continuous fun x => C.mvpolyPolyCoeffDef x c := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_zero]
    exact continuous_pi fun l => MvPolynomial.continuous_eval _
  · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_758 _ _

private lemma cont_eq_lem_78 (c : Fin n → Space2 C.R) :
    Continuous fun x => (Fin.cons x fun j => schemes_curves_prop_lem_8 C.field x (c j) : Fin (n + 1) → Space2 N) := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Fin.cons_zero]
    exact continuous_id'
  · simpa using polynomial_rings_eq_of_mvpoly_poly_lem_758 C.field (c j)

private lemma matrix_linear_eventually_lem_116 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) {y : Space2 N} (hy : y ∈ C.tot_deg_ne_zero_lem_2) :
    ∃ A, ∀ᶠ x in 𝓝[C.matrix_linear_nonempty_lem_12] y, C.MatrixLinearNs1594 x A := by
  obtain ⟨c, hc⟩ := C.matrix_linear_exists_lem_2 hy.1
  set F : Space2 N → Fin (n + 1) → Space2 N := fun x => Fin.cons x fun j => schemes_curves_prop_lem_8 C.field x (c j)
  have hFc : Continuous F := C.cont_eq_lem_78 c
  have hVc : Continuous fun x => C.mvpolyPolyCoeffDef x c := C.polynomial_rings_eq_of_cont_lem_6 c
  have hq : Continuous fun x => matrixNormSumDef x ^ ((n + 1) * C.k) * matrixMatrixDef_4 (F x) :=
    (cont_eq_lem_56.pow _).mul (cont_matrix_det_ne_zero_lem.comp hFc)
  have h_lt_hyp_644 : 0 < matrixMatrixDef_4 (F y) := ((hG N (n + 1)).1 (F y)).2.1.mpr ((C.matrix_linear_iff_lem_1158 hC hc).mp hy).2.2
  have h_step_hyp_29564 : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  have hny : 0 < matrixNormSumDef y := tensor_liouville_lt_lem_26 hy.1.1
  set g := matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c)
  set q := matrixNormSumDef y ^ ((n + 1) * C.k) * matrixMatrixDef_4 (F y)
  have h_mem_hyp_2086 : 0 < q := mul_pos (pow_pos hny _) h_lt_hyp_644
  refine ⟨Real.log (2 * (|g| + 1) / q), ?_⟩
  have matrix_linear_eq_lem_5150 : Real.exp (Real.log (2 * (|g| + 1) / q)) = 2 * (|g| + 1) / q := Real.exp_log (by positivity)
  have h1 : ∀ᶠ x in 𝓝 y, 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef x c) :=
    continuousAt_const.eventually_lt (cont_matrix_det_ne_zero_lem.comp hVc).continuousAt h_step_hyp_29564
  have h2 : ∀ᶠ x in 𝓝 y, matrixMatrixDef_4 (C.mvpolyPolyCoeffDef x c) <
      Real.exp (Real.log (2 * (|g| + 1) / q)) * (matrixNormSumDef x ^ ((n + 1) * C.k) * matrixMatrixDef_4 (F x)) := by
    refine (cont_matrix_det_ne_zero_lem.comp hVc).continuousAt.eventually_lt (continuousAt_const.mul hq.continuousAt) ?_
    show g < Real.exp (Real.log (2 * (|g| + 1) / q)) * q
    rw [matrix_linear_eq_lem_5150, div_mul_cancel₀ _ h_mem_hyp_2086.ne']
    linarith [le_abs_self g]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with x hx h1x h_step_hyp_60530
  intro b
  obtain ⟨d, artin_galois_eq_lem_6832, h_step_hyp_42908⟩ := C.mvpoly_poly_eq_lem_1878 hx
  have hbx : C.LinearRecurrenceNs4 x c := ⟨hx, ((hG C.P (n + 1)).1 _).2.1.mp h1x⟩
  have hmem : ∀ a, C.mvpolyPolyCoeffDef x b a ∈ Submodule.span ℂ (Set.range (C.mvpolyPolyCoeffDef x c)) := by
    intro a
    rw [C.submodule_eq_lem_78 hbx, C.schemes_curves_mem_lem_6 h_step_hyp_42908 b]
    exact LinearMap.mem_range_self _ _
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem a)
  have zmodDef_48 : C.mvpolyPolyCoeffDef x b = fun a => ∑ e, M a e • C.mvpolyPolyCoeffDef x c e := funext fun a => (hM a).symm
  have h_step_hyp_18522 : (Fin.cons x fun j => schemes_curves_prop_lem_8 C.field x (b j) : Fin (n + 1) → Space2 N) =
      fun a => ∑ e, M a e • F x e := by
    have hF' : F x = fun a => schemes_curves_prop_lem_8 C.field x ((Fin.cons d c : Fin (n + 1) → Space2 C.R) a) :=
      C.matrix_linear_eq_lem_10630 artin_galois_eq_lem_6832 c
    rw [C.matrix_linear_eq_lem_10630 artin_galois_eq_lem_6832 b, hF']
    funext a
    refine C.sum_eq_of_matrix_lem_30 hx _ _ M (fun a' => ?_) a
    have h := hM a'
    rw [C.schemes_curves_mem_lem_6 h_step_hyp_42908 b, C.schemes_curves_mem_lem_6 h_step_hyp_42908 c] at h
    exact h.symm
  rw [zmodDef_48, h_step_hyp_18522, ((hG C.P (n + 1)).1 _).2.2 M, ((hG N (n + 1)).1 _).2.2 M]
  calc ‖Matrix.det M‖ ^ 2 * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef x c)
      ≤ ‖Matrix.det M‖ ^ 2 * (Real.exp (Real.log (2 * (|g| + 1) / q)) * (matrixNormSumDef x ^ ((n + 1) * C.k) * matrixMatrixDef_4 (F x))) :=
        mul_le_mul_of_nonneg_left h_step_hyp_60530.le (by positivity)
    _ = _ := by ring

private lemma det_eq_of_matrix_lem_162 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀) :
    AnalyticAt ℂ (fun t => (M t).det) t₀ := by
  simp only [Matrix.det_apply']
  exact Finset.univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ => hM _ _)

private lemma matrix_linear_eq_of_matrix_det_lem_84 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀)
    (h₀ : (M t₀).det ≠ 0) (a b : Fin k) : AnalyticAt ℂ (fun t => (M t)⁻¹ a b) t₀ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_eq_of_matrix_lem_162 hM).inv h₀).mul (det_eq_of_matrix_lem_162 fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact hM i j

private lemma deriv_eventually_lem_8 (hC : IsMvpolyPolyCompactIffPred) (χ : Space2 n → Space2 N) (t₀ : Space2 n)
    (hχ : AnalyticAt ℂ χ t₀) (hy : χ t₀ ∈ C.tot_deg_ne_zero_lem_2) (hF : ∀ᶠ t in 𝓝 t₀, C.IsFrame (χ t) (derivDef_128 χ t)) :
    ∃ c : Space2 n → Fin n → Space2 C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.LinearRecurrenceNs4 (χ t) (c t) ∧ ∀ j, schemes_curves_prop_lem_8 C.field (χ t) (c t j) = fderiv ℂ χ t (convexMeasureDef_898 j) := by
  have hF₀ : C.IsFrame (χ t₀) (derivDef_128 χ t₀) := hF.self_of_nhds
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (χ t) p) t₀ :=
    fun p => (ComplexAnalyticNs102.mvpoly_poly_eq_lem_776 p (χ t₀)).comp hχ
  have hcs : ∀ a, ∃ d : Space2 C.R, schemes_curves_prop_lem_8 C.field (χ t₀) d = derivDef_128 χ t₀ a := by
    intro a
    have hmem : derivDef_128 χ t₀ a ∈ submoduleDef_72 C.toCone (χ t₀) := hF₀.2.1 a
    rw [← C.matrix_linear_eq_lem_8204 hy] at hmem
    obtain ⟨d, hd⟩ := LinearMap.mem_range.1 hmem
    exact ⟨d, hd⟩
  choose cs hcs using hcs
  set B : Space2 n → Fin (n + 1) → Space2 N := fun t a => schemes_curves_prop_lem_8 C.field (χ t) (cs a) with hB
  have hB₀ : B t₀ = derivDef_128 χ t₀ := funext hcs
  obtain ⟨β, hβ⟩ := MatrixLinearNs40.matrix_det_ne_zero_lem_44 (B t₀) (hB₀ ▸ hF₀.2.2)
  set M : Space2 n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t => Matrix.of fun a b => B t a (β b) with hM
  have h_lt_hyp_1186 : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀ := by
    intro a b
    simp only [hM, hB, Matrix.of_apply, schemes_curves_prop_lem_8]
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (matrix_linear_eq_of_mvpoly_poly_lem_12 _)
  have diff_det_eq_of_matrix_lem_6 : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 := (det_eq_of_matrix_lem_162 h_lt_hyp_1186).continuousAt.eventually_ne hβ
  set w : Fin n → Space2 n → Fin (n + 1) → ℂ := fun j t b => fderiv ℂ χ t (convexMeasureDef_898 j) (β b) with hw
  have hwa : ∀ j b, AnalyticAt ℂ (fun t => w j t b) t₀ := by
    intro j b
    have h1 : AnalyticAt ℂ (fun t => fderiv ℂ χ t (convexMeasureDef_898 j)) t₀ :=
      ((ContinuousLinearMap.apply ℂ (Space2 N) (convexMeasureDef_898 j)).analyticAt _).comp hχ.fderiv
    exact analyticAt_pi_iff.1 h1 (β b)
  set m : Fin n → Space2 n → Fin (n + 1) → ℂ := fun j t => Matrix.vecMul (w j t) (M t)⁻¹ with hm
  refine ⟨fun t j => ∑ a, m j t a • cs a, ?_, ?_⟩
  · refine analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun i => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, Matrix.vecMul, dotProduct]
    exact Finset.univ.analyticAt_fun_sum fun a _ => (Finset.univ.analyticAt_fun_sum fun b _ =>
      (hwa j b).mul (matrix_linear_eq_of_matrix_det_lem_84 h_lt_hyp_1186 hβ b a)).mul analyticAt_const
  · filter_upwards [hF, diff_det_eq_of_matrix_lem_6] with t h_has_deriv_hyp_4 hdt
    have matrix_linear_exists_lem_288 : χ t ∈ C.matrix_linear_nonempty_lem_12 := h_has_deriv_hyp_4.1
    have hli : LinearIndependent ℂ (B t) := MatrixLinearNs40.lin_indep_prop_of_matrix_det_lem (B t) β hdt
    have h_mem_hyp_2074 : Submodule.span ℂ (Set.range (B t)) = submoduleDef_72 C.toCone (χ t) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact C.matrix_linear_le_lem_2036 matrix_linear_exists_lem_288 (LinearMap.mem_range_self _ _)
      · rw [finrank_span_eq_card hli, Fintype.card_fin, C.finrank_eq_lem_124 hC matrix_linear_exists_lem_288]
    have h_step_hyp_18522 : ∀ j, schemes_curves_prop_lem_8 C.field (χ t) (∑ a, m j t a • cs a) = fderiv ℂ χ t (convexMeasureDef_898 j) := by
      intro j
      have hmem : fderiv ℂ χ t (convexMeasureDef_898 j) ∈ Submodule.span ℂ (Set.range (B t)) := by
        rw [h_mem_hyp_2074]
        have h1 := h_has_deriv_hyp_4.2.1 j.succ
        simp only [derivDef_128, Fin.cons_succ] at h1
        exact h1
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
      have h_le_hyp_15442 : Matrix.vecMul g (M t) = w j t := by
        funext b
        have h1 := congrFun hg (β b)
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, hM, hw] using h1
      have hgm : m j t = g := by
        simp only [hm]
        rw [← h_le_hyp_15442, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdt), Matrix.vecMul_one]
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_214, map_sum]
      simp only [map_smul, matrix_linear_eq_of_mvpoly_poly_lem_214]
      rw [hgm]
      exact hg
    refine ⟨⟨matrix_linear_exists_lem_288, ?_⟩, h_step_hyp_18522⟩
    obtain ⟨d, hd₁, hd₂⟩ := C.mvpoly_poly_eq_lem_1878 matrix_linear_exists_lem_288
    rw [C.schemes_curves_mem_lem_6 hd₂]
    have h2 := C.matrix_linear_eq_lem_10630 hd₁ (fun j => ∑ a, m j t a • cs a)
    have h3 : (Fin.cons (χ t) fun j => schemes_curves_prop_lem_8 C.field (χ t) (∑ a, m j t a • cs a) : Fin (n + 1) → Space2 N) =
        derivDef_128 χ t := by
      simp only [h_step_hyp_18522]
      rfl
    rw [h3] at h2
    exact lin_indep_eq_lem_88 (mvpolyPolyDef_1406 C.value (χ t)) (mvpolyPolyDef_1406 C.field (χ t)) (C.matrix_linear_le_lem_1542 matrix_linear_exists_lem_288)
      (Fin.cons d (fun j => ∑ a, m j t a • cs a) : Fin (n + 1) → Space2 C.R) (h2 ▸ h_has_deriv_hyp_4.2.2)

end Pair

theorem matrix_linear_eq_lem_5022 : IsCoreArithmeticEqPred1142 := by
  intro hG hC N n C y hy
  refine ⟨C.matrix_linear_exists_lem_2 hy, fun c hc => ⟨C.analytic_norm_exists_lem hc, C.matrix_linear_iff_lem_1158 hC hc⟩,
    fun hi => ⟨fun a ha => C.polynomial_rings_mem_lem_632 hC hi ha, C.matrix_linear_eventually_lem_116 hG hC hi⟩, ?_⟩
  intro χ t₀ hχ h0 hi hF
  exact C.deriv_eventually_lem_8 hC χ t₀ hχ (h0 ▸ hi) hF

end Arithmetic2.Hyperbolic.Log2
