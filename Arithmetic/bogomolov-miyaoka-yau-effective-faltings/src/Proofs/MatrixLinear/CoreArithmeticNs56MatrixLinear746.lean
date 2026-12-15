import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma matrix_linear_prop_lem_746 {U V : MatrixLinearNs626 X n} {J : X → ℂ} (hV : U.IsCoeffEqZeroPred6 V J) {B : X → ℝ}
    (hB : U.MatrixLinearNs220 B) : V.MatrixLinearNs220 B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨h, -, h_step_hyp_61992, -⟩ := hV.2.2.1
  refine ⟨r, W, fun i => hV.2.2.2.1 _ (hW i), fun x hx => hpos x ?_⟩
  rw [h_step_hyp_61992] at hx
  exact hx.1

private lemma SumStruct52 {U : MatrixLinearNs626 X n} (hα : U.MatrixLinearNs220 U.α) {ι : Type} [Fintype ι]
    (Φ : ι → X → ℝ) (hΦ : ∀ i, U.ConvexMeasureAlgebraNs (Φ i)) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (k₀ : κ) (F : κ → X → ℝ) (c : ι → κ → ℝ),
      (∀ k, U.MatrixLinearNs220 (F k)) ∧ F k₀ = U.α ∧ ∀ i, Φ i = ∑ k, c i k • F k := by
  classical
  choose l hl using fun i => (Finsupp.mem_span_iff_linearCombination ℝ _ _).1 (hΦ i)
  let T := Finset.univ.biUnion fun i => (l i).support
  refine ⟨Option T, inferInstance, inferInstance, none, fun k => k.elim U.α fun g => g.1.1,
    fun i k => k.elim 0 fun g => l i g.1, ?_, rfl, fun i => ?_⟩
  · rintro (_ | g)
    · exact hα
    · exact g.1.2
  · rw [Fintype.sum_option]
    simp only [Option.elim, zero_smul, zero_add]
    rw [Finset.sum_coe_sort T (fun g => l i g • g.1), ← hl i, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (l i) (Finset.subset_biUnion_of_mem (fun i => (l i).support)
        (Finset.mem_univ i)) (fun g a => a • (g : X → ℝ)) (fun _ _ => zero_smul _ _)]

private lemma sum_eq_lem_108 (h_step_hyp_60442 : FinrankSubmoduleStruct22) {V : MatrixLinearNs626 X (n + 1)} (hV : V.IsMvpolyPolyAbsNeZeroPred2) {κ : Type} [Fintype κ]
    (F : κ → X → ℝ) (hF : ∀ k, V.ConvexMeasureAlgebraNs (F k)) (a : κ → ℝ) :
    V.IsAbsEventuallyPred14 (∑ k, a k • F k) = ∑ k, a k * V.IsAbsEventuallyPred14 (F k) := by
  classical
  have hL := (h_step_hyp_60442 n X V hV).1
  have h_eq_hyp_1204 : ∀ s : Finset κ, V.ConvexMeasureAlgebraNs (∑ k ∈ s, a k • F k) := fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k)
  suffices h : ∀ s : Finset κ, V.IsAbsEventuallyPred14 (∑ k ∈ s, a k • F k) = ∑ k ∈ s, a k * V.IsAbsEventuallyPred14 (F k) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (hL 0 (Submodule.zero_mem _)).2.1 0
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      (hL _ (Submodule.smul_mem _ _ (hF k))).2.2 _ (h_eq_hyp_1204 s), (hL _ (hF k)).2.1, ih]

omit [TopologicalSpace X] in
private lemma sum_eq_lem_1972 {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → X → ℝ) (y : κ → ℝ) (k : κ)
    (t : ℝ) : ∑ j, (y + Pi.single k t : κ → ℝ) j • F j = ∑ j, y j • F j + t • F k := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

private lemma diff_deriv_sum_lt_lem (h_subset_hyp_122 : IsTendstoLePred) (hSB : IsMatrixLinearLePred64) (h_mem_hyp_2596 : IsMatrixLinearExistsPred244) (h_step_hyp_18126 : PolynomialRingsLinearNs)
    {U : MatrixLinearNs626 X (n + 1)} (hU : U.IsMatrixLinearEqPred1430) {κ : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (F : κ → X → ℝ) (hF : ∀ k, U.MatrixLinearNs220 (F k)) (hk₀ : F k₀ = U.α) :
    LocallyLipschitz (fun y : κ → ℝ => U.convex_measure_eq_lem_7024 (∑ k, y k • F k)) ∧
      ∀ y, 0 < U.convex_measure_eq_lem_7024 (∑ k, y k • F k) → DifferentiableAt ℝ (fun y : κ → ℝ => U.convex_measure_eq_lem_7024 (∑ k, y k • F k)) y →
        (fun k => fderiv ℝ (fun y : κ → ℝ => U.convex_measure_eq_lem_7024 (∑ k, y k • F k)) y (Pi.single k 1)) ∈
          closure {b | ∃ (V : MatrixLinearNs626 X (n + 1)) (J : X → ℂ) (c : ℝ), 0 < c ∧ U.IsCoeffEqZeroPred6 V J ∧
            b = fun k => c * V.IsAbsEventuallyPred14 (F k)} := by
  have h_eq_hyp_1204 : ∀ y : κ → ℝ, U.ConvexMeasureAlgebraNs (∑ k, y k • F k) := fun y =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
  have core_arithmetic_exists_lem_630 : ∀ (y : κ → ℝ) (k : κ) (t : ℝ), 0 ≤ t →
      U.convex_measure_eq_lem_7024 (∑ j, y j • F j) ≤ U.convex_measure_eq_lem_7024 (∑ j, (y + Pi.single k t : κ → ℝ) j • F j) := by
    intro y k t ht
    have hL := h_subset_hyp_122 n X U _ hU (h_eq_hyp_1204 y)
    rw [sum_eq_lem_1972]
    exact hL.2.2.2.1 (F k) (Submodule.subset_span (hF k)) (hL.2.2.2.2.1 (F k) (hF k)) t ht
  have hmono : Monotone fun y : κ → ℝ => U.convex_measure_eq_lem_7024 (∑ k, y k • F k) := by
    intro y y' hyy'
    have h : ∀ s : Finset κ, U.convex_measure_eq_lem_7024 (∑ j, y j • F j) ≤
        U.convex_measure_eq_lem_7024 (∑ j, (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) j • F j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, show y + (Pi.single a ((y' - y) a) + ∑ k ∈ s, Pi.single k ((y' - y) k)) =
          (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) + Pi.single a ((y' - y) a) by abel]
        exact ih.trans (core_arithmetic_exists_lem_630 _ a _ (sub_nonneg.2 (hyy' a)))
    simpa [Finset.univ_sum_single] using h Finset.univ
  refine h_step_hyp_18126 κ k₀ _ _ (fun y => (h_subset_hyp_122 n X U _ hU (h_eq_hyp_1204 y)).1) hmono (fun y => ?_) (fun y hy ε hε => ?_)
  · simpa only [sum_eq_lem_1972, hk₀] using (h_subset_hyp_122 n X U _ hU (h_eq_hyp_1204 y)).2.2.1
  · obtain ⟨V, l, hl, h_step_hyp_30200, hvol⟩ := h_mem_hyp_2596 n X U _ hU (h_eq_hyp_1204 y) hy ε hε
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    refine ⟨fun i => (n + 1) * V.IsAbsEventuallyPred14 (F i) / (l : ℝ) ^ n,
      ⟨V, h_step_hyp_30200.1.choose, (n + 1) / (l : ℝ) ^ n, by positivity, h_step_hyp_30200.1.choose_spec, by
        funext i; ring⟩, fun i t => ?_⟩
    have hs := hSB n X U V (∑ k, y k • F k + ε • U.α) (F i) l t hU
      (Submodule.add_mem _ (h_eq_hyp_1204 y) (Submodule.smul_mem _ _ (hk₀ ▸ Submodule.subset_span (hF k₀)))) (hF i) hl'
      h_step_hyp_30200
    have core_arithmetic_eq_lem_15176 : U.convex_measure_eq_lem_7024 (∑ k, y k • F k) ≤ V.deg_ne_lem / (l : ℝ) ^ (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [sum_eq_lem_1972, sum_eq_lem_1972, hk₀]
    linarith

theorem matrix_linear_eq_lem_11222 : IsMatrixLinearEqPred750 := by
  intro h_eq_hyp_746 h_subset_hyp_122 h_step_hyp_60442 hSB h_mem_hyp_2596 h_step_hyp_18126 h_step_hyp_55694 n X ι _ _ U B hU hB
  have hα : U.MatrixLinearNs220 U.α := (h_eq_hyp_746.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU.1).2.2.2.2.2.2.1
  constructor
  · classical
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ := SumStruct52 hα B hB
    let A : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun k i => c i k))
    have hA : (fun x : ι → ℝ => U.convex_measure_eq_lem_7024 (∑ i, x i • B i)) = (fun y : κ → ℝ => U.convex_measure_eq_lem_7024 (∑ k, y k • F k)) ∘ A := by
      funext x
      simp only [Function.comp_apply, A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      congr 1
      simp only [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    rw [hA]
    exact (diff_deriv_sum_lt_lem h_subset_hyp_122 hSB h_mem_hyp_2596 h_step_hyp_18126 hU k₀ F hF hk₀).1.comp A.lipschitzWith.locallyLipschitz
  · intro φ β hφ hβ IsPolyCoeffNatDegLePred6
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ :=
      SumStruct52 hα ![φ, β] (fun i => by fin_cases i <;> assumption)
    obtain ⟨h_step_hyp_45620, diff_deriv_eq_lem_12⟩ := diff_deriv_sum_lt_lem h_subset_hyp_122 hSB h_mem_hyp_2596 h_step_hyp_18126 hU k₀ F hF hk₀
    have hφ' : φ = ∑ k, c 0 k • F k := by simpa using hc 0
    have hβ' : β = ∑ k, c 1 k • F k := by simpa using hc 1
    have h_eq_hyp_1204 : ∀ y : κ → ℝ, U.ConvexMeasureAlgebraNs (∑ k, y k • F k) := fun y =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
    have key := h_step_hyp_55694 κ (fun y : κ → ℝ => U.convex_measure_eq_lem_7024 (∑ k, y k • F k)) (c 1) h_step_hyp_45620
      (fun y => (h_subset_hyp_122 n X U _ hU (h_eq_hyp_1204 y)).1) (fun y hy hd => ?_) (c 0) 1 zero_le_one
    · simpa [hφ', hβ', add_smul, Finset.sum_add_distrib] using key
    have hD := diff_deriv_eq_lem_12 y hy hd
    set D := {b | ∃ (V : MatrixLinearNs626 X (n + 1)) (J : X → ℂ) (a : ℝ), 0 < a ∧ U.IsCoeffEqZeroPred6 V J ∧
      b = fun k => a * V.IsAbsEventuallyPred14 (F k)}
    have hH : IsClosed {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
    have h_le_hyp_12488 : D ⊆ {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} := by
      rintro b ⟨V, J, a, ha, hch, rfl⟩
      show 0 ≤ ∑ k, c 1 k * (a * V.IsAbsEventuallyPred14 (F k))
      rw [show ∑ k, c 1 k * (a * V.IsAbsEventuallyPred14 (F k)) = a * ∑ k, c 1 k * V.IsAbsEventuallyPred14 (F k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
        ← sum_eq_lem_108 h_step_hyp_60442 hch.1 F (fun k => Submodule.subset_span (matrix_linear_prop_lem_746 hch (hF k))) (c 1), ← hβ']
      exact mul_nonneg ha.le (IsPolyCoeffNatDegLePred6 V J hch)
    have h1 := closure_minimal h_le_hyp_12488 hH hD
    have hc1 : c 1 = ∑ k, c 1 k • Pi.single k (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc1, map_sum]
    simpa [mul_comm] using h1

end Arithmetic2.MilnorWood.CoreArithmeticNs56
