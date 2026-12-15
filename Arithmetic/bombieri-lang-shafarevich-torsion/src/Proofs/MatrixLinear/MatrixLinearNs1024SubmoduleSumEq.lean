import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8

namespace CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs1024

open CoreArithmeticNs1168.K PolynomialRingsNs410

variable {g g' G : ℕ}

theorem submodule_sum_eq_lem_10 : Submodule.span ℝ (Set.range (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 (Fin g) → V (Fin g))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have core_arithmetic_eq_lem_15176 : v = ∑ i, (v.1 i • linear_recurrence_eq_of_computable_lem ((Pi.single i 1, 0) : PolynomialRingsStruct384 (Fin g)) +
      v.2 i • linear_recurrence_eq_of_computable_lem ((0, Pi.single i 1) : PolynomialRingsStruct384 (Fin g))) := by
    ext j <;> simp [linear_recurrence_eq_of_computable_lem, Pi.single_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      apply_ite ((↑) : ℚ → ℝ)]
  rw [core_arithmetic_eq_lem_15176]
  exact Submodule.sum_mem _ fun i _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

private def wittSubspaceDef_798 {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) : V (Fin n) →ₗ[ℚ] PolynomialRingsStruct384 (Fin n) where
  toFun v := (fun i => π (v.1 i), fun i => π (v.2 i))
  map_add' u v := by ext <;> simp
  map_smul' t v := by ext <;> simp

private theorem matrix_linear_eq_lem_10132 {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (q : PolynomialRingsStruct384 (Fin n)) :
    wittSubspaceDef_798 π (r • linear_recurrence_eq_of_computable_lem q) = π r • q := by
  ext i
  · change π (r * (q.1 i : ℝ)) = π r * q.1 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  · change π (r * (q.2 i : ℝ)) = π r * q.2 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem matrix_linear_eq_lem_9294 {n m : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (normSumDef_14 : PolynomialRingsStruct384 (Fin n) →ₗ[ℚ] PolynomialRingsStruct384 (Fin m))
    (ArtinGaloisNs3102 : V (Fin n) →ₗ[ℝ] V (Fin m)) (hT : ∀ a, ArtinGaloisNs3102 (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (normSumDef_14 a)) (v : V (Fin n)) :
    wittSubspaceDef_798 π (ArtinGaloisNs3102 v) = normSumDef_14 (wittSubspaceDef_798 π v) := by
  have key : ∀ u ∈ Submodule.span ℝ (Set.range (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 (Fin n) → V (Fin n))),
      ∀ r : ℝ, wittSubspaceDef_798 π (ArtinGaloisNs3102 (r • u)) = normSumDef_14 (wittSubspaceDef_798 π (r • u)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨q, rfl⟩ := hu
      intro r
      rw [ArtinGaloisNs3102.map_smul, hT, matrix_linear_eq_lem_10132, matrix_linear_eq_lem_10132, map_smul]
    | zero => intro r; simp
    | add u w _ _ hu hw =>
      intro r
      simp only [smul_add, map_add]
      rw [hu r, hw r]
    | smul s u _ hu =>
      intro r
      rw [smul_smul]
      exact hu (r * s)
  simpa using key v (by rw [submodule_sum_eq_lem_10]; exact Submodule.mem_top) 1

theorem matrix_linear_exists_lem_1426 (h_step_hyp_48684 : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin G)) (h_step_hyp_55766 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, h_step_hyp_55766 (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (h_step_hyp_48684 a)) (φQ : PolynomialRingsStruct384 (Fin g') →ₗ[ℚ] PolynomialRingsStruct384 (Fin G)) (h_step_hyp_50160 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, h_step_hyp_50160 (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (φQ a)) (w : PolynomialRingsStruct384 (Fin G)) (x : V (Fin g)) (y : V (Fin g'))
    (h : h_step_hyp_55766 x - h_step_hyp_50160 y = linear_recurrence_eq_of_computable_lem w) : ∃ x₀ y₀, h_step_hyp_48684 x₀ - φQ y₀ = w := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  refine ⟨wittSubspaceDef_798 π x, wittSubspaceDef_798 π y, ?_⟩
  rw [← matrix_linear_eq_lem_9294 π h_step_hyp_48684 h_step_hyp_55766 hψ, ← matrix_linear_eq_lem_9294 π φQ h_step_hyp_50160 hφ, ← map_sub, h, ← one_smul ℝ (linear_recurrence_eq_of_computable_lem w),
    matrix_linear_eq_lem_10132, h1, one_smul]

theorem submodule_mem_lem_364 (h_step_hyp_48684 : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin G)) (h_step_hyp_55766 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, h_step_hyp_55766 (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (h_step_hyp_48684 a)) (φQ : PolynomialRingsStruct384 (Fin g') →ₗ[ℚ] PolynomialRingsStruct384 (Fin G)) (h_step_hyp_50160 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, h_step_hyp_50160 (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (φQ a)) (x : V (Fin g)) (y : V (Fin g')) (h : h_step_hyp_55766 x = h_step_hyp_50160 y) :
    x ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' ((LinearMap.range φQ).comap h_step_hyp_48684 : Set (PolynomialRingsStruct384 (Fin g)))) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hU : ∀ b, wittSubspaceDef_798 (B.coord b) x ∈ (LinearMap.range φQ).comap h_step_hyp_48684 := fun b =>
    Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨wittSubspaceDef_798 (B.coord b) y, by
      rw [← matrix_linear_eq_lem_9294 _ φQ h_step_hyp_50160 hφ, ← h, matrix_linear_eq_lem_9294 _ h_step_hyp_48684 h_step_hyp_55766 hψ]⟩)
  let S := Finset.univ.biUnion fun j => (B.repr (x.1 j)).support ∪ (B.repr (x.2 j)).support
  have key : ∀ t : ℝ, (B.repr t).support ⊆ S → t = ∑ b ∈ S, B b * (B.repr t b : ℝ) := by
    intro t ht
    conv_lhs => rw [← B.linearCombination_repr t, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ ht (fun i a => a • B i) (fun i _ => zero_smul ℚ (B i))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  have hx : x = ∑ b ∈ S, B b • linear_recurrence_eq_of_computable_lem (wittSubspaceDef_798 (B.coord b) x) := by
    ext j
    · simpa [wittSubspaceDef_798, linear_recurrence_eq_of_computable_lem, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.1 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hb⟩
    · simpa [wittSubspaceDef_798, linear_recurrence_eq_of_computable_lem, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.2 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hb⟩
  rw [hx]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hU b, rfl⟩)

end CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs1024
