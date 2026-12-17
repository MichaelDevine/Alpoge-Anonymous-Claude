import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff

namespace AuxNs4304.AuxNs98.AuxNs2684

open AuxNs2092.K aux_sym_1701

variable {g g' G : ℕ}

theorem submodule_eq_lem_56 : Submodule.span ℝ (Set.range (aux_sym_152 : aux_sym_9092 (Fin g) → V (Fin g))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have aux_sym_6589 : v = ∑ i, (v.1 i • aux_sym_152 ((Pi.single i 1, 0) : aux_sym_9092 (Fin g)) +
      v.2 i • aux_sym_152 ((0, Pi.single i 1) : aux_sym_9092 (Fin g))) := by
    ext j <;> simp [aux_sym_152, Pi.single_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      apply_ite ((↑) : ℚ → ℝ)]
  rw [aux_sym_6589]
  exact Submodule.sum_mem _ fun i _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

private def auxDef_10532 {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) : V (Fin n) →ₗ[ℚ] aux_sym_9092 (Fin n) where
  toFun v := (fun i => π (v.1 i), fun i => π (v.2 i))
  map_add' u v := by ext <;> simp
  map_smul' t v := by ext <;> simp

private theorem eq_of_linear_map_lem_58 {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (q : aux_sym_9092 (Fin n)) :
    auxDef_10532 π (r • aux_sym_152 q) = π r • q := by
  ext i
  · change π (r * (q.1 i : ℝ)) = π r * q.1 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  · change π (r * (q.2 i : ℝ)) = π r * q.2 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem eq_of_linear_map_lem_51 {n m : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (aux_sym_8900 : aux_sym_9092 (Fin n) →ₗ[ℚ] aux_sym_9092 (Fin m))
    (aux_sym_10769 : V (Fin n) →ₗ[ℝ] V (Fin m)) (hT : ∀ a, aux_sym_10769 (aux_sym_152 a) = aux_sym_152 (aux_sym_8900 a)) (v : V (Fin n)) :
    auxDef_10532 π (aux_sym_10769 v) = aux_sym_8900 (auxDef_10532 π v) := by
  have key : ∀ u ∈ Submodule.span ℝ (Set.range (aux_sym_152 : aux_sym_9092 (Fin n) → V (Fin n))),
      ∀ r : ℝ, auxDef_10532 π (aux_sym_10769 (r • u)) = aux_sym_8900 (auxDef_10532 π (r • u)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨q, rfl⟩ := hu
      intro r
      rw [aux_sym_10769.map_smul, hT, eq_of_linear_map_lem_58, eq_of_linear_map_lem_58, map_smul]
    | zero => intro r; simp
    | add u w _ _ hu hw =>
      intro r
      simp only [smul_add, map_add]
      rw [hu r, hw r]
    | smul s u _ hu =>
      intro r
      rw [smul_smul]
      exact hu (r * s)
  simpa using key v (by rw [submodule_eq_lem_56]; exact Submodule.mem_top) 1

theorem eq_of_linear_map_lem_78 (h_step_43085 : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin G)) (h_step_49390 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, h_step_49390 (aux_sym_152 a) = aux_sym_152 (h_step_43085 a)) (φQ : aux_sym_9092 (Fin g') →ₗ[ℚ] aux_sym_9092 (Fin G)) (h_step_44398 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, h_step_44398 (aux_sym_152 a) = aux_sym_152 (φQ a)) (w : aux_sym_9092 (Fin G)) (x : V (Fin g)) (y : V (Fin g'))
    (h : h_step_49390 x - h_step_44398 y = aux_sym_152 w) : ∃ x₀ y₀, h_step_43085 x₀ - φQ y₀ = w := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  refine ⟨auxDef_10532 π x, auxDef_10532 π y, ?_⟩
  rw [← eq_of_linear_map_lem_51 π h_step_43085 h_step_49390 hψ, ← eq_of_linear_map_lem_51 π φQ h_step_44398 hφ, ← map_sub, h, ← one_smul ℝ (aux_sym_152 w),
    eq_of_linear_map_lem_58, h1, one_smul]

theorem submodule_linear_map_mem_lem (h_step_43085 : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin G)) (h_step_49390 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, h_step_49390 (aux_sym_152 a) = aux_sym_152 (h_step_43085 a)) (φQ : aux_sym_9092 (Fin g') →ₗ[ℚ] aux_sym_9092 (Fin G)) (h_step_44398 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, h_step_44398 (aux_sym_152 a) = aux_sym_152 (φQ a)) (x : V (Fin g)) (y : V (Fin g')) (h : h_step_49390 x = h_step_44398 y) :
    x ∈ Submodule.span ℝ (aux_sym_152 '' ((LinearMap.range φQ).comap h_step_43085 : Set (aux_sym_9092 (Fin g)))) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hU : ∀ b, auxDef_10532 (B.coord b) x ∈ (LinearMap.range φQ).comap h_step_43085 := fun b =>
    Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨auxDef_10532 (B.coord b) y, by
      rw [← eq_of_linear_map_lem_51 _ φQ h_step_44398 hφ, ← h, eq_of_linear_map_lem_51 _ h_step_43085 h_step_49390 hψ]⟩)
  let S := Finset.univ.biUnion fun j => (B.repr (x.1 j)).support ∪ (B.repr (x.2 j)).support
  have key : ∀ t : ℝ, (B.repr t).support ⊆ S → t = ∑ b ∈ S, B b * (B.repr t b : ℝ) := by
    intro t ht
    conv_lhs => rw [← B.linearCombination_repr t, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ ht (fun i a => a • B i) (fun i _ => zero_smul ℚ (B i))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  have hx : x = ∑ b ∈ S, B b • aux_sym_152 (auxDef_10532 (B.coord b) x) := by
    ext j
    · simpa [auxDef_10532, aux_sym_152, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.1 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hb⟩
    · simpa [auxDef_10532, aux_sym_152, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.2 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hb⟩
  rw [hx]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hU b, rfl⟩)

end AuxNs4304.AuxNs98.AuxNs2684
