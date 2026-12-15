import Proofs.ArtinGalois.OptimalSubvarietiesMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1036
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {σ : Type} {a b : ℕ} {F F' : (σ → ℂ) → ℂ}
def MatrixLinearNs2040 (a : ℕ) (F : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ a ∧ ∀ x, eval x P = F x
theorem MatrixLinearNs2040.const (c : ℂ) : MatrixLinearNs2040 a fun _ : σ → ℂ => c := ⟨C c, by simp, fun _ => eval_C _⟩
theorem MatrixLinearNs2040.polynomialRingsDef_42 (i : σ) : MatrixLinearNs2040 1 fun x => x i := ⟨X i, (totalDegree_X _).le, fun _ => eval_X _⟩
theorem MatrixLinearNs2040.mono (h : MatrixLinearNs2040 a F) (e : a ≤ b) : MatrixLinearNs2040 b F := h.imp fun _ c => ⟨c.1.trans e, c.2⟩
theorem MatrixLinearNs2040.mul (h : MatrixLinearNs2040 a F) (h' : MatrixLinearNs2040 b F') : MatrixLinearNs2040 (a + b) fun x => F x * F' x :=
  let ⟨P, p, e⟩ := h
  let ⟨Q, q, e'⟩ := h'
  ⟨P * Q, (totalDegree_mul _ _).trans (Nat.add_le_add p q), fun x => by rw [map_mul, e, e']⟩
theorem MatrixLinearNs2040.core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {H : ι → (σ → ℂ) → ℂ} (h : ∀ i, MatrixLinearNs2040 a (H i)) : MatrixLinearNs2040 a fun x => ∑ i, H i x := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun x => by simp only [map_sum, e]⟩
theorem MatrixLinearNs2040.sum_prod_mem_of_mvpoly_poly_lem {m : ℕ} {H : Fin m → (σ → ℂ) → ℂ} (h : ∀ i, MatrixLinearNs2040 a (H i)) : MatrixLinearNs2040 (m * a) fun x => ∏ i, H i x := by
  choose P p e using h
  exact ⟨∏ i, P i, (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => p i).trans (by simp)),
    fun x => by simp only [map_prod, e]⟩
theorem MatrixLinearNs2040.det_sum_exists_lem {m n : Type} [Fintype m] [Fintype n] {A : (σ → ℂ) → Matrix m n ℂ} (h : ∀ i j, MatrixLinearNs2040 a fun x => A x i j)
    (φ : Matrix m n ℂ →ₗ[ℂ] ℂ) : MatrixLinearNs2040 a fun x => φ (A x) := by
  classical
  have := MatrixLinearNs2040.core_arithmetic_prop_lem_8 fun i => MatrixLinearNs2040.core_arithmetic_prop_lem_8 fun j => (h i j).mul (MatrixLinearNs2040.const (a := 0) (φ (single i j 1)))
  convert this using 2 with x
  conv_lhs => rw [matrix_eq_sum_single (A x)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem mvpoly_poly_iff_of_submodule_lem {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : (σ → ℂ) → V → W) (hf : ∀ x, IsLinearMap ℂ (f x)) (h : ∀ A (φ : W →ₗ[ℂ] ℂ), MatrixLinearNs2040 a fun x => φ (f x A))
    (U : Submodule ℂ V) (μ : ℕ) : ∃ 𝒬 : Set (MvPolynomial σ ℂ), (∀ P ∈ 𝒬, P.totalDegree ≤ (μ + 1) * a) ∧
      ∀ x, (∀ P ∈ 𝒬, eval x P = 0) ↔ Module.finrank ℂ (Submodule.span ℂ (f x '' U)) ≤ μ := by
  have : ∀ p : (Fin (μ + 1) → U) × (W →ₗ[ℂ] Fin (μ + 1) → ℂ),
      MatrixLinearNs2040 ((μ + 1) * a) fun x => (Matrix.of fun i => p.2 (f x (p.1 i))).det := fun p => by
    simp only [det_apply']
    exact MatrixLinearNs2040.core_arithmetic_prop_lem_8 fun s => ((MatrixLinearNs2040.const (a := 0) _).mul (MatrixLinearNs2040.sum_prod_mem_of_mvpoly_poly_lem fun i => h _ (LinearMap.proj i ∘ₗ p.2))).mono (by omega)
  choose P p e using this
  refine ⟨Set.range P, Set.forall_mem_range.2 p, fun x => ?_⟩
  simp only [Set.forall_mem_range, e]
  refine ⟨fun z => by_contra fun c => ?_, fun c p => by_contra fun n => ?_⟩
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt (not_le.1 c))
    choose A a1 a2 using fun k => (Submodule.span_eq (U.map ((hf x).mk' _))).le (v k).2
    obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ fun k => (v k : W)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (core_arithmetic_eq_lem_15176.map' _ (Submodule.ker_subtype _)).fintypeLinearCombination_injective)
    have := z (fun k => ⟨A k, a1 k⟩, L)
    rw [show (Matrix.of fun i => L (f x (A i))) = 1 from Matrix.ext fun i j => by
      have : L (v i) = Pi.single i 1 := by simpa using LinearMap.congr_fun hL (Pi.single i 1)
      rw [of_apply, show f x (A i) = v i from a2 i, this, one_apply, Pi.single_apply]
      simp only [eq_comm], det_one] at this
    exact one_ne_zero this
  · have := (LinearIndependent.of_comp (v := fun k => (⟨f x (p.1 k), Submodule.subset_span ⟨_, (p.1 k).2, rfl⟩⟩ :
      Submodule.span ℂ (f x '' U))) (p.2 ∘ₗ Submodule.subtype _)
      (linearIndependent_rows_of_det_ne_zero n)).fintype_card_le_finrank.trans c
    simp at this
end

def ComplexAnalyticNs60 (ι : Type) (δ : ℕ) (U : Submodule ℂ (AbelianHeightsNs14 (g + r) ℂ)) : Prop := ∃ 𝒬 : Set (MvPolynomial (ι ⊕ EuclideanPlaneR2 (g + r)) ℂ),
  (∀ P ∈ 𝒬, P.totalDegree ≤ δ) ∧ ∀ d, ∀ T ∈ absDef_574 g r, (∀ P ∈ 𝒬, eval (Sum.elim d (matrix_linear_eq_lem_166 T)) P = 0) ↔ matrixLinearDef_1292 T ∈ U

theorem matrix_linear_prop_lem_1892 (l : coreArithmeticDef_1042) (ι : Type) {𝔥 : Lie (g + r)} {y : ArtinGaloisNs1088 (g + r)} (a : ConvexMeasureNs1540 𝔥 y) :
    ComplexAnalyticNs60 ι ((4 * ((g + r) * (g + r)) + 1) * 2) (core_arithmetic_le_lem 𝔥) := by
  let p : (ι ⊕ EuclideanPlaneR2 (g + r) → ℂ) → ArtinGaloisNs1088 (g + r) := fun x => Matrix.of fun i j => x (.inr (i, j))
  have h_eq_hyp_7246 : ∀ i j, MatrixLinearNs2040 1 fun x => matrixDef_792 (p x) i j := by
    rintro i (j | j)
    · exact MatrixLinearNs2040.const ((1 : ArtinGaloisNs1088 (g + r)) i j)
    · simpa [matrixDef_792, p] using (MatrixLinearNs2040.const (a := 0) (-1)).mul (MatrixLinearNs2040.polynomialRingsDef_42 (Sum.inr (i, j) : ι ⊕ EuclideanPlaneR2 (g + r)))
  have h_eq_hyp_798 : ∀ i j, MatrixLinearNs2040 1 fun x => matrixDef_106 (p x) i j := by
    rintro (i | i) j
    · exact MatrixLinearNs2040.polynomialRingsDef_42 (Sum.inr (i, j) : ι ⊕ EuclideanPlaneR2 (g + r))
    · exact MatrixLinearNs2040.const ((1 : ArtinGaloisNs1088 (g + r)) i j)
  have m1 : ∀ (A : AbelianHeightsNs14 (g + r) ℂ) i j, MatrixLinearNs2040 1 fun x => (matrixDef_792 (p x) * A) i j := fun A i j =>
    MatrixLinearNs2040.core_arithmetic_prop_lem_8 fun k => (h_eq_hyp_7246 i k).mul (MatrixLinearNs2040.const (a := 0) _)
  have log_sum_prod_exists_lem : ∀ (A : AbelianHeightsNs14 (g + r) ℂ) i j, MatrixLinearNs2040 1 fun x => (A * matrixDef_106 (p x)) i j := fun A i j =>
    MatrixLinearNs2040.core_arithmetic_prop_lem_8 fun k => (MatrixLinearNs2040.const (a := 0) _).mul (h_eq_hyp_798 k j)
  obtain ⟨𝒬, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_iff_of_submodule_lem (a := 2) (fun x (A : AbelianHeightsNs14 (g + r) ℂ) => matrixDef_792 (p x) * A * matrixDef_106 (p x))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩)
    (fun A => MatrixLinearNs2040.det_sum_exists_lem fun i j => MatrixLinearNs2040.core_arithmetic_prop_lem_8 fun k => (m1 A i k).mul (h_eq_hyp_798 k j)) (core_arithmetic_le_lem 𝔥) (finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) y)
  obtain ⟨h_step_hyp_33918, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := mvpoly_poly_iff_of_submodule_lem (a := 1) (fun x (A : AbelianHeightsNs14 (g + r) ℂ) => (matrixDef_792 (p x) * A, A * matrixDef_106 (p x)))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩) (fun A φ => by
      obtain ⟨P, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := MatrixLinearNs2040.det_sum_exists_lem (m1 A) (φ ∘ₗ LinearMap.inl _ _ _)
      obtain ⟨Q, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := MatrixLinearNs2040.det_sum_exists_lem (log_sum_prod_exists_lem A) (φ ∘ₗ LinearMap.inr _ _ _)
      exact ⟨P + Q, (totalDegree_add _ _).trans (max_le mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516), fun x => by
        rw [map_add, polynomial_rings_eq_lem_4406, polynomial_rings_exists_lem_690]; simp [← map_add]⟩) (core_arithmetic_le_lem 𝔥) (finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) y)
  have abelianHeightsDef_526 : finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) y ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) y ≤ 4 * ((g + r) * (g + r)) :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  refine ⟨𝒬 ∪ h_step_hyp_33918, fun P h => h.elim (fun h => (witt_subspace_eq_lem_336 P h).trans (by omega)) fun h => (matrix_linear_ne_zero_lem_334 P h).trans (by omega), fun d T hT => ?_⟩
  simp only [Set.mem_union, or_imp, forall_and, core_arithmetic_exists_lem_182, core_arithmetic_exists_lem_1208]
  exact (((l.val_fld_678 g r).1 𝔥 y a).1 T hT).symm.trans ⟨fun h => h.2.2, fun h => ⟨hT, a.2.1, h⟩⟩

theorem matrix_linear_mem_lem_2552 {n : ℕ} {T : ℂ → ArtinGaloisNs1088 n} (h : ComplexAnalyticNs154 (artinGaloisDef_934 T)) {𝒞 : Set (ArtinGaloisNs1088 n)} (c : 𝒞.Countable) (h1 : ∀ᶠ t in 𝓝 0, T t ∈ 𝒞) :
    ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht => Matrix.ext fun i j => by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (ball_mem_nhds 0 one_pos))
  refine (N.analytic_exists_lem_6 h (i, j)).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => T 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (Metric.eventually_nhds_iff_ball.2 ⟨ε, e0, fun u hu => ?_⟩) ht
  exact (c.image fun A => A i j).isTotallyDisconnected _ (Set.image_subset_iff.2 fun t ht => ⟨_, (he t ht).1, rfl⟩)
    ((convex_ball _ _).isPreconnected.image _ ((h (i, j)).continuousOn.mono fun t ht => (he t ht).2))
    ⟨u, hu, rfl⟩ ⟨0, mem_ball_self e0, rfl⟩

end OptimalSubvarieties.MatrixLinearNs1036
