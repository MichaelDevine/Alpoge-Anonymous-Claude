import Proofs.IntermediateField.IntermediateFieldMvpolyPoly143

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_3964
open Matrix Complex aux_sym_9078 Filter Topology Metric MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {σ : Type} {a b : ℕ} {F F' : (σ → ℂ) → ℂ}
def aux_sym_7951 (a : ℕ) (F : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ a ∧ ∀ x, eval x P = F x
theorem aux_sym_7951.const (c : ℂ) : aux_sym_7951 a fun _ : σ → ℂ => c := ⟨C c, by simp, fun _ => eval_C _⟩
theorem aux_sym_7951.aux_sym_353 (i : σ) : aux_sym_7951 1 fun x => x i := ⟨X i, (totalDegree_X _).le, fun _ => eval_X _⟩
theorem aux_sym_7951.mono (h : aux_sym_7951 a F) (e : a ≤ b) : aux_sym_7951 b F := h.imp fun _ c => ⟨c.1.trans e, c.2⟩
theorem aux_sym_7951.mul (h : aux_sym_7951 a F) (h' : aux_sym_7951 b F') : aux_sym_7951 (a + b) fun x => F x * F' x :=
  let ⟨P, p, e⟩ := h
  let ⟨Q, q, e'⟩ := h'
  ⟨P * Q, (totalDegree_mul _ _).trans (Nat.add_le_add p q), fun x => by rw [map_mul, e, e']⟩
theorem aux_sym_7951.aux_sym_39 {ι : Type} [Fintype ι] {H : ι → (σ → ℂ) → ℂ} (h : ∀ i, aux_sym_7951 a (H i)) : aux_sym_7951 a fun x => ∑ i, H i x := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun x => by simp only [map_sum, e]⟩
theorem aux_sym_7951.aux_decl_100 {m : ℕ} {H : Fin m → (σ → ℂ) → ℂ} (h : ∀ i, aux_sym_7951 a (H i)) : aux_sym_7951 (m * a) fun x => ∏ i, H i x := by
  choose P p e using h
  exact ⟨∏ i, P i, (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => p i).trans (by simp)),
    fun x => by simp only [map_prod, e]⟩
theorem aux_sym_7951.aux_decl_343 {m n : Type} [Fintype m] [Fintype n] {A : (σ → ℂ) → Matrix m n ℂ} (h : ∀ i j, aux_sym_7951 a fun x => A x i j)
    (φ : Matrix m n ℂ →ₗ[ℂ] ℂ) : aux_sym_7951 a fun x => φ (A x) := by
  classical
  have := aux_sym_7951.aux_sym_39 fun i => aux_sym_7951.aux_sym_39 fun j => (h i j).mul (aux_sym_7951.const (a := 0) (φ (single i j 1)))
  convert this using 2 with x
  conv_lhs => rw [matrix_eq_sum_single (A x)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem mvpoly_finrank_iff_of_linear_map_lem {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : (σ → ℂ) → V → W) (hf : ∀ x, IsLinearMap ℂ (f x)) (h : ∀ A (φ : W →ₗ[ℂ] ℂ), aux_sym_7951 a fun x => φ (f x A))
    (U : Submodule ℂ V) (μ : ℕ) : ∃ 𝒬 : Set (MvPolynomial σ ℂ), (∀ P ∈ 𝒬, P.totalDegree ≤ (μ + 1) * a) ∧
      ∀ x, (∀ P ∈ 𝒬, eval x P = 0) ↔ Module.finrank ℂ (Submodule.span ℂ (f x '' U)) ≤ μ := by
  have : ∀ p : (Fin (μ + 1) → U) × (W →ₗ[ℂ] Fin (μ + 1) → ℂ),
      aux_sym_7951 ((μ + 1) * a) fun x => (Matrix.of fun i => p.2 (f x (p.1 i))).det := fun p => by
    simp only [det_apply']
    exact aux_sym_7951.aux_sym_39 fun s => ((aux_sym_7951.const (a := 0) _).mul (aux_sym_7951.aux_decl_100 fun i => h _ (LinearMap.proj i ∘ₗ p.2))).mono (by omega)
  choose P p e using this
  refine ⟨Set.range P, Set.forall_mem_range.2 p, fun x => ?_⟩
  simp only [Set.forall_mem_range, e]
  refine ⟨fun z => by_contra fun c => ?_, fun c p => by_contra fun n => ?_⟩
  · obtain ⟨v, aux_sym_6589⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt (not_le.1 c))
    choose A a1 a2 using fun k => (Submodule.span_eq (U.map ((hf x).mk' _))).le (v k).2
    obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ fun k => (v k : W)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (aux_sym_6589.map' _ (Submodule.ker_subtype _)).fintypeLinearCombination_injective)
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

def AuxNs2290 (ι : Type) (δ : ℕ) (U : Submodule ℂ (AuxNs196 (g + r) ℂ)) : Prop := ∃ 𝒬 : Set (MvPolynomial (ι ⊕ AuxNs119 (g + r)) ℂ),
  (∀ P ∈ 𝒬, P.totalDegree ≤ δ) ∧ ∀ d, ∀ T ∈ aux_sym_10858 g r, (∀ P ∈ 𝒬, eval (Sum.elim d (aux_sym_261 T)) P = 0) ↔ aux_sym_8744 T ∈ U

theorem aux_lem_24928 (l : aux_sym_3875) (ι : Type) {𝔥 : Lie (g + r)} {y : aux_sym_3628 (g + r)} (a : aux_sym_7570 𝔥 y) :
    AuxNs2290 ι ((4 * ((g + r) * (g + r)) + 1) * 2) (aux_sym_13 𝔥) := by
  let p : (ι ⊕ AuxNs119 (g + r) → ℂ) → aux_sym_3628 (g + r) := fun x => Matrix.of fun i j => x (.inr (i, j))
  have h_step_41564 : ∀ i j, aux_sym_7951 1 fun x => aux_sym_9036 (p x) i j := by
    rintro i (j | j)
    · exact aux_sym_7951.const ((1 : aux_sym_3628 (g + r)) i j)
    · simpa [aux_sym_9036, p] using (aux_sym_7951.const (a := 0) (-1)).mul (aux_sym_7951.aux_sym_353 (Sum.inr (i, j) : ι ⊕ AuxNs119 (g + r)))
  have h_step_4755 : ∀ i j, aux_sym_7951 1 fun x => aux_sym_1179 (p x) i j := by
    rintro (i | i) j
    · exact aux_sym_7951.aux_sym_353 (Sum.inr (i, j) : ι ⊕ AuxNs119 (g + r))
    · exact aux_sym_7951.const ((1 : aux_sym_3628 (g + r)) i j)
  have m1 : ∀ (A : AuxNs196 (g + r) ℂ) i j, aux_sym_7951 1 fun x => (aux_sym_9036 (p x) * A) i j := fun A i j =>
    aux_sym_7951.aux_sym_39 fun k => (h_step_41564 i k).mul (aux_sym_7951.const (a := 0) _)
  have aux_sym_1112 : ∀ (A : AuxNs196 (g + r) ℂ) i j, aux_sym_7951 1 fun x => (A * aux_sym_1179 (p x)) i j := fun A i j =>
    aux_sym_7951.aux_sym_39 fun k => (aux_sym_7951.const (a := 0) _).mul (h_step_4755 k j)
  obtain ⟨𝒬, aux_sym_1323, aux_sym_1492⟩ := mvpoly_finrank_iff_of_linear_map_lem (a := 2) (fun x (A : AuxNs196 (g + r) ℂ) => aux_sym_9036 (p x) * A * aux_sym_1179 (p x))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩)
    (fun A => aux_sym_7951.aux_decl_343 fun i j => aux_sym_7951.aux_sym_39 fun k => (m1 A i k).mul (h_step_4755 k j)) (aux_sym_13 𝔥) (aux_sym_5170 (aux_sym_13 𝔥) y)
  obtain ⟨h_step_29881, aux_sym_4257, aux_sym_9620⟩ := mvpoly_finrank_iff_of_linear_map_lem (a := 1) (fun x (A : AuxNs196 (g + r) ℂ) => (aux_sym_9036 (p x) * A, A * aux_sym_1179 (p x)))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩) (fun A φ => by
      obtain ⟨P, aux_sym_8407, aux_sym_6691⟩ := aux_sym_7951.aux_decl_343 (m1 A) (φ ∘ₗ LinearMap.inl _ _ _)
      obtain ⟨Q, aux_sym_5404, aux_sym_9087⟩ := aux_sym_7951.aux_decl_343 (aux_sym_1112 A) (φ ∘ₗ LinearMap.inr _ _ _)
      exact ⟨P + Q, (totalDegree_add _ _).trans (max_le aux_sym_8407 aux_sym_5404), fun x => by
        rw [map_add, aux_sym_6691, aux_sym_9087]; simp [← map_add]⟩) (aux_sym_13 𝔥) (aux_sym_10299 (aux_sym_13 𝔥) y)
  have aux_sym_6612 : aux_sym_5170 (aux_sym_13 𝔥) y ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : aux_sym_10299 (aux_sym_13 𝔥) y ≤ 4 * ((g + r) * (g + r)) :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  refine ⟨𝒬 ∪ h_step_29881, fun P h => h.elim (fun h => (aux_sym_1323 P h).trans (by omega)) fun h => (aux_sym_4257 P h).trans (by omega), fun d T hT => ?_⟩
  simp only [Set.mem_union, or_imp, forall_and, aux_sym_1492, aux_sym_9620]
  exact (((l.fld_315 g r).1 𝔥 y a).1 T hT).symm.trans ⟨fun h => h.2.2, fun h => ⟨hT, a.2.1, h⟩⟩

theorem complex_dist_eq_of_eventually_lem {n : ℕ} {T : ℂ → aux_sym_3628 n} (h : aux_sym_8435 (aux_sym_6188 T)) {𝒞 : Set (aux_sym_3628 n)} (c : 𝒞.Countable) (h1 : ∀ᶠ t in 𝓝 0, T t ∈ 𝒞) :
    ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht => Matrix.ext fun i j => by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (ball_mem_nhds 0 one_pos))
  refine (N.complex_lem_354 h (i, j)).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => T 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (Metric.eventually_nhds_iff_ball.2 ⟨ε, e0, fun u hu => ?_⟩) ht
  exact (c.image fun A => A i j).isTotallyDisconnected _ (Set.image_subset_iff.2 fun t ht => ⟨_, (he t ht).1, rfl⟩)
    ((convex_ball _ _).isPreconnected.image _ ((h (i, j)).continuousOn.mono fun t ht => (he t ht).2))
    ⟨u, hu, rfl⟩ ⟨0, mem_ball_self e0, rfl⟩

end aux_sym_2832.aux_sym_3964
