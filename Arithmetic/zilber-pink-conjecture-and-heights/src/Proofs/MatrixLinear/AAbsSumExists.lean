import Proofs.TensorLiouville.AExpEventually10

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]
variable [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ}
  {e : Fin r → G} {W : ℤ → Submodule ℝ G}

omit [FiniteDimensional ℝ G] in
theorem SchemesCurvesNs156.abs_sum_exists_lem_26 (C : SchemesCurvesNs156 κ θ) (i : Fin r) : θ (complexAnalyticDef_2 e (θ ∘ e) i) = -complexAnalyticDef_2 e (θ ∘ e) i := by
  rw [complexAnalyticDef_2, map_smul, C.lie, Function.comp_apply, C.sq, ← lie_skew, smul_neg]

theorem Or.matrix_linear_exists_lem (C : SchemesCurvesNs156 κ θ) (O : Or θ y e) (wt : ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 →
    (∀ i, ⁅complexAnalyticDef_2 e (θ ∘ e) i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k) : MatrixLinearNs718 e (θ ∘ e) :=
  ⟨O.complexAnalyticDef_42, fun i j => (C.lie _ _).symm.trans (by rw [O.complexAnalyticDef_42, map_zero]), O.coreArithmeticDef_570, O.he,
    fun i => C.matrix_linear_eq_lem_7938 (C.abs_sum_exists_lem_26 i) (O.he i), fun i => C.matrix_eq_lem_1490 (C.abs_sum_exists_lem_26 i), wt⟩

omit [FiniteDimensional ℝ G] in
theorem Or.matrix_linear_mem_lem_1588 (O : Or θ y e) (s : Finset (Fin r)) (j : Fin r) :
    ⁅MatrixLinearNs718.submoduleAbsDef e (θ ∘ e) s, e j⁆ = (if j ∈ s then (2 : ℝ) else 0) • e j := by
  simpa using MatrixLinearNs718.sum_mem_lem_1058 (fun i => O.matrix_linear_ne_zero_lem_6 i j) s

theorem Or.det_eq_lem_342 (P : MatrixLinearNs2362 κ θ y p) (O : Or θ y e) (F : MatrixLinearNs718 e (θ ∘ e)) (s : Finset (Fin r)) :
    CoreArithmeticNs1322 θ y (∑ i ∈ s, e i) (MatrixLinearNs718.submoduleAbsDef e (θ ∘ e) s) := by
  have n : θ (MatrixLinearNs718.submoduleAbsDef e (θ ∘ e) s) = -MatrixLinearNs718.submoduleAbsDef e (θ ∘ e) s := by simp [MatrixLinearNs718.submoduleAbsDef, P.abs_sum_exists_lem_26]
  refine ⟨by simpa [-map_sum, MatrixLinearNs718.submoduleAbsDef] using (O.tensorLiouvilleDef_8 s 1 1).symm, ?_, ?_, fun c x h k => F.matrix_linear_mem_of_mvpoly_poly_lem_134 h k⟩
  · rw [lie_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j h => by rw [O.matrix_linear_mem_lem_1588, if_pos h]
  · have : y - (∑ i ∈ s, e i + θ (∑ i ∈ s, e i)) = y - ∑ j, (e j + θ (e j)) + ∑ j ∈ sᶜ, (e j + θ (e j)) := by
      rw [← Finset.sum_add_sum_compl s, map_sum, Finset.sum_add_distrib (s := s)]
      abel
    rw [this, lie_add, MatrixLinearNs718.sum_mem_lem_1058 (m := 0) (by simpa [-lie_sub] using O.tensorLiouvilleDef_12 P), lie_sum, Finset.sum_eq_zero (s := sᶜ)
      fun j h => by rw [lie_add, P.matrix_linear_eq_lem_7938 n (O.matrix_linear_mem_lem_1588 s j), O.matrix_linear_mem_lem_1588, if_neg (Finset.mem_compl.1 h)]; simp]
    simp

theorem CoreArithmeticNs1322.convexMeasureDef_696 {E w : G} (P : MatrixLinearNs2362 κ θ y p) (T : CoreArithmeticNs1322 θ y E w) {a b c : G} (ha : a ∈ ev w 2) (hb : b ∈ ev w 2)
    (hc : c ∈ ev w 2) (x : G) : ⁅a, ⁅b, ⁅c, x⁆⁆⁆ = 0 :=
  polynomial_rings_frequently_of_mvpoly_poly_lem (S := ⊤) (P := LinearMap.ker (ad a * ad b * ad c)) (P.matrix_eq_lem_1490 (T.mvpoly_poly_eq_lem_14 P)) (fun _ _ => trivial) (fun m x _ n h =>
    T.matrix_linear_mem_of_mvpoly_poly_lem_134 _ _ (lt_abs.2 (.inl (by linarith [(abs_le.1 (le_of_not_gt fun k => n (T.matrix_linear_mem_of_mvpoly_poly_lem_134 m x k h))).1])))
      (matrix_linear_eq_zero_lem_378 (submodule_matrix_mem_lem_30.1 ha) (matrix_linear_eq_zero_lem_378 (submodule_matrix_mem_lem_30.1 hb) (matrix_linear_eq_zero_lem_378 (submodule_matrix_mem_lem_30.1 hc) h)))) mem_top

theorem MatrixLinearNs718.zmod_exists_lem_60 {f : Fin r → G} (F : MatrixLinearNs718 e f) (s : Finset (Fin r)) {P : Submodule ℝ G}
    (h : ∀ (c : ℝ) (x : G), c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅MatrixLinearNs718.submoduleAbsDef e f s, x⁆ = c • x → x ∈ P) : ⊤ ≤ P :=
  F.propIndicator (fun _ _ _ => trivial) fun m x _ n b => h _ x (by
    rcases combinatoricsGraphDef (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, witt_subspace_eq_lem_3180, -⟩
    · simp [z]
    · rw [witt_subspace_eq_lem_3180]
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> split_ifs <;> norm_num) (MatrixLinearNs718.sum_mem_lem_1058 b s)

theorem matrix_linear_prop_lem_716 (C : SchemesCurvesNs156 κ θ) (F : CoreArithmeticNs2402 W) (D : Dual κ W) {H : G} {ψ : ℤ → ℝ} (h : ∀ b, ∀ x ∈ matrixLinearDef_1292 W θ b, ⁅H, x⁆ = ψ b • x)
    (b : ℤ) : MatrixLinearNs1204 H (W b) := by
  obtain ⟨H', a1, a2, -⟩ := ArtinGaloisStruct218 C F D
  refine fun _ m => polynomial_rings_frequently_of_mvpoly_poly_lem (P := (W b).comap (ad H)) (F.matrix_eq_lem_1490 a2) (F.artin_galois_eq_lem_4852 (F.polynomial_rings_lt_lem_158 a2 (lie_self _)) b) (fun c x m n k => ?_) m
  obtain ⟨c, rfl, -⟩ := F.deg_ne_lem a2 n k
  exact (congrArg (· ∈ W b) (h c x (matrix_linear_eq_zero_of_det_lem_6 C F a2 a1 k))).mpr (smul_mem _ _ m)

theorem matrix_exists_lem_156 (P : MatrixLinearNs2362 κ θ y p) (F : CoreArithmeticNs2402 W) (D : Dual κ W) (v : G) : ∃ s ∈ W 0, ⁅y, v - s⁆ = 0 := by
  have : ⊤ ≤ W 0 ⊔ LinearMap.ker (ad y) := (convex_measure_eq_lem_4392 P.toSchemesCurvesNs156 F D).ge.trans (iSup_le fun b x h => by
    rcases le_total 0 b with k | k
    · exact mem_sup_left (F.anti k h.1)
    · exact mem_sup.2 ⟨-θ x, neg_mem (F.anti (neg_nonneg.2 k) h.2), x + θ x,
        P.cen _ (by rw [map_add, P.sq, add_comm]), by abel⟩)
  obtain ⟨s, a, t, b, rfl⟩ := mem_sup.1 (this (mem_top (x := v)))
  exact ⟨s, a, by rwa [add_sub_cancel_left]⟩

theorem rel (C : SchemesCurvesNs156 κ θ) {S : Submodule ℝ G} (st : ∀ x ∈ S, θ x ∈ S) : ∃ q : G →ₗ[ℝ] G, (∀ x, q x = 0 ↔ x ∈ S) ∧
    ∀ θ, SchemesCurvesNs156 κ θ → (∀ x ∈ S, θ x ∈ S) → ∀ x, q (θ x) = θ (q x) ∧ CoreArithmeticNs2378 κ θ (q x) (q x) ≤ CoreArithmeticNs2378 κ θ x x := by
  let T := ⨅ u ∈ S, LinearMap.ker (κ u)
  have matrix_linear_ne_zero_lem_350 : ∀ x, x ∈ T ↔ ∀ u ∈ S, κ u x = 0 := by simp [T]
  have h : IsCompl T S := ⟨disjoint_def.2 fun x a b => C.core_arithmetic_eq_zero_lem_608 (by rw [SchemesCurvesNs156.ideal_eq_lem_78, ← C.iso, (matrix_linear_ne_zero_lem_350 x).1 a _ (st x b), neg_zero]),
    codisjoint_iff_le_sup.2 fun x _ => by
      obtain ⟨r, a, b⟩ := C.proj S x
      refine mem_sup.2 ⟨x - r, (matrix_linear_ne_zero_lem_350 _).2 fun u m => ?_, r, a, by abel⟩
      have := b _ (st u m)
      rwa [SchemesCurvesNs156.ideal_eq_lem_78, C.iso, C.sq, neg_eq_zero] at this⟩
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ q : G →ₗ[ℝ] G, (∀ x ∈ T, q x = x) ∧ ∀ x ∈ S, q x = 0 :=
    ⟨LinearMap.ofIsCompl h T.subtype 0, fun x a => LinearMap.ofIsCompl_apply_left h ⟨x, a⟩,
      fun x a => LinearMap.ofIsCompl_apply_right h ⟨x, a⟩⟩
  refine ⟨q, fun x => ⟨fun z => ?_, core_arithmetic_exists_lem_182 x⟩, fun θ C st x => ?_⟩ <;>
    obtain ⟨t, a, s, b, rfl⟩ := mem_sup.1 (h.sup_eq_top.ge (mem_top (x := x)))
  · rw [map_add, witt_subspace_eq_lem_336 t a, core_arithmetic_exists_lem_182 s b, add_zero] at z
    rwa [z, zero_add]
  · have a' := (matrix_linear_ne_zero_lem_350 (θ t)).2 fun u m => by rw [← C.iso]; exact (matrix_linear_ne_zero_lem_350 t).1 a _ (st u m)
    have o : CoreArithmeticNs2378 κ θ s t = 0 := neg_eq_zero.2 ((matrix_linear_ne_zero_lem_350 _).1 a' s b)
    simp [witt_subspace_eq_lem_336 t a, core_arithmetic_exists_lem_182 s b, witt_subspace_eq_lem_336 _ a', core_arithmetic_exists_lem_182 _ (st s b), C.matrix_linear_eq_lem_10102 t s, o, C.complex_analytic_le_lem_20]

theorem core_arithmetic_le_lem_808 (C : SchemesCurvesNs156 κ θ) (F : CoreArithmeticNs2402 W) (D : Dual κ W) (fix : θ y = y) {q : G →ₗ[ℝ] G} (witt_subspace_eq_lem_336 : ∀ x, q (θ x) = θ (q x))
    (core_arithmetic_exists_lem_182 : ∀ b, ∀ x ∈ W b, q x ∈ W b) (matrix_linear_ne_zero_lem_334 : q y ∈ W 0) {ι : Type} {s : Finset ι} {b : ι → ℤ} {v : ι → G}
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ matrixLinearDef_1292 W θ (b i)) (e : y = ∑ i ∈ s, v i) {i : ι} (m : i ∈ s) (n : b i ≠ 0)
    (u : ∀ j ∈ s, j ≠ i → b j ≠ b i) : q (v i) = 0 := by
  have g : ∀ i, q (v i) ∈ matrixLinearDef_1292 W θ (b i) := fun i => ⟨core_arithmetic_exists_lem_182 _ _ (core_arithmetic_eq_lem_15176 i).1, mem_comap.2 (witt_subspace_eq_lem_336 _ ▸ core_arithmetic_exists_lem_182 _ _ (core_arithmetic_eq_lem_15176 i).2)⟩
  have k := matrix_linear_eq_zero_lem_68 C F D (g i) (c := 0) ⟨matrix_linear_ne_zero_lem_334, mem_comap.2 (by rwa [← witt_subspace_eq_lem_336, fix])⟩ n.symm
  rw [e, map_sum, map_sum, Finset.sum_eq_single_of_mem i m fun j a c => matrix_linear_eq_zero_lem_68 C F D (g i) (g j) (u j a c)] at k
  exact C.core_arithmetic_eq_zero_lem_608 k

end PureShimura.N.A
