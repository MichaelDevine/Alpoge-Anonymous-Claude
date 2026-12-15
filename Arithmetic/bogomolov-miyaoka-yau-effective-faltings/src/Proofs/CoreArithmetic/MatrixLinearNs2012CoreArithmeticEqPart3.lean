import Proofs.MatrixLinear.MatrixLinearNs1968ArtinGaloisEventually

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Polynomial WithZero
open scoped Classical LaurentSeries

namespace CoreArithmeticNs354
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem core_arithmetic_eq_lem_20098 {A : Type} [CommRing A] [Algebra K A] (J : L →ₐ[K] A) {n : ℕ} {u : L} {c : Fin n → K}
    {q : Fin n → Fin n → Fin n → K} {w : Fin n → L} (h : SchemesCurvesNs554 u c q w) : SchemesCurvesNs554 (J u) c q fun i => J (w i) :=
  fun i => by simpa only [map_add, map_mul, map_sum, map_smul, AlgHom.commutes] using congrArg J (h i)

theorem submodule_matrix_sum_mem_lem {u : L} {G : Finset L} (c : L → K[X]) :
    ∑ g ∈ G, aeval u (c g) * g ∈ gen (⊤ : Subring K) ((insert u G : Finset L) : Set L) := by
  refine Subring.sum_mem _ fun g hg => Subring.mul_mem _ ?_ (witt_subspace_mem_lem_370 (by simp [hg]))
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (core_arithmetic_iff_lem_466 trivial) (Subring.pow_mem _ (witt_subspace_mem_lem_370 (by simp)) _)

theorem combinatorics_graph_eq_lem_1180 [IsAlgClosed K] [CoreArithmeticNs2252 K L] {x : CoreArithmeticNs226 K L} {u z : L} (hu : x.nat_deg_exists_lem u = 1) (hz : x.1 z ≤ 1) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), z ∈ Set.range w ∧ (∀ i, x.1 (w i) ≤ 1) ∧
      SchemesCurvesNs554 u (fun i => x.ev (w i)) q w := by
  have u0 : u ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at hu
  have matrixMatrixDef_198 : x.1 u = exp (-1) := by rw [x.sum_eq_zero_lem_206 u0, hu]
  have u1 : x.1 u ≤ 1 := ((x.val_lt_lem_2 u0).1 (by omega)).le
  obtain ⟨G, hG⟩ := sum_mem_of_separable_lem_2 (artin_galois_exists_lem_162 x hu) (separable_ne_zero_lem x hu)
  obtain ⟨g1, g2⟩ := hG x u1
  refine (MatrixLinearNs1968.mvpolyPolyDef_368 (x := x) (R := ⊤) (O := x.1.integer) u0
    (fun y hy => ⟨hy, trivial⟩) (fun y hy => ?_) (insert u G) (ideal_eventually_lem.2 ⟨fun a _ => abs_le_lem_1042 x a, fun y hy => ?_⟩)
    (fun y hy => ?_) {z} (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hz)).imp
      fun n ⟨w, q, a, b, _, c⟩ => ⟨w, q, a (by simp), b, c⟩
  · have e : x.1 (convexMeasureDef_242 x y) < 1 := x.schemes_curves_le_lem_178 hy
    change x.1 (convexMeasureDef_242 x y / u) ≤ 1
    rcases eq_or_ne (convexMeasureDef_242 x y) 0 with e0 | e0
    · simp [e0]
    · have := (x.val_lt_lem_2 e0).2 e
      rw [map_div₀, matrixMatrixDef_198, x.sum_eq_zero_lem_206 e0, ← exp_sub, ← exp_zero, exp_le_exp]
      omega
  · rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [u1, g1 y hy]
  · obtain ⟨c, c', a, b⟩ := g2 y hy
    refine ⟨_, submodule_matrix_sum_mem_lem c', fun e => by simp [e] at a, ?_, ?_⟩
    · change x.1 _ ≤ 1
      rw [map_inv₀, a, inv_one]
    · rw [mul_comm, b]; exact submodule_matrix_sum_mem_lem c

end CoreArithmeticNs354

theorem core_arithmetic_eq_lem_16810 (h : WittSubspaceStruct192) : MatrixLinearNs2012.IsDiffOnDiffMatrixEventuallyPred := by
  intro K L _ _ _ _ _ _ x u J matrix_eq_zero_lem_168 z
  obtain ⟨e1, e2⟩ := h.val_fld_4066 K L x u
  have hu := e1.2 ⟨J, matrix_eq_zero_lem_168⟩
  have e := e2 J matrix_eq_zero_lem_168
  have hz : x.1 (z * u ^ log (x.1 z)) ≤ exp 0 := ((e _).1 0).2 fun l hl => by
    rw [← sub_add_cancel l (log (x.1 z)), (e z).2.2]
    exact ((e z).1 (log (x.1 z))).1 (le_exp_of_log_le le_rfl) _ (by omega)
  obtain ⟨n, w, q, ⟨i, hi⟩, b, c⟩ := CoreArithmeticNs354.combinatorics_graph_eq_lem_1180 hu hz
  have c' := CoreArithmeticNs354.core_arithmetic_eq_lem_20098 J c
  rw [matrix_eq_zero_lem_168.1] at c'
  obtain ⟨s, s1, s2⟩ : ∃ s : Finset K, (∀ i, x.ev (w i) ∈ s) ∧ ∀ i a a', q i a a' ∈ s :=
    ⟨Finset.univ.image (fun i => x.ev (w i)) ∪ Finset.univ.image fun p : Fin n × Fin n × Fin n => q p.1 p.2.1 p.2.2,
      fun i => Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩),
      fun i a a' => Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, a, a'), Finset.mem_univ _, rfl⟩)⟩
  have m := (h.val_fld_2702 K n 1 1 _ q _ one_pos c' fun i l hl => ((e (w i)).1 0).1 (b i) l (by omega)).1
    (Subfield.closure (s : Set K)).toSubring (by simp)
    (fun i => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s1 i))
    (fun i a a' => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s2 i a a')) i
  refine ⟨s, fun l => ?_⟩
  rw [← (e z).2.2 (log (x.1 z)), ← hi]
  rcases eq_or_ne (l + log (x.1 z)) 0 with convexMeasureDef_642 | convexMeasureDef_642
  · have := (e (w i)).2.1 0 (b i)
    rw [neg_zero, zpow_zero, mul_one] at this
    rw [convexMeasureDef_642, this]
    exact Subfield.subset_closure (s1 i)
  · exact m _ convexMeasureDef_642

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
