import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
set_option autoImplicit false

theorem CanonicalHeights.P.matrix_linear_eq_of_ideal_lem (mvpolyPolySuppDef_10 : CanonicalHeights.IsInjExistsPred36) (core_arithmetic_eq_lem_14012 : CanonicalHeights.IsAbsExistsPred30) : CanonicalHeights.IsAbelianHeightsEqPred958 := by
  intro K _ A m c s
  obtain ⟨H, ϑ, t1, -, t2, matrix_linear_le_lem_2088, -⟩ := s.emb.mvpolyPolyDef_720
  have q := (core_arithmetic_eq_lem_14012 _ _ s.e s.Λ s.u s.emb.base (Fin m) H s.y ⟨ϑ, t1, t2, matrix_linear_le_lem_2088⟩).1
  have e : ∀ P, CanonicalHeights.ht (s.y (CanonicalHeights.up A P)) = c.height_2 P := ((mvpolyPolySuppDef_10 K A m c).2.2 s.y s.emb.mvpolyPolySuppDef_10).2.2.2.1
  have e1 : ∀ P, (fun n : ℕ => c.height_2 (n • P) / (n : ℝ) ^ 2) = fun n : ℕ => (CanonicalHeights.ht ∘ s.y) (n • CanonicalHeights.up A P) / (n : ℝ) ^ 2 := fun P => funext fun n =>
    congrArg (· / (n : ℝ) ^ 2) ((e _).symm.trans (congrArg (CanonicalHeights.ht ∘ s.y) (map_nsmul (CanonicalHeights.up A) n P)))
  have e2 : ∀ P, CanonicalHeights.coeff_sum_mem_lem_80 c.height_2 P = CanonicalHeights.coeff_sum_mem_lem_80 (CanonicalHeights.ht ∘ s.y) (CanonicalHeights.up A P) := fun P => congrArg (Filter.limUnder Filter.atTop) (e1 P)
  refine ⟨⟨fun a => ?_, fun a => (q.2.1 _).trans_eq (e2 a).symm, fun a b => ?_⟩, e2⟩
  · rw [e1, e2]
    exact q.1 _
  · rw [e2, e2, e2, e2, map_add, map_sub]
    exact q.2.2 _ _
