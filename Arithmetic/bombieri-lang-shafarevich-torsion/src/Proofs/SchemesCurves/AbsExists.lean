import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.ComplexAnalytic.KAbsNeZero
import Proofs.ArtinGalois.ArtinGaloisNs204ArtinGaloisEq
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry CanonicalHeights CanonicalHeights.P.ArtinGaloisNs204
theorem CanonicalHeights.P.ArtinGaloisNs204.abs_exists_lem {K : Ground} (A : Arithmetic2.AbelianHeights.AbelianVariety K) {k : ArtinGaloisNs220} (l : K ≤ k) (γ : Q ≃ₐ[k] Q) (P : CanonicalHeights.WittSubspaceNs42 A) : galois_mem_lem_4 l γ • up A P = up A P := by
  have e : Spec.map (CommRingCat.ofHom ((galois_mem_lem_4 l γ).1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) = Spec.map (CommRingCat.ofHom (algebraMap K Q)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, SchemesCurvesNs36.schemes_curves_eq_lem_3324]
  exact SchemesCurvesNs36.ArtinGaloisNs1088.ext ((reassoc_of% e) (SchemesCurvesNs36.ArtinGaloisNs1088.artinGaloisDef_16 (A := IsIntegralExistsPred A) (i := RingHom.id K) P))
theorem CanonicalHeights.P.linear_recurrence_le_lem (mvpolyPolySuppDef_10 : CanonicalHeights.IsInjExistsPred36) (polynomial_rings_ne_zero_lem_28 : CanonicalHeights.MatrixStruct44) (core_arithmetic_eq_lem_976 : CanonicalHeights.IsMatrixLinearMemPred22) (convex_measure_eq_lem_4656 : CanonicalHeights.IsMvpolyPolyMemPred14) (ind : CanonicalHeights.ComplexAnalyticStruct) (mon : CanonicalHeights.IsMatrixLinearNeZeroPred52) (can : CanonicalHeights.IsAbelianHeightsEqPred958) : CanonicalHeights.MvpolyPolyAnalyticStruct4 := by
  intro K _ A m c s T _ x τ ρ p ψ h f C i l P
  refine ⟨?_, (mon K A m c s T x τ ρ p ψ h f C i l _).trans_eq (by rw [(can K A m c s).2])⟩
  obtain ⟨F, q⟩ := ind K A m c s T x τ ρ p
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ := q ψ h
  obtain ⟨N, n, -⟩ := l
  obtain rfl : F ψ = f := AddMonoidHom.ext fun P => p.inj (by
    obtain ⟨z, u⟩ := s.emb.base.combinatorics_graph_eq_lem_462 P
    obtain ⟨b, v⟩ := artin_galois_eq_of_matrix_lem s.finrankDef_12.sg.2 (N.mulVec z)
    exact (witt_subspace_eq_lem_336 N n z P b u v).trans (i N n z P b u v).symm)
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, -⟩ := (mvpolyPolySuppDef_10 K A m c).2.2 s.y s.emb.mvpolyPolySuppDef_10
  have x0 : ∀ t, x t ≠ 0 := fun t z => by
    obtain ⟨v, u⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨a, e⟩ := p.val t v u.symm
    exact s.finrankDef_12.sg.abelian_heights_ne_zero_lem_360 (by decide) (by decide) v (e.trans (funext fun j => by simp [z]))
  have d := (core_arithmetic_eq_lem_976 _ _ _ _ _ _ s.finrankDef_12 T x τ ρ p).2.1
  refine polynomial_rings_exists_lem (x0 _) fun γ => ?_
  have := (polynomial_rings_ne_zero_lem_28 _ _ _ s.y (x ∘ F ψ) γ.toRingEquiv (DistribMulAction.toAddEquiv _ (galois_mem_lem_4 s.le γ)) (fun a => ⟨core_arithmetic_le_lem_1694 a, x0 _⟩) y2 core_arithmetic_exists_lem_182 (h_val_hyp_172 (galois_mem_lem_4 s.le γ))).2 (fun a o => by
    obtain ⟨a', e⟩ := s.un.abs_lt_lem_418.combinatorics_graph_eq_lem_462 _ (AddMonoidHom.isOfFinAddOrder (DistribMulAction.toAddEquiv _ (galois_mem_lem_4 s.le γ)).toAddMonoidHom o)
    obtain ⟨a, rfl⟩ := s.un.abs_lt_lem_418.combinatorics_graph_eq_lem_462 a o
    have e' : galois_mem_lem_4 s.le γ • s.π a = s.π a' := e.symm
    show ConvexMeasureNs1122 (x (F ψ (galois_mem_lem_4 s.le γ • s.π a))) (γ.toRingEquiv ∘ x (F ψ (s.π a)))
    rw [e', matrix_linear_ne_zero_lem_334, matrix_linear_ne_zero_lem_334]
    exact log_card_sum_le_lem γ.toRingEquiv (d _) (convex_measure_eq_lem_4656 K A m c s ψ h γ a a' e') (d _)) (up A P)
  change ConvexMeasureNs1122 (x (F ψ (galois_mem_lem_4 s.le γ • up A P))) _ at this
  rw [abs_exists_lem] at this
  exact this
