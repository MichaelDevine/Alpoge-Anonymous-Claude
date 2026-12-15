import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.CoreArithmetic.CoreArithmeticNs146MatrixLinearIff
set_option autoImplicit false

open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix CanonicalHeights CanonicalHeights.P.CoreArithmeticNs146 in
theorem CanonicalHeights.P.propIndicator (core_arithmetic_eq_lem_3772 : CanonicalHeights.IsMatrixExistsPred140) (alg : CanonicalHeights.ArtinGaloisStruct436) (complex_analytic_eq_lem_166 : CanonicalHeights.IsMatrixLinearExistsPred392) (schemes_curves_eq_lem_254 : CanonicalHeights.IsMatrixExistsPred226) : CanonicalHeights.ComplexAnalyticStruct := by
  intro K _ A m c s T _ x τ ρ matrix_linear_nonempty_lem_12
  have B := s.emb.base
  have sg := s.emb.tr.sg
  have h_eq_hyp_4306 := s.finrankDef_12.sg
  have hπ : ∀ a, (convex_measure_exists_lem_240 s.X.Ω (linear_recurrence_eq_of_computable_lem a), s.π a) ∈ s.u := fun a => (s.emb.matrixLinearDef_1292.2 _ _).2 (s.matrix_linear_eq_lem_6810 a).symm
  have hΛ : ∀ a, convex_measure_exists_lem_240 s.X.Ω a ∈ s.Λ → a ∈ CoreArithmeticNs1946 A.dim := fun a h => s.emb.tr.ker.1 ((s.emb.matrixLinearDef_1292.1 a).1 h)
  obtain ⟨H, ϑ, t0, -, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := s.emb.mvpolyPolyDef_720
  obtain ⟨P', hP'⟩ := mvpoly_poly_coeff_ne_zero_lem h_eq_hyp_4306
  have artin_galois_eq_of_matrix_lem : ∀ z, ∃ b, convex_measure_exists_lem_240 s.W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have ex : ∀ ψ : MatrixLinearNs2280 A.dim (8 * A.dim), ∃ F : CoreArithmeticNs1034 A →+ T, ψ ∈ s.Hom → CanonicalHeights.CoreArithmeticNs146 s ρ ψ F ∧ MatrixLinearNs2330 s.y (x ∘ F) := fun ψ => by
    by_cases h : ψ ∈ s.Hom
    · obtain ⟨N, hN⟩ := h.1
      obtain ⟨F, a, b⟩ := matrix_linear_prop_of_matrix_lem core_arithmetic_eq_lem_3772 alg complex_analytic_eq_lem_166 B sg h_eq_hyp_4306 matrix_linear_nonempty_lem_12 hπ hΛ t0 t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 hN h.2
      exact ⟨F, fun _ => ⟨fun N' hN' z p v w e => a z p v w (e.trans (cont_eq_zero_lem sg (fun r => (hN' r).symm.trans (hN r)) z)), b⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose F hF using ex
  refine ⟨F, fun ψ h => ?_⟩
  obtain ⟨N, hN⟩ := h.1
  have u := (hF ψ h).1 N hN
  refine ⟨(hF ψ h).1, (hF ψ h).2, fun a => matrix_linear_nonempty_lem_12.inj ((u _ _ _ (hπ a) (hN a)).trans (matrix_linear_nonempty_lem_12.tor _).symm), fun k => inj B sg h_eq_hyp_4306 hπ hΛ hN k u,
    fun ψ' h' => AddMonoidHom.ext fun p => matrix_linear_nonempty_lem_12.inj ?_, fun f a supp_coeff_eq_lem_2 ha hf p => matrix_linear_nonempty_lem_12.inj ?_⟩
  · obtain ⟨N', hN'⟩ := h'.1
    have e : ∀ a, convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem ((ψ - ψ') a)) = (N - N') *ᵥ convex_measure_exists_lem_240 s.X.Ω (linear_recurrence_eq_of_computable_lem a) := fun a => by
      rw [sub_mulVec, ← hN, ← hN', hP', hP', hP', ← map_sub]
      exact congrArg P' ((matrix_linear_iff_lem_120 _).map_sub _ _)
    obtain ⟨z, w⟩ := B.combinatorics_graph_eq_lem_462 p
    obtain ⟨b, hb⟩ := artin_galois_eq_of_matrix_lem (N *ᵥ z)
    obtain ⟨b', hb'⟩ := artin_galois_eq_of_matrix_lem (N' *ᵥ z)
    rw [AddMonoidHom.sub_apply, map_sub, u z p b w hb, (hF ψ' h').1 N' hN' z p b' w hb',
      (hF _ ⟨⟨_, e⟩, fun a k => sub_mem (h.2 a k) (h'.2 a k)⟩).1 _ e z p (b - b') w (by rw [sub_mulVec, ← hb, ← hb', hP', hP', hP', map_sub]),
      QuotientAddGroup.mk_sub]
  · obtain ⟨M, hM⟩ := (schemes_curves_eq_lem_254 K A m c s f supp_coeff_eq_lem_2).2.2.2
    have e := IsCoreArithmeticEqPred2 B sg hπ hΛ (M := M) (a := a) fun b => by rw [← hf]; exact hM _ _ (hπ b)
    obtain ⟨z, w⟩ := B.combinatorics_graph_eq_lem_462 p
    obtain ⟨b, hb⟩ := artin_galois_eq_of_matrix_lem (N *ᵥ (M *ᵥ z))
    rw [u _ _ b (hM z p w) hb]
    exact (hF _ ha).1 (N * M) (fun r => by rw [← mulVec_mulVec, ← e]; exact hN _) z p b w (by rw [← mulVec_mulVec, hb])
