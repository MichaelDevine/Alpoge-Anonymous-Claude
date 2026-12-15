import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.MatrixLinear.GeneralPositionMatrixLinearNe
set_option autoImplicit false

open CategoryTheory CanonicalHeights.P.GeneralPosition

theorem CanonicalHeights.P.gen (mvpolyPolySuppDef_10 : CanonicalHeights.IsInjExistsPred36) (hul : CanonicalHeights.IsSubmoduleExistsPred72) (artin_galois_le_lem_2234 : CanonicalHeights.IsMatrixLinearEqPred912) (schemes_curves_eq_lem_254 : CanonicalHeights.IsMatrixExistsPred226) : CanonicalHeights.PolynomialRingsNs1888 := by
  intro K _ A m c s S ⟨n₀, n0, den⟩ p n pp suppCoeffSumDef_2 P hP
  obtain ⟨H, ϑ, t1, -, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := s.emb.mvpolyPolyDef_720
  have b := s.emb.base
  choose ad eqv h_step_hyp_10358 N hN using fun f : {f : InjTypeclass A // IsMonHom f} => schemes_curves_eq_lem_254 K A m c s f.1 f.2
  let φ : {f : InjTypeclass A // IsMonHom f} → CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 A := fun f => .mk' (push f.1) (ad f)
  have hN' : ∀ f z P, (z, P) ∈ s.u → ((N f).mulVecLin z, φ f P) ∈ s.u := hN
  obtain ⟨U, n₁, n1, u1, core_arithmetic_eq_lem_20322⟩ := hul _ _ s.e s.Λ s.u b _ H s.y (AddSubgroup.closure (up A '' S)) ⟨ϑ, t1, t2, matrix_linear_le_lem_2088⟩
  have s1 := core_arithmetic_prop_lem_12 (fun f => (N f).mulVecLin) φ U b.ker.1 hN'
  have s2 := artin_galois_le_of_submodule_sum_lem (fun f => (N f).mulVecLin) U u1
  have top := artin_galois_le_lem_2234 _ _ s.e s.Λ s.u b _ H ϑ s.y _ (n₁ * n₀) t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 (mul_ne_zero n1 n0) (fun z hz => Submodule.span_mono s1 (s2 z hz)) fun a e q hq =>
    ((mvpolyPolySuppDef_10 K A m c).2.2 s.y s.emb.mvpolyPolySuppDef_10).2.2.2.2 {Q | n₀ • Q ∈ CanonicalHeights.module S} den a e q (by
      rintro _ ⟨Q, hQ, rfl⟩
      refine hq _ (sum_ne_zero_of_abs_lem (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.combinatorics_graph_eq_lem_462 (up A '' S) n₁ (fun z a ha h => (core_arithmetic_eq_lem_20322 z a h).2 (AddSubgroup.subset_closure ha)) n₀ _ ?_)
      rw [← map_nsmul]
      refine AddSubgroup.mem_comap.1 ((AddSubgroup.closure_le ((AddSubgroup.closure {b | ∃ f, ∃ c ∈ up A '' S, b = φ f c}).comap (up A))).2 ?_ hQ)
      rintro _ ⟨R, hR, f, hf, rfl⟩
      exact AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨⟨f, hf⟩, _, ⟨R, hR, rfl⟩, h_step_hyp_10358 ⟨f, hf⟩ R⟩))
  obtain ⟨z, hz⟩ := b.combinatorics_graph_eq_lem_462 P
  have hl : n • z ∈ s.Λ := (b.ker.1 _).1 (by
    have h := nsmul_mem hz n
    rwa [Prod.smul_mk, hP] at h)
  obtain ⟨k, linear_recurrence_eq_lem_476, hk⟩ := IsAbsExistsPred10 s.Λ b.polynomial_rings_ne_zero_of_matrix_abs_lem.1 b.polynomial_rings_ne_zero_of_matrix_abs_lem.2 _ (fun w hw => (s1 hw).2) _ hl (s2 _ (top.ge Submodule.mem_top))
  refine matrix_linear_prop_of_mvpoly_poly_lem_14 (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.ker.2 b.tor _ pp suppCoeffSumDef_2 (fun f z a n' h1 h2 h3 h4 => ?_) hz hP linear_recurrence_eq_lem_476 hk
  apply AddSubgroup.subset_closure
  exact ⟨f.1, a, n', f.2, (core_arithmetic_eq_lem_20322 z a h2).1 h1, h3, h4, rfl⟩
