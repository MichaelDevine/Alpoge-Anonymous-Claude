import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.MatrixLinear.ComplexAnalyticNs190MatrixLinearEq
import Proofs.ComplexAnalytic.KMvpolyPolyStruct30
import Proofs.ConvexMeasure.KDiffDiffOn
set_option autoImplicit false

open MvPolynomial
namespace CanonicalHeights.P.ComplexAnalyticNs190
variable {g n : ℕ} {I I' : Type} [Fintype I] [Fintype I'] {ϑ : (Fin g → ℂ) → I → ℂ} {h_step_hyp_49074 : (Fin g → ℂ) → I' → ℂ}
theorem matrix_linear_eq_lem_6810 (h : Differentiable ℂ ϑ) : AnalyticOnNhd ℂ ϑ Set.univ := CoreArithmeticNs1168.K.analytic_prop_of_diff_cont_lem isOpen_univ h.continuous.continuousOn fun u _ t => poly_eq_lem_2 h u t
theorem mvpoly_poly_eq_lem_28 {Λ Λ' : AddSubgroup (Fin g → ℂ)} {f : (Fin g → ℂ) → Fin n → ℂ} (polynomial_rings_ne_zero_of_matrix_abs_lem : SchemesCurvesNs286.T.AbelianHeightsNs22 Λ) (le : Λ ≤ Λ') (idealDef_134 : SchemesCurvesNs286.T.WittSubspaceNs580 (RingHom.id ℂ) Λ' f)
    {H H' : Matrix (Fin g) (Fin g) ℂ} (t : SchemesCurvesNs286.T.MatrixLinearNs948 Λ H ϑ) (t' : SchemesCurvesNs286.T.MatrixLinearNs948 Λ H' h_step_hyp_49074) (n0 : ∀ z, ϑ z ≠ 0) (h_ne_zero_hyp_1888 : ∀ z, h_step_hyp_49074 z ≠ 0) {p : I → ℂ} {p' : I' → ℂ}
    (p0 : p ≠ 0) (h_ne_zero_hyp_1878 : p' ≠ 0) (h : ∀ m : MvPolynomial (I ⊕ I') ℂ, (∀ z (s s' : ℂ), eval (Sum.elim (s • ϑ z) (s' • h_step_hyp_49074 z)) m = 0) → eval (Sum.elim p p') m = 0) :
    ∃ z, (∃ c : ℂ, p = c • ϑ z) ∧ ∃ c : ℂ, p' = c • h_step_hyp_49074 z := by
  obtain ⟨K, IsTensorLiouvilleLePred, hK⟩ := matrix_linear_exists_lem_198 polynomial_rings_ne_zero_of_matrix_abs_lem.2
  have q : ∀ w, ∀ l ∈ Λ, ∃ c : ℂ, f (w + l) = c • f w := fun w l m => (idealDef_134.inj _ _).2 (by rw [add_sub_cancel_left]; exact le m)
  have co : CoreArithmeticNs1168.K.ComplexAnalyticNs (ι := fun _ : Unit => Fin n) Set.univ fun _ => f := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => matrix_linear_eq_lem_6810 idealDef_134.diff, fun u _ _ => idealDef_134.ne u, ⟨K, IsTensorLiouvilleLePred, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l, artin_galois_le_lem_818, rfl⟩ := hK u
      exact ⟨w, m, fun _ => q w l artin_galois_le_lem_818⟩
    · obtain ⟨c, r⟩ := r ()
      exact idealDef_134.core_arithmetic_eq_lem_19028 u v c r
  obtain ⟨S, hS⟩ := CoreArithmeticNs1168.K.ComplexAnalyticNs.complex_analytic_iff_of_mvpoly_poly_lem_16 (ι := fun _ : Bool => I ⊕ I') (f := fun b z => complex_analytic_eq_lem_4 (ϑ z) (h_step_hyp_49074 z) b) co (fun b => matrix_linear_eq_lem_6810 (diff_submodule_abs_exists_lem t.diff t'.diff b))
    (fun u _ => matrix_linear_ne_zero_lem_212 (n0 u) (h_ne_zero_hyp_1888 u)) ⟨K, IsTensorLiouvilleLePred, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l, artin_galois_le_lem_818, rfl⟩ := hK u
      obtain ⟨χ, -, a⟩ := t.convex_measure_exists_lem_240 l artin_galois_le_lem_818
      obtain ⟨χ', -, a'⟩ := t'.convex_measure_exists_lem_240 l artin_galois_le_lem_818
      exact ⟨w, m, mvpoly_poly_exists_lem_230.2 ⟨⟨_, a w⟩, _, a' w⟩, fun _ => q w l artin_galois_le_lem_818⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (complex_analytic_eq_lem_4 p p') (matrix_linear_ne_zero_lem_212 p0 h_ne_zero_hyp_1878)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (complex_analytic_eq_lem_4 (ϑ z) (h_step_hyp_49074 z)) (matrix_linear_ne_zero_lem_212 (n0 z) (h_ne_zero_hyp_1888 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, mvpoly_poly_exists_lem_230.1 hz⟩
end CanonicalHeights.P.ComplexAnalyticNs190

open CanonicalHeights.P.ComplexAnalyticNs190 in
theorem CanonicalHeights.P.complex_analytic_eq_lem_166 : CanonicalHeights.IsMatrixLinearExistsPred392 := by
  intro g G _ e Λ u B I I' _ _ H H' ϑ y y' t n0 v all IsMatrixSumEqPred2 η val_fld_3528 η' h_step_hyp_60106
  obtain ⟨h_step_hyp_49074, t', h_ne_zero_hyp_1888, v'⟩ := IsMatrixSumEqPred2.ex
  obtain ⟨n, Λ', f, le, idealDef_134⟩ := B.matrix_linear_iff_of_submodule_lem_24
  have w : ∀ a (d d' : CanonicalHeights.Q), ∃ z, ∃ s s' : ℂ, (fun i => e (Sum.elim (d • y a) (d' • y' a) i)) = Sum.elim (s • ϑ z) (s' • h_step_hyp_49074 z) := fun a d d' => by
    obtain ⟨z, m⟩ := B.combinatorics_graph_eq_lem_462 a
    obtain ⟨c, p⟩ := v z a m
    obtain ⟨c', p'⟩ := v' z a m
    exact ⟨z, lift e (n0 z) (h_ne_zero_hyp_1888 z) p p' d d'⟩
  constructor
  · intro h
    obtain ⟨z, ⟨c, p⟩, c', p'⟩ := mvpoly_poly_eq_lem_28 B.polynomial_rings_ne_zero_of_matrix_abs_lem le idealDef_134 t t' n0 h_ne_zero_hyp_1888 (nz e val_fld_3528) (nz e h_step_hyp_60106) fun m hm => by
      obtain ⟨S, s1, s2⟩ := CoreArithmeticNs1168.K.complex_analytic_eq_zero_of_mvpoly_poly_lem_18 e m
      refine s1 _ fun P hP => matrix_linear_ne_zero_of_mvpoly_poly_lem_16 e (h P fun a _ d d' _ _ => s2 _ ?_ P hP)
      obtain ⟨z, s, s', q⟩ := w a d d'
      rw [q]
      exact hm z s s'
    obtain ⟨a, m⟩ := all z _ η (CanonicalHeights.P.ComplexAnalyticNs190.core_arithmetic_eq_lem_90 (nz e val_fld_3528) p)
    obtain ⟨d, q⟩ := v z a m
    obtain ⟨d', q'⟩ := v' z a m
    exact ⟨a, matrix_linear_eq_of_matrix_lem_4 e val_fld_3528 p q, matrix_linear_eq_of_matrix_lem_4 e h_step_hyp_60106 p' q'⟩
  · rintro ⟨a, ⟨d, -, rfl⟩, d', -, rfl⟩ P hP
    obtain ⟨z, s, s', q⟩ := w a d d'
    refine (ev e _ P).1 ?_
    rw [q]
    refine congrFun (Continuous.ext_on (CanonicalHeights.P.ComplexAnalyticNs190.artin_galois_exists_lem_8 B.polynomial_rings_ne_zero_of_matrix_abs_lem.2) (cont_eq_lem e t.diff.continuous t'.diff.continuous s s' P) (continuous_const (y := (0 : ℂ))) ?_) z
    rintro x ⟨r, abelianHeightsDef_526, m⟩
    obtain ⟨b, coreArithmeticDef_2492⟩ := B.tor x r abelianHeightsDef_526 m
    have nb : r • b = 0 := B.ker.2 _ (by simpa using u.sub_mem (u.nsmul_mem coreArithmeticDef_2492 r) ((B.ker.1 _).2 m))
    obtain ⟨c, p⟩ := v x b coreArithmeticDef_2492
    obtain ⟨c', p'⟩ := v' x b coreArithmeticDef_2492
    show eval₂ e (Sum.elim (s • ϑ x) (s' • h_step_hyp_49074 x)) P = 0
    rw [p, p', smul_smul, smul_smul]
    exact matrix_linear_eq_of_mvpoly_poly_lem_4 e (fun c c' => hP b r c c' abelianHeightsDef_526 nb) _ _
