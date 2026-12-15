import Proofs.TensorLiouville.CoreArithmeticNs3214Det6

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs988
variable {n N k d : ℕ} {X : Type} [TopologicalSpace X] {D : Set X} {τ : X → E k}

theorem cont_eq_of_mvpoly_poly_lem_28 {U : Set (E k)} {F : E k → MatrixLinearNs2040 N} (h : IsAnalyticCoeffEqPred U F) (g : ∀ t ∈ U, (F t).IsHomogeneous d) {p : X → E N}
    (hp : ContinuousOn p D) (hτ : ContinuousOn τ D) (m : ∀ q ∈ D, τ q ∈ U) : ContinuousOn (fun q => eval (p q) (F (τ q))) D := by
  have f := Finsupp.finite_of_degree_le (σ := Fin N) d
  have c : ContinuousOn (fun q => ∑ α ∈ f.toFinset, (F (τ q)).coeff α * ∏ i, p q i ^ α i) D :=
    continuousOn_finset_sum _ fun α _ => ((h α).continuousOn.comp hτ m).mul
      (continuousOn_finset_prod _ fun i _ => ((continuous_apply i).comp_continuousOn hp).pow (α i))
  refine c.congr fun q hq => (eval_eq' _ _).trans (Finset.sum_subset (fun α a => f.mem_toFinset.2 (le_of_eq (by_contra fun e =>
    mem_support_iff.1 a ((g _ (m q hq)).coeff_eq_zero e)))) fun α _ e => ?_)
  rw [notMem_support_iff.1 e, zero_mul]

theorem cont_eq_lem_288 {P : E n × E k → E N} {φ : X → E n} (hφ : ContinuousOn φ D) (hτ : ContinuousOn τ D) (a : ∀ q ∈ D, AnalyticAt ℂ P (φ q, τ q)) (i : Fin (n + 1)) :
    ContinuousOn (fun q => (Fin.cons (P (φ q, τ q)) (derivDef (fun y => P (y, τ q)) (φ q)) : Fin (n + 1) → E N) i) D := by
  refine i.cases (fun q m => (a q m).continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)) fun j => ?_
  have c : ContinuousOn (fun q => fderiv ℂ P (φ q, τ q) (Pi.single j 1, 0)) D := fun q m =>
    ((a q m).fderiv.continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)).clm_apply continuousWithinAt_const
  refine c.congr fun q m => ?_
  have : HasFDerivAt (fun y => P (y, τ q)) _ (φ q) := (a q m).differentiableAt.hasFDerivAt.comp (φ q) (hasFDerivAt_prodMk_left (𝕜 := ℂ) (φ q) (τ q))
  exact DFunLike.congr_fun this.fderiv (Pi.single j 1)
end MatrixLinearNs988

theorem polynomial_rings_eq_lem_3456 : TensorLiouvilleStruct18 → IsIdealExistsPred14 → IsTensorLiouvilleExistsPred22 → IsTensorLiouvilleExistsPred6 → IsTensorLiouvilleEqPred62 → IsContExistsPred4 → IsTensorLiouvilleMemPred6 → IsTensorLiouvilleExistsPred32 := by
  intro _ combinatorics_graph_eq_lem_5482 artin_galois_iff_lem_86 mvpolyPolyDef_182 matrix_linear_iff_lem_120 combinatoricsGraphDef_88 artin_galois_le_lem_818 n N k d a b J _ U G Z ε lin_indep_exists_lem pj matrix_linear_eq_lem_4104 Γ hΓ s hs
  subst matrix_linear_eq_lem_4104
  obtain ⟨e, γ, ho, matrix_deriv_coeff_eq_lem⟩ := lin_indep_exists_lem.canonical
  have : ∀ t, ∃ Γ' : (Z t).M → ℂ, t ∈ U → IsTensorLiouvilleExistsPred8 a (Z t) Γ' ∧ IsTensorLiouvillePropPred2 a e (G t) (γ t) (ε t) Γ' := fun t => by
    by_cases h : t ∈ U
    · exact (combinatorics_graph_eq_lem_5482 n N d a e J _ _ _ _ (hΓ s hs).1 (pj t h) (matrix_deriv_coeff_eq_lem t h)).imp fun _ x _ => x
    · exact ⟨0, fun x => (h x).elim⟩
  choose Γ' h' using this
  obtain ⟨O, matrix_linear_le_lem_1054, h_step_hyp_61580, mvpoly_poly_ideal_mem_lem_34, Φ, norm_le_lem_972, mv⟩ := artin_galois_iff_lem_86 n N k d a 0 J U G Z ε lin_indep_exists_lem pj s hs
  obtain ⟨μ, mt, IsCoreArithmeticLtPred24⟩ := mvpolyPolyDef_182 n N k d a 0 J U G Z ε lin_indep_exists_lem pj s O Φ h_step_hyp_61580 matrix_linear_le_lem_1054 mvpoly_poly_ideal_mem_lem_34 mv
  have norm_sum_eq_lem_28 := combinatoricsGraphDef_88 n a (E k) O Z ⟨s, matrix_linear_le_lem_1054⟩ Φ Γ' norm_le_lem_972 (fun t h => (h' t (mvpoly_poly_ideal_mem_lem_34 h)).1) fun x => by
    obtain ⟨D, c₀, c, φ, P, m, xs, wittDef_66⟩ := mv x s matrix_linear_le_lem_1054
    have q := fun (t : O) y (h : (y, t.1) ∈ D) => (h' t (mvpoly_poly_ideal_mem_lem_34 t.2)).2 (c t) _ _ (m.artin_galois_prop_lem_1672 t) (m.eq t y h).2.1
    obtain ⟨l, S, ne⟩ := (q ⟨s, matrix_linear_le_lem_1054⟩ _ wittDef_66).1
    rw [(m.eq ⟨s, matrix_linear_le_lem_1054⟩ _ wittDef_66).1] at ne
    have cd := MatrixLinearNs988.cont_eq_lem_288 m.smooth.continuousOn continuousOn_snd fun r h => (m.eq ⟨r.2, (m.sub h).2⟩ r.1 h).2.2.2.1
    have ce := MatrixLinearNs988.cont_eq_of_mvpoly_poly_lem_28 (ho l S) (fun t h => (matrix_deriv_coeff_eq_lem t h).1 l S) (p := fun r => P (φ r, r.2)) (cd 0) continuousOn_snd fun r h => mvpoly_poly_ideal_mem_lem_34 (m.sub h).2
    refine ⟨_, c₀, c, φ, fun r => P (φ r, r.2) l ^ e * (∏ t, (Matrix.of fun i j =>
        (Fin.cons (P (φ r, r.2)) (derivDef (fun y => P (y, r.2)) (φ r)) : Fin (n + 1) → E N) i (S t j)).det) / eval (P (φ r, r.2)) (γ r.2 l S),
      ce.isOpen_inter_preimage m.isOpen (isOpen_compl_singleton (x := 0)), Set.inter_subset_left.trans m.sub, m.val_fld_474, m.artin_galois_prop_lem_1672, m.smooth.mono Set.inter_subset_left,
      ((ContinuousOn.mul (((continuous_apply l).comp_continuousOn (cd 0)).pow e) (continuousOn_finset_prod _ fun t _ => ?_)).mono Set.inter_subset_left).div
        (ce.mono Set.inter_subset_left) fun r h => h.2, xs, ⟨wittDef_66, ne⟩, fun t y h => ⟨(m.eq t y h.1).2.1.1, (m.eq t y h.1).1, ?_⟩⟩
    · exact (Continuous.matrix_det continuous_id).comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (continuous_apply (S t j)).comp_continuousOn (cd i))
    · have := (q t y h.1).2 l S
      rw [(m.eq t y h.1).1] at this
      exact eq_div_of_mul_eq h.2 this
  obtain ⟨O', le, o', s'⟩ := eventually_nhds_iff.1 (norm_sum_eq_lem_28.and (h_step_hyp_61580.mem_nhds matrix_linear_le_lem_1054))
  have h_subset_hyp_236 : O' ⊆ O := fun t h => (le t h).2
  exact ⟨O', s', h_subset_hyp_236.trans mvpoly_poly_ideal_mem_lem_34, _, μ, (artin_galois_le_lem_818 n _ (E k) O Z Φ μ mt).1 O' h_subset_hyp_236 o', fun t h => IsCoreArithmeticLtPred24 t (h_subset_hyp_236 h), fun t =>
    (matrix_linear_iff_lem_120 n a _ _ _ _ _ (hΓ s hs) (hΓ t (mvpoly_poly_ideal_mem_lem_34 (h_subset_hyp_236 t.2)))).2 _ _ (h' s hs).1 (h' t (mvpoly_poly_ideal_mem_lem_34 (h_subset_hyp_236 t.2))).1 ((le t t.2).1 _)⟩

end ProjectiveVarieties.CoreArithmeticNs3214
