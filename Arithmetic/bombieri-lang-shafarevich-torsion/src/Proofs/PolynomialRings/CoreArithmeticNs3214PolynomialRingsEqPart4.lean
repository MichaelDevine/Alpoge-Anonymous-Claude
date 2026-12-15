import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.PolynomialRings.PolynomialRingsNs2202PolynomialRingsEq
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214

open PolynomialRingsNs2202 in
theorem polynomial_rings_eq_lem_5508 : TensorLiouvilleStruct18 → IsTensorLiouvilleExistsPred22 := by
  intro o n N k d a b J _ U G Z ε lin_indep_exists_lem pj s hs
  have fl := o.MatrixLinearNs766
  have ge := o.PolynomialRingsNs1210
  have gc := o.PolynomialRingsNs1130
  have matrixLinearDef_900 := o.PolynomialRingsNs2004
  have nb := o.MatrixLinearNs150
  classical
  have key := matrix_linear_eq_lem_14106 fl ge gc matrixLinearDef_900 lin_indep_exists_lem pj hs
  have wittSubspaceDef_592 := lin_indep_exists_lem.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (MatrixLinearNs100 (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A h_step_hyp_42044 h => by
      filter_upwards [wittSubspaceDef_592, ideal_exists_lem_88 lin_indep_exists_lem hs A h_step_hyp_42044 fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t h_mem_hyp_1832 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t h_mem_hyp_1832).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 using fun x => (key x).2 δ δ0
  have norm_sum_eq_lem_28 : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, h_step_hyp_51372, core_arithmetic_mem_lem_1062⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (norm_sum_eq_lem_28 x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and wittSubspaceDef_592))
  choose e he using fun t : W => PolynomialRingsNs2202.absDef_28 _ (PolynomialRingsNs2202.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (PolynomialRingsNs2202.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ MatrixLinearNs100 (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have matrix_linear_le_lem_368 : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((core_arithmetic_eq_lem_23628 x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (norm_sum_eq_lem_28 x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  have norm_le_lem_972 : (matrix_linear_le_lem_368 ⟨s, core_arithmetic_mem_lem_1062⟩).homeoOfEquivCompactToT2 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun x => he ⟨s, core_arithmetic_mem_lem_1062⟩ x x ⟨(dist_self (α := Fin N → Fin N → ℂ) (ε s x)).trans_lt δ0, ?_⟩
    obtain ⟨z, m, r⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
    show MatrixLinearNs100 (G s) (ε s x) (ε s x)
    rw [← r]
    refine (artin_galois_iff_lem_188 (pj s hs).form m.1 m.1).2 fun w _ => ?_
    have := core_arithmetic_ne_zero_lem_804 m.1
    rw [tensorLiouvilleDef_162]
    field_simp
    ring
  refine ⟨W, core_arithmetic_mem_lem_1062, h_step_hyp_51372, fun t m => (hW m).2.2, fun t => (matrix_linear_le_lem_368 t).homeoOfEquivCompactToT2, norm_le_lem_972, fun x t convexMeasureDef_648 => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW convexMeasureDef_648).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod h_step_hyp_51372), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (core_arithmetic_eq_lem_23628 x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, convexMeasureDef_648⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).artin_galois_prop_lem_1672 _]
  · obtain ⟨ht, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h7 x₀ _ _ r.1
    have q : (matrix_linear_le_lem_368 t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ core_arithmetic_exists_lem_182
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv witt_subspace_eq_lem_336.2.1, matrix_linear_ne_zero_lem_334⟩

end ProjectiveVarieties.CoreArithmeticNs3214
