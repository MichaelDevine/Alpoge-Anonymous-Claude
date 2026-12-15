import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs1210DiffDerivSum
set_option autoImplicit false

namespace ProjectiveVarieties.CoreArithmeticNs3214
open Filter Topology Set MvPolynomial SmoothHypersurfaces PolynomialRingsNs1210
open scoped ContDiff

theorem complex_analytic_eq_lem_428 : IsTensorLiouvilleExistsPred14 := by
  intro n N k d a b J _ U G hf s hs x hx
  obtain ⟨ι, κ, polynomial_rings_eq_lem, ev⟩ := hf.smooth s hs x hx
  have hN : N - (n + 1) + (n + 1) = N := by
    obtain ⟨e, γ, -, h⟩ := hf.canonical
    obtain ⟨w, -, li, -⟩ := (h s hs).2 ℂ (RingHom.id ℂ) x hx.1 fun f m =>
      (Ideal.span_le (I := RingHom.ker (eval x))).2 (by rintro _ ⟨j, rfl⟩; exact hx.2 j) m
    have := li.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨l, L, T, lx, hT⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 hN (Matrix.of fun i j => eval x (pderiv j (G s (ι i)))) κ
    (by rw [mvpolyPolyMvpolyDef, RingHom.map_det] at polynomial_rings_eq_lem; exact polynomial_rings_eq_lem) hx.1 (funext fun i => deriv_eq_zero_of_mvpoly_poly_lem (hf.form s hs _) (hx.2 _))
  let g : E N × E k → E (N - (n + 1)) × ℂ × E n := fun q => (fun i => eval q.1 (G q.2 (ι i)), convex_measure_eq_lem_828 l q.1, L q.1)
  let f : E N × E k → E N × E k := fun q => (T.symm (g q), q.2)
  have complex_analytic_eq_lem_432 : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ g q := fun q m =>
    (analyticAt_pi_iff.2 fun i => matrix_linear_eq_lem_6810 hf.isOpen (hf.holo _) (fun y h => hf.form y h _) q m).prod
      ((((convex_measure_eq_lem_828 l).analyticAt _).comp analyticAt_fst).prod ((L.analyticAt _).comp analyticAt_fst))
  have artinGaloisDef_1592 : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ f q := fun q m =>
    ((T.symm.toContinuousLinearMap.analyticAt _).comp (complex_analytic_eq_lem_432 q m)).prod analyticAt_snd
  have polynomial_rings_prop_lem_664 : ∀ q : E N × E k, q.2 ∈ U → ∀ w, fderiv ℂ f q (w, 0) = (T.symm (fun i => derivSumDef_2 (G q.2) q.1 w (ι i), tensorLiouvilleDef_126 l w, L w), 0) := by
    intro q m w
    have h1 := HasFDerivAt.comp (f := fun z => (z, q.2)) q.1 (artinGaloisDef_1592 q m).differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_left q.1 q.2)
    have h2 := (T.symm.hasFDerivAt.comp q.1 ((hasFDerivAt_pi.2 fun i => (diff_deriv_sum_eq_lem (G q.2 (ι i)) q.1).1.hasFDerivAt).prodMk
      ((convex_measure_eq_lem_828 l).hasFDerivAt.prodMk L.hasFDerivAt))).prodMk (hasFDerivAt_const q.2 q.1)
    refine (DFunLike.congr_fun (h1.unique h2) w).trans (Prod.ext (congrArg T.symm (Prod.ext (funext fun i => ?_) rfl)) rfl)
    exact (diff_deriv_sum_eq_lem _ _).2 w
  have combinatoricsGraphDef_120 : ∀ᶠ q : E N × E k in 𝓝 (x, s), q.2 ∈ U := (continuous_snd.tendsto _).eventually (hf.isOpen.mem_nhds hs)
  obtain ⟨mvpolyPolyAbsDef_78, e, coreArithmeticDef_570, sum_eq_lem_1098, matrix_linear_le_lem_2338⟩ := PolynomialRingsNs2004.core_arithmetic_eq_lem_90 (𝕜 := ℂ) (m := ω) le_top (f := f) (x := (x, s)) (combinatoricsGraphDef_120.mono fun q m => (artinGaloisDef_1592 q m).contDiffAt) (by
    refine (injective_iff_map_eq_zero _).2 fun ⟨w, v⟩ z => ?_
    have h1 := (hasFDerivAt_snd.comp (x, s) (artinGaloisDef_1592 (x, s) hs).differentiableAt.hasFDerivAt).unique hasFDerivAt_snd
    obtain rfl : v = 0 := (DFunLike.congr_fun h1 (w, v)).symm.trans (congrArg Prod.snd z)
    rw [polynomial_rings_prop_lem_664 _ hs] at z
    have : w = 0 := T.map_eq_zero_iff.1 ((hT w).trans (T.symm.map_eq_zero_iff.1 (congrArg Prod.fst z)))
    rw [this]; rfl)
  obtain ⟨W, h_step_hyp_54108, h_step_hyp_51372, coreArithmeticDef_1512, h_step_hyp_61580, h_mem_hyp_4180, sub⟩ := mem_nhds_prod_iff'.1 (Eventually.and (e.open_source.mem_nhds sum_eq_lem_1098)
    (combinatoricsGraphDef_120.and (mvpolyPolyAbsDef_78.and ((continuous_swap.tendsto (x, s)).eventually ev))))
  let j : E n × E k → E N × E k := fun q => (T.symm (0, 1, q.1), q.2)
  have derivMvpolyPolyDef_2 : ∀ q, AnalyticAt ℂ j q := fun q => ((T.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_fst))).prod analyticAt_snd
  have detDef_26 : ∀ t z, z ∈ cone_2 (G t) → tensorLiouvilleDef_126 l z = 1 → f (z, t) = j (L z, t) := fun t z m h =>
    Prod.ext (congrArg T.symm (Prod.ext (funext fun i => m.2 _) (Prod.ext h rfl))) rfl
  have norm_abs_exists_lem_4 : Tendsto j (𝓝 (L x, s)) (𝓝 (f (x, s))) := detDef_26 s x hx lx ▸ (derivMvpolyPolyDef_2 _).continuousAt.tendsto
  have core_arithmetic_eq_lem_17954 : Tendsto e.symm (𝓝 (f (x, s))) (𝓝 (x, s)) := coreArithmeticDef_570 ▸ e.tendsto_symm sum_eq_lem_1098
  obtain ⟨D, O, h_step_hyp_41280, coreArithmeticDef_1244, h_step_hyp_38322, h_step_hyp_4892, sub'⟩ := mem_nhds_prod_iff'.1 (norm_abs_exists_lem_4.eventually (matrix_linear_le_lem_2338.and (Eventually.and
    (e.open_target.mem_nhds (coreArithmeticDef_570 ▸ e.map_source sum_eq_lem_1098)) (core_arithmetic_eq_lem_17954.eventually ((h_step_hyp_51372.prod h_step_hyp_61580).mem_nhds (mk_mem_prod coreArithmeticDef_1512 h_mem_hyp_4180))))))
  let P : E n × E k → E N := fun q => (e.symm (j q)).1
  have absAbsDef_14 : AnalyticOnNhd ℂ P (D ×ˢ O) := fun q m => analyticAt_fst.comp ((sub' m).1.analyticAt.comp (derivMvpolyPolyDef_2 q))
  have linear_recurrence_eq_lem_486 : ∀ y ∈ D, ∀ t ∈ O, (P (y, t), t) ∈ W ×ˢ h_step_hyp_54108 ∧ P (y, t) ∈ cone_2 (G t) ∧ tensorLiouvilleDef_126 l (P (y, t)) = 1 ∧ L (P (y, t)) = y := by
    intro y my t mt
    obtain ⟨-, h1, h2⟩ := sub' (mk_mem_prod my mt)
    have r := e.right_inv h1
    rw [coreArithmeticDef_570] at r
    have abelianHeightsDef_526 := congrArg Prod.snd r
    have r2 : e.symm (j (y, t)) = (P (y, t), t) := Prod.ext rfl abelianHeightsDef_526
    rw [r2] at r
    have r1 : g (P (y, t), t) = (0, 1, y) := T.symm.injective (congrArg Prod.fst r)
    have h3 : (P (y, t), t) ∈ W ×ˢ h_step_hyp_54108 := r2 ▸ h2
    have l1 : tensorLiouvilleDef_126 l (P (y, t)) = 1 := congrArg (·.2.1) r1
    refine ⟨h3, ⟨fun z => ?_, (sub h3).2.2.2 (congrFun (congrArg Prod.fst r1))⟩, l1, congrArg (·.2.2) r1⟩
    rw [z, tensorLiouvilleDef_126, dotProduct_zero] at l1
    exact zero_ne_one l1
  have h_mem_hyp_836 : ∀ t ∈ O, t ∈ h_step_hyp_54108 := fun t m => (linear_recurrence_eq_lem_486 _ coreArithmeticDef_1244 t m).1.2
  refine ⟨W ∩ L ⁻¹' D, D, O, l, L, P, ⟨⟨h_step_hyp_51372.inter (h_step_hyp_41280.preimage L.continuous), h_step_hyp_41280, h_step_hyp_38322⟩, absAbsDef_14, fun y my t mt => ?_,
    fun t mt z m h => ⟨m.2.2, ?_⟩⟩, ⟨coreArithmeticDef_1512, coreArithmeticDef_1244⟩, h_step_hyp_4892, fun t m => (sub (mk_mem_prod coreArithmeticDef_1512 (h_mem_hyp_836 t m))).2.1, lx⟩
  · obtain ⟨h0, h1, h2, h3⟩ := linear_recurrence_eq_lem_486 y my t mt
    refine ⟨⟨h1, h0.1, by rw [mem_preimage, h3]; exact my⟩, h2, h3, fun w => ?_⟩
    have h_mem_hyp_1832 : t ∈ U := (sub h0).2.1
    have dp : DifferentiableAt ℂ (fun y' => P (y', t)) y :=
      DifferentiableAt.comp (g := P) (f := fun y' => (y', t)) y (absAbsDef_14 _ (mk_mem_prod my mt)).differentiableAt (by fun_prop)
    have nb : ∀ᶠ y' in 𝓝 y, y' ∈ D := h_step_hyp_41280.mem_nhds my
    set A := fderiv ℂ (fun y' => P (y', t)) y
    have a1 : ∀ u, convex_measure_eq_lem_828 l (A u) = 0 := fun u => DFunLike.congr_fun (((convex_measure_eq_lem_828 l).hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (linear_recurrence_eq_lem_486 y' m t mt).2.2.1))) u
    have a2 : ∀ u, L (A u) = u := fun u => DFunLike.congr_fun ((L.hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_id y).congr_of_eventuallyEq (nb.mono fun y' m => (linear_recurrence_eq_lem_486 y' m t mt).2.2.2))) u
    have a3 : ∀ (c : ℂ) u i, fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (c • P (y, t) + A u) = 0 := fun c u i => by
      have z : fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (A u) = 0 := DFunLike.congr_fun
        ((HasFDerivAt.comp (f := fun y' => P (y', t)) y (diff_deriv_sum_eq_lem (G t i) _).1.hasFDerivAt dp.hasFDerivAt).unique
          ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (linear_recurrence_eq_lem_486 y' m t mt).2.1.2 i))) u
      rw [map_add, map_smul, z, (diff_deriv_sum_eq_lem _ _).2, deriv_eq_zero_of_mvpoly_poly_lem (hf.form t h_mem_hyp_1832 i) (h1.2 i), smul_zero, add_zero]
    refine ⟨fun z => ⟨tensorLiouvilleDef_126 l w, L w - tensorLiouvilleDef_126 l w • y, sub_eq_zero.1 ?_⟩, ?_⟩
    · refine congrArg Prod.fst ((injective_iff_map_eq_zero _).1 (sub h0).2.2.1 (_, 0) ?_)
      rw [polynomial_rings_prop_lem_664 _ h_mem_hyp_1832]
      refine Prod.ext (T.symm.map_eq_zero_iff.2 (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_))) rfl
      · refine ((diff_deriv_sum_eq_lem _ _).2 _).symm.trans ?_
        rw [map_sub, a3, (diff_deriv_sum_eq_lem _ _).2, sub_zero]
        exact congrFun z _
      · change convex_measure_eq_lem_828 l _ = 0
        rw [map_sub, map_add, map_smul, a1, show convex_measure_eq_lem_828 l (P (y, t)) = 1 from h2, smul_eq_mul, mul_one, add_zero]
        exact sub_self _
      · change L _ = 0
        rw [map_sub, map_add, map_smul, a2, h3]
        abel
    · rintro ⟨c, u, rfl⟩
      exact funext fun i => ((diff_deriv_sum_eq_lem _ _).2 _).symm.trans (a3 c u i)
  · have := e.left_inv (sub (mk_mem_prod m.2.1 (h_mem_hyp_836 t mt))).1
    rw [coreArithmeticDef_570, detDef_26 t z m.1 h] at this
    exact congrArg Prod.fst this

end ProjectiveVarieties.CoreArithmeticNs3214
