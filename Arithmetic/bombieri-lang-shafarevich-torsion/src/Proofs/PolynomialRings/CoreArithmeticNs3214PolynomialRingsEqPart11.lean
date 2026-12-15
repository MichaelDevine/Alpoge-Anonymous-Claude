import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.MatrixLinear.MatrixLinearNs1178MatrixLinearMem

open MvPolynomial MeasureTheory Filter Topology Matrix

namespace ProjectiveVarieties.CoreArithmeticNs3214
open MatrixLinearNs1178

theorem polynomial_rings_eq_lem_6138 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.abs_eq_lem_14 J D.ϑ D.ν := fun o σ J J' _ _ D ok p U G G' P IsNormLePred22 y hy s hs => by
  obtain ⟨pj, -, submoduleDef_184⟩ := ok (G' y) (o.PolynomialRingsNs1896 _ _ _ _ _ _ J' U G' IsNormLePred22.top y hy)
  have pa := IsNormLePred22.patch y hy
  obtain ⟨submoduleDef_184, mp, pf⟩ := submoduleDef_184 (G y) (P y) pa
  obtain ⟨e, γ, -, cn⟩ := IsNormLePred22.base.canonical
  rw [(o.ArtinGaloisNs990 σ J J' D ok p U G G' P IsNormLePred22 y hy).2]
  refine int o.MatrixLinearNs1222 (D.K (G' y)).convex_measure_eq_lem_7024 (g := fun x => (∑ i, D.γ (G' y) (P y) i x).det.re) (Real.sqrt_nonneg _) (by positivity) (fun _ => sq_nonneg _) ?_ fun x => ?_
  · have := (o.CoreArithmeticNs2634 _ _ (fun x => ∑ i, D.γ (G' y) (P y) i x) fun x => ⟨_, (D.Z (G' y)).artin_galois_prop_lem_1672 x, mem_chart_source _ x,
      cont_eq_lem o.toMatrixLinearStruct34.toTensorLiouvilleStruct18.toCoreArithmeticNs96.toCoreArithmeticNs2628.toPolynomialRingsNs32.toPolynomialRingsNs260 fun i =>
        let ⟨q, hq⟩ := ((pf i).1 x).2 _ ((D.Z (G' y)).artin_galois_prop_lem_1672 x) (mem_chart_source _ x); ⟨_, ((pf i).2 _ q x hq).2⟩⟩).comp (Continuous.prodMk_right 0)
    simpa [Function.comp_def] using this
  have hc := (D.Z (G' y)).artin_galois_prop_lem_1672 x
  obtain ⟨r1, r2⟩ := matrix_linear_mem_lem_1498 o.D1 _ x
  obtain ⟨q, polynomialRingsDef_1072⟩ := (pj.artin_galois_prop_lem_1672 _).1 hc x (mem_chart_source _ x)
  generalize chartAt (E (σ.r * σ.n)) x = c at hc r1 r2 polynomialRingsDef_1072
  have on : ∀ᶠ z in 𝓝 (c x), ArtinGaloisNs2186 (gen (G' y)) (RingHom.id ℂ) (q z) := polynomialRingsDef_1072.2.mono fun z hz => (o.MatrixLinearNs1394 _ _ (G' y) _).1.2 hz.2.1
  have matrix_linear_eq_lem_6810 := polynomialRingsDef_1072.2.self_of_nhds.1.1
  obtain ⟨β, hβ⟩ := (pa.matrix_linear_nonempty_lem_12 ℂ _ _ on.self_of_nhds).1
  obtain ⟨a1, a2⟩ := (o.MatrixLinearSysNs σ J J' (G y) (G' y) (P y) _ _ pa pj).2.2 q (c x) β matrix_linear_eq_lem_6810 hβ
  have ev : ∀ i, ∀ᶠ z in 𝓝 (c x), ArtinGaloisNs2186 (gen (G y)) (RingHom.id ℂ) ((P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (q z) i) ∧ (P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (q z) i (σ.l β i) = 1 := fun i => by
    obtain ⟨A, b, -⟩ := deriv_sum_eq_of_coeff_lem matrix_linear_eq_lem_6810.differentiableAt ((P y).h β)
    filter_upwards [on, b.continuousAt.eventually_ne hβ] with z a b
    refine ⟨((pa.matrix_linear_nonempty_lem_12 ℂ _ _ a).2 β b).1 i, ?_⟩
    rw [ConvexMeasureNs1584.IsConvexMeasureExistsPred2, ((pa.hom β).2.2 i).1]
    exact div_self b
  choose T T1 MatrixLinearNs352 using fun i => finrank_submodule_iff_of_ideal_lem (cn y hy) (ev i).self_of_nhds.1
  have eg : ∀ i, D.γ (G' y) (P y) i x = norm_ne_zero_of_deriv_inj_lem (fun z => (P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (q z) i) (c x) := fun i => by
    have := ((pf i).2 _ _ _ (((o.ArtinGaloisNs2428 σ J J' (G y) (G' y) (P y) _ _ pa pj 1 (by simp)).2 _ mp).2 c q x β i hc polynomialRingsDef_1072 hβ)).1.self_of_nhds
    simpa only [r2, one_mulVec] using this
  rw [← r1 (D.Ω (G' y) (P y)), submoduleDef_184.2 c q x β hc polynomialRingsDef_1072 hβ, a2, Finset.sum_congr rfl fun i _ => eg i]
  refine o.TensorLiouvilleNs110 _ _ _ (fun i => (P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (q (c x)) i) T (fun i => derivDef (fun z => (P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (q z) i) (c x)) (σ.l β) (σ.S β) _ s
    (fun i => ⟨T1 i, (MatrixLinearNs352 i _).2 ?_, (ev i).self_of_nhds.2, fun a => (deriv_sum_eq_zero_lem (a1 i).differentiableAt (ev i) a).imp_left (MatrixLinearNs352 i _).2⟩)
    fun w hw => hs _ polynomialRingsDef_1072.2.self_of_nhds.2.1 β hβ w fun i => ⟨fun a => (MatrixLinearNs352 i _).1 ((hw i).1 a), (hw i).2⟩
  have l := o.MatrixLinearNs1394 _ _ (G y) ((P y).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (q (c x)) i)
  have m := l.1.1 (ev i).self_of_nhds.1
  exact (l.2.1 m _).2 (l.2.2.2.2 _ (IsNormLePred22.base.form y hy) m).1

end ProjectiveVarieties.CoreArithmeticNs3214
