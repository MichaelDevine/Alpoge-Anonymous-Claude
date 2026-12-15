import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.ArtinGalois.ArtinGaloisNs1562MvpolyPoly18
import Proofs.ArtinGalois.YMvpolyPolyCoeff
import Proofs.MatrixLinear.YPolynomialRings124
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs1366.Y
open IntermediateField Set Module UniformPoints2.ArtinGaloisNs2980.W UniformPoints2.ArtinGaloisNs1366.V
open Fintype (card)
theorem mvpoly_poly_tot_deg_le_lem_20 (hT : UniformBounds.MatrixLinearStruct144) (hC : UniformBounds.IsMatrixLinearEqPred1446) (hS : UniformBounds.IsMatrixLinearEqPred912) (hD : UniformBounds.MatrixLinearNs2428) (polynomial_rings_eq_lem_4454 : UniformPoints2.IsMvpolyPolyTotDegExistsPred38) : UniformPoints2.Y.SubmoduleMatrixStruct6 := by
  refine ⟨_, fun s => IsMvpolyPolyCardExistsPred10 rfl, ?_⟩
  intro s k Ω R _ _ _ _ _ _ _ _ F L κ μ _ _ _ _ _ _ _ _ _ _ j q t y ω w e z cl al ge fr ht core_arithmetic_eq_lem_17194 ⟨n, hz, hs, val_fld_6330, top, φ₀, schemesCurvesDef_408, h0⟩ h_ne_hyp_436 hw hP gt nb
  classical
  have := UniformBounds.submoduleDef_248 k Ω
  obtain ⟨h1, h2⟩ := val_iff_lem_124.1 h0
  have h2 : H k z s (φ₀ * val_fld_6330) := h2 0
  have fg : UniformBounds.ArtinGaloisNs k R := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite ((finite_range z).insert val_fld_6330))
  have IsPolynomialRingsIffPred36 : AlgebraicIndependent k (j ∘ z) := hz.1.map' (f := j.restrictScalars k) j.injective
  have rj : ∀ r : adjoin k (range (j ∘ z)), ∃ x, j x = r := fun r => (adjoin_le_iff (T := (j.restrictScalars k).fieldRange)).2 (by rintro _ ⟨i, rfl⟩; exact ⟨z i, rfl⟩) r.2
  have D : ∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), IsIntegral (adjoin k (range (j ∘ z))) a ∧
      (minpoly (adjoin k (range (j ∘ z))) a).natDegree ≤ s ∧ ∃ φ ≠ (0 : R), H k (j ∘ z) s (j φ) ∧ H k (j ∘ z) s (j φ * a) := fun a m => by
    obtain ⟨P, P0, d, v⟩ := hP a m
    obtain ⟨r, abelianHeightsDef_526, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := lead IsPolynomialRingsIffPred36 P0 d v
    obtain ⟨x, e⟩ := rj r
    rw [← e] at p1 p2
    exact ⟨(isAlgebraic_adjoin_iff.2 (not_not.1 fun h => P0 ((IsPolynomialRingsIffPred36.option_iff_transcendental a).2 h (v.trans (map_zero _).symm)))).isIntegral, core_arithmetic_ne_zero_lem_70, x,
      fun z => abelianHeightsDef_526 (Subtype.ext (e.symm.trans (by rw [z, map_zero]; rfl))), p1, p2⟩
  obtain ⟨h_inj_hyp_50, dω, φ₁, h_mvpoly_poly_hyp_26, a1, a2⟩ := D _ (mem_insert _ _)
  obtain ⟨-, hl, he⟩ := hT.1 Ω F L R j (fg.top Ω) ge fr
  obtain ⟨c, A, _, α, derivMvpolyPolyDef_2, hc, polynomial_rings_le_lem_80, mvpoly_poly_ideal_mem_lem_34, sum_le_lem_288⟩ := artin_galois_prop_of_poly_nat_deg_lem j (fun s => he F L j s fr) ω w hw (Polynomial.map_monic_ne_zero (f := algebraMap _ L) (minpoly.monic h_inj_hyp_50))
    (Polynomial.natDegree_map_le.trans dω) (fun α a => by
      have := congrArg α.toRingHom (minpoly.aeval (adjoin k (range (j ∘ z))) (algebraMap F L ω))
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, show α.toRingHom.comp (algebraMap (adjoin k (range (j ∘ z))) L) = algebraMap _ L from RingHom.ext fun r => by
        obtain ⟨x, e⟩ := rj r
        exact (congrArg α e).symm.trans ((a x).trans e)] at this
      exact (Polynomial.eval_map _ _).trans this) nb
  have mvpolyPolyDef_420 : GT.GeneralType Ω (adjoin Ω (range c)) := by
    have := UniformBounds.submoduleDef_248 Ω F
    have h3 : GT.GeneralType F (⨆ a, adjoin F ((α a).toRingHom '' adjoin F (range w)) :) := hC F L _ _ fun a => by
      obtain ⟨σ, hσ⟩ := polynomial_rings_le_lem_80 a
      obtain ⟨β, h4, h5⟩ := UniformBounds.ArtinGaloisNs1562.matrix_linear_eq_lem_6024 (α a).toRingHom (adjoin F (range w))
      exact UniformBounds.ArtinGaloisNs1562.mvpolyPolyDef_18 hS σ β (fun c => Subtype.ext ((h4 _).trans (hσ c))) gt h5
    rw [mvpoly_poly_ideal_mem_lem_34] at h3
    obtain ⟨j', h4⟩ := UniformBounds.ArtinGaloisNs1562.matrix_linear_eq_of_lin_indep_lem_6 j hl (adjoin Ω (range c))
    exact hD Ω F _ _ j' (UniformBounds.ArtinGaloisNs1562.matrix_linear_eq_lem_7468 _ (fg_adjoin_of_finite (finite_range c))) h4 h3
  have deriv_norm_integral_le_lem_2 : ∀ c x, H k (j ∘ z) c (j x) → H k z c x := fun c x => (mvpoly_poly_coeff_eq_lem_106 (j.restrictScalars k)).1
  obtain ⟨φ, p0, p1, p2⟩ := polynomialRingsDef_124 (k := k) (z := z) (c := s * s + s + 1) (x := Sum.elim (Sum.elim (algebraMap Ω R ∘ e) c) fun o : Option _ => o.elim val_fld_6330 z) (by
    rintro ((i | ⟨i, m⟩) | _ | i)
    · obtain ⟨-, -, φ, p, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := D _ (.inr (.inr ⟨i, rfl⟩))
      exact ⟨φ, p, (deriv_norm_integral_le_lem_2 _ _ mvpoly_poly_eq_lem_1986).mono (by omega), (deriv_norm_integral_le_lem_2 s _ (by rw [map_mul]; exact (j.commutes (e i)).symm ▸ polynomial_rings_eq_lem_4406)).mono (by omega)⟩
    · obtain ⟨-, -, φ, p, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := D _ (.inr (.inl ⟨i, rfl⟩))
      have l : s * m + s ≤ s * s + s + 1 := by have := Nat.mul_le_mul_left s m.2.le; omega
      refine ⟨φ₁ ^ (m : ℕ) * φ, mul_ne_zero (pow_ne_zero _ h_mvpoly_poly_hyp_26) p, ((deriv_coeff_nat_deg_le_lem_6 (deriv_norm_integral_le_lem_2 _ _ a1) m).mul (deriv_norm_integral_le_lem_2 _ _ mvpoly_poly_eq_lem_1986)).mono l, (deriv_norm_integral_le_lem_2 _ _ ?_).mono l⟩
      change H k _ _ (j (_ * c (i, m)))
      rw [map_mul, hc, Finset.mul_sum]
      refine (ArtinGaloisNs2080 k (j ∘ z) _).sum_mem fun a _ => ?_
      have := (mvpoly_poly_coeff_eq_lem_106 ((α a).restrictScalars k)).2 ((deriv_coeff_nat_deg_le_lem_6 a2 m).mul polynomial_rings_eq_lem_4406)
      rw [show (α a).restrictScalars k ∘ j ∘ z = j ∘ z from funext fun i => derivMvpolyPolyDef_2 a (z i), mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul j, map_mul] at this
      rw [← derivMvpolyPolyDef_2 a]
      exact this
    · exact ⟨φ₀, schemesCurvesDef_408, h1.mono (by omega), h2.mono (by omega)⟩
    · exact ⟨1, one_ne_zero, fun O _ => (map_one _).trans_le (one_le_pow₀ (UniformBounds.artin_galois_le_lem_100 z O)), (one_mul (z i)).symm ▸ (matrix_linear_eq_lem_13028 i).mono (by omega)⟩)
  have cl : card ((μ ⊕ μ × Fin s) ⊕ Option (Fin q ⊕ κ)) * (s * s + s + 1) ≤ (s + s * s + (s + 1)) * (s * s + s + 1) := Nat.mul_le_mul_right _ (by
    have := Nat.mul_le_mul_right s h_ne_hyp_436
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; omega)
  have p2 := fun i => (p2 i).mono cl
  obtain ⟨d, u, θ, complexAnalyticDef_138, hu, m, core_arithmetic_eq_lem_9912⟩ := complex_analytic_eq_lem_98 (K := adjoin Ω (range c)) ht core_arithmetic_eq_lem_17194 (g := fun i => ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (UniformBounds.ArtinGaloisNs1562.lin_indep_eq_lem_98 _ _ (by rw [← range_comp]; rfl))
  let v := (adjoin Ω (range c)).val.restrictScalars k
  have ex : (fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => (u i : R))) =
      v ∘ fun o => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u) := funext fun o => by rcases o with _ | _ | _ <;> rfl
  have tb := UniformBounds.artin_galois_prop_lem_1352 ht hu
  have core_arithmetic_eq_lem_23704 : q + d ≤ s := by
    have := (tb.1.map' (f := v) v.injective).cardinalMk_le_trdeg
    rw [← hz.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans n
  have := hz.isAlgebraic_field
  have := (matrix_linear_eq_lem_9664 (adjoin k (range z)) ((finite_range z).insert val_fld_6330) top).2
  have t0 : adjoin (adjoin k (range z)) {val_fld_6330} = ⊤ := restrictScalars_injective k (by rw [adjoin_adjoin_left, union_singleton, top, restrictScalars_top])
  obtain ⟨r, χ, abelianHeightsDef_526, coreArithmeticDef_1504, h5, -⟩ := mvpoly_poly_exists_lem_2 h1 schemesCurvesDef_408
  have hb : H k z (s * s + s) (algebraMap _ R r * val_fld_6330) := by rw [coreArithmeticDef_1504, mul_assoc]; exact (h5.mono (Nat.mul_le_mul_left s hs)).mul h2
  obtain ⟨P, P0, coeffDef_30, coreArithmeticDef_660⟩ := mvpoly_poly_exists_of_finrank_lem_4 polynomial_rings_eq_lem_4454 hz hs (gen abelianHeightsDef_526 t0) hb n (x := fun o : Option _ => o.elim val_fld_6330 z) (by rw [Option.range_eq]; exact top)
    (l := v ∘ fun o : Option (Fin q ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u)) (by simpa using core_arithmetic_eq_lem_23704)
    (fun h => (tb.1.option_iff_transcendental θ).1 (h.of_comp v) (tb.isAlgebraic.1 θ)) p0 (p1.mono cl) (by
      rintro (_ | i | i)
      · exact (Submodule.span_le (p := (ArtinGaloisNs2080 k z _).comap ((LinearMap.mulLeft k φ).comp v.toLinearMap))).2 (by
          rintro _ ⟨i | i, rfl⟩
          exacts [p2 (.inl (.inl i)), p2 (.inl (.inr i))]) m
      · exact p2 (.inr (some (.inl i)))
      · obtain ⟨l, e⟩ := complexAnalyticDef_138 i
        exact (congrArg (fun x : adjoin Ω (range c) => H k z _ (φ * x)) e).mp (p2 (.inl (.inr l)))) fun o => p2 (.inr o)
  refine ⟨adjoin Ω (range c), d, u, θ, P, Nat.pos_of_ne_zero ?_, mvpolyPolyDef_420, hu, ?_, P0, ex ▸ coreArithmeticDef_660, Nat.add_le_add core_arithmetic_eq_lem_23704 coeffDef_30⟩
  · rintro rfl
    exact sum_le_lem_288 fun i => ((hu.isEmpty_iff_isAlgebraic.1 inferInstance).1 ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩).algebraMap
  · rw [ex, range_comp, ← adjoin_map, core_arithmetic_eq_lem_9912]
    exact Set.ext fun x => ⟨fun ⟨y, _, e⟩ => e ▸ y.2, fun m => ⟨⟨x, m⟩, trivial, rfl⟩⟩
end UniformPoints2.ArtinGaloisNs1366.Y
