module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.PolynomialRings.ArtinGaloisNs1264TensorLiouvilleIff
public import Proofs.ArtinGalois.ArtinGaloisNs1264ArtinGaloisIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial PolynomialRingsNs1216

theorem artin_galois_eq_lem_730 : ArtinGaloisNs1264 := by
  intro S H hH
  classical
  obtain ⟨d, L, _, _, _, _, W, b, y, hb, hy, hW, h_tot_deg_le_hyp_12, hd⟩ :=
    ArtinGaloisNs1264.ArtinGaloisStruct328 S (H : Set (S.G.CoreArithmeticNs62 S.E)) H.zero_mem
  have coeff_ne_zero_of_val_lem : (S.abelianHeightsDef_224 W).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h1 : S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 W) W := (MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_iff_lem_322 S W W).2 fun _ _ _ h => h
    rw [hem] at h1
    have h2 := h1 (X b) 1 (isHomogeneous_X S.E b) (by simp)
    obtain ⟨u, hu, hrep⟩ := hy.artin_galois_ne_zero_lem_280 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 W)
    rw [hrep] at h2
    simp [hb.2.1, hu] at h2
  obtain ⟨p₀, hp₀⟩ := coeff_ne_zero_of_val_lem
  have h_mem_hyp_2828 : p₀ ∈ H := ArtinGaloisNs1264.artin_galois_mem_lem_658 S hH hW hp₀
  set Z := W + S.const L (-p₀) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) Z := ArtinGaloisNs1264.polynomial_rings_prop_lem_1886 S H hW (H.neg_mem h_mem_hyp_2828)
  have h0 : (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 Z := by
    have h := MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_prop_lem_350 S hp₀ (-p₀)
    rwa [show S.const S.E (-p₀) = -p₀ from S.G.matrix_linear_eq_lem_228 S.homogeneous (-p₀), add_neg_cancel] at h
  obtain ⟨b', y', hb', hy'⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous Z
  have h_step_hyp_33460 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y')) := by
    obtain ⟨b'', v, h_eq_hyp_5382, core_arithmetic_eq_lem_15176⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (-W)
    have e1 := ArtinGaloisNs2386.artin_galois_le_lem_1848 (E := S.E) S.G S.homogeneous core_arithmetic_eq_lem_15176 0
      (by rw [map_zero, zero_sub, neg_neg]; exact hy) hb.2.1
    have hv' : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z).ConvexMeasureNs74 v := by
      have : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z = -W := by
        rw [h_step_hyp_32496]
        show S.const L (-p₀) - (W + S.const L (-p₀)) = -W
        abel
      rw [this]
      exact core_arithmetic_eq_lem_15176
    exact h_tot_deg_le_hyp_12.trans (e1.trans (ArtinGaloisNs2386.artin_galois_le_lem_1848 (E := S.E) S.G S.homogeneous hy' (-p₀) hv' h_eq_hyp_5382.2.1))
  have hsub : ∀ z ∈ S.abelianHeightsDef_224 Z, ∀ w ∈ S.abelianHeightsDef_224 Z, ∀ c ∈ S.abelianHeightsDef_224 Z, z + w - c ∈ S.abelianHeightsDef_224 Z := fun z hz w hw c hc =>
    ArtinGaloisNs1264.artin_galois_prop_lem_564 S H hH hd IsConvexMeasureExistsPred82 hy' hb' h_step_hyp_33460 IsConvexMeasureExistsPred82 hz hw hc
  let H₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E) :=
    { carrier := S.abelianHeightsDef_224 Z
      zero_mem' := h0
      add_mem' := fun {a c} ha hc => by simpa using hsub a ha c hc 0 h0
      neg_mem' := fun {a} ha => by simpa using hsub 0 h0 0 h0 a ha }
  have h_step_hyp_334 : S.abelianHeightsDef_224 Z = H₀ := rfl
  obtain ⟨K₀, P₀, hgen, mvpoly_poly_coeff_eq_lem_106⟩ := MatrixLinearNs708.ArtinGaloisNs1294.core_arithmetic_exists_lem_110 S Z
  refine ⟨H₀, fun p hp => ArtinGaloisNs1264.artin_galois_mem_lem_658 S hH IsConvexMeasureExistsPred82 hp, ?_,
    ArtinGaloisNs1264.artin_galois_prop_lem_512 S H hH hd IsConvexMeasureExistsPred82 hy' hb' h_step_hyp_33460 H₀ h_step_hyp_334, K₀, inferInstance, inferInstance,
    inferInstance, inferInstance, P₀, hgen, ?_⟩
  · obtain ⟨n, C, hcov, hC⟩ := ArtinGaloisNs1264.core_arithmetic_prop_lem_2340 S (H : Set (S.G.CoreArithmeticNs62 S.E))
    have h_le_hyp_9776 : ∀ j, ∀ c ∈ C j, c ∈ H := fun j c hc => by
      obtain ⟨K, _, _, _, _, η, hη, h_step_hyp_45686⟩ := hC j
      exact ArtinGaloisNs1264.artin_galois_mem_lem_658 S hH hη (h_step_hyp_45686 ▸ hc)
    have h_eq_hyp_8466 : ∀ j, ∀ w ∈ C j, ∀ c ∈ C j, w - c ∈ H₀ := fun j w hw c hc => by
      obtain ⟨K, _, _, _, _, η, hη, h_step_hyp_45686⟩ := hC j
      rw [h_step_hyp_45686] at hw hc
      have := ArtinGaloisNs1264.artin_galois_prop_lem_564 S H hH hd IsConvexMeasureExistsPred82 hy' hb' h_step_hyp_33460 hη h0 hw hc
      rwa [zero_add] at this
    let f : Fin n → ↥H ⧸ H₀.addSubgroupOf H := fun j =>
      if h : (C j).Nonempty then QuotientAddGroup.mk ⟨h.some, h_le_hyp_9776 j _ h.some_mem⟩ else 0
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨j, hj⟩ := hcov p p.2
      have coeff_ne_zero_of_val_lem : (C j).Nonempty := ⟨p, hj⟩
      refine ⟨j, ?_⟩
      simp only [f, dif_pos coeff_ne_zero_of_val_lem]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have := h_eq_hyp_8466 j p hj coeff_ne_zero_of_val_lem.some coeff_ne_zero_of_val_lem.some_mem
      simpa [neg_add_eq_sub] using this
    haveI : Finite (↥H ⧸ H₀.addSubgroupOf H) := Finite.of_surjective f hf
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · rw [← MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_eq_lem_944 S K₀.val P₀, mvpoly_poly_coeff_eq_lem_106]; exact h_step_hyp_334

end Corollaries.LogCotangent
