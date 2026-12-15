module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38
import Proofs.PolynomialRings.PolynomialRingsValuesNs2ValuesMvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MeasureTheory MvPolynomial Filter Topology PolynomialRingsValuesNs2

theorem polynomial_rings_eq_lem_760 : IsArtinGaloisEqPred1952 := by
  intro hshift h_step_hyp_7056 g M hM L _ F _ _ ρ s τ σ ε m h_step_hyp_58940 h_step_hyp_260
  obtain ⟨hτ, hε, det_exists_lem_30, log_height_finrank_le_lem_62, himage, hsep⟩ := h_step_hyp_58940
  have h_step_hyp_61424 := polynomial_rings_ne_zero_of_norm_lem_2 hM det_exists_lem_30 hε m
  set IsArtinGaloisExistsPred252 : F := ((m.coeff : mvpolyPolyDef_804 hM ρ) : F) with h_mem_hyp_1680
  set polynomial_rings_eq_lem_7034 : Fin g → F := fun j => ((m.coord j : mvpolyPolyDef_804 hM ρ) : F) with hxF
  set U := mvpolyPolyDef_264 s τ σ ε ρ IsArtinGaloisExistsPred252 ∩ ⋂ j, mvpolyPolyDef_264 s τ σ ε ρ (polynomial_rings_eq_lem_7034 j) with hU
  set absDef_552 : (Fin g → ℂ) → Fin g → ℂ := fun u j => mvpolyPolyDef_604 s τ σ ε ρ (polynomial_rings_eq_lem_7034 j) u with h_fin_place_prod_eq_hyp_2
  set H := mvpolyPolyDef_604 s τ σ ε ρ IsArtinGaloisExistsPred252 with hH
  have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L ×
      MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r : mvpolyPolyDef_804 hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
    intro r
    obtain ⟨d, A, B, -, -, hB, hr, -⟩ := h_step_hyp_260.2 (r : mvpolyPolyDef_804 hM ρ) r.2
    exact ⟨(A, B), hB, hr⟩
  have h_step_hyp_31276 : ∀ r : m.ring,
      ∀ᵐ u, u ∈ mvpolyPolyDef_264 s τ σ ε ρ ((r : mvpolyPolyDef_804 hM ρ) : F) := by
    intro r
    obtain ⟨⟨A, B⟩, hB, hr⟩ := hrep r
    filter_upwards [complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 hB] with u hu
    exact ⟨(A, B), hB, hr, hu⟩
  have h_mem_hyp_2866 : DifferentiableOn ℂ absDef_552 U := differentiableOn_pi.2 fun j u hu =>
    (diff_prop_lem_38 hτ det_exists_lem_30 (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  refine ⟨U, absDef_552, H, ?_, ?_, h_mem_hyp_2866, ?_, ?_, ?_, ?_⟩
  · exact (polynomial_rings_prop_lem_196 hτ _).inter (isOpen_iInter_of_finite fun j => polynomial_rings_prop_lem_196 hτ _)
  · have h_mem_hyp_3656 : ∀ᵐ u, u ∈ U := by
      filter_upwards [h_step_hyp_31276 m.coeff, ae_all_iff.2 fun j => h_step_hyp_31276 (m.coord j)] with u h1 h2
      exact ⟨h1, Set.mem_iInter.2 h2⟩
    exact measure_mono_null (fun u hu => hu.2) (ae_iff.1 h_mem_hyp_3656)
  · exact fun u hu => (diff_prop_lem_38 hτ det_exists_lem_30 hu.1).differentiableWithinAt
  · obtain ⟨CoreArithmeticNs2378, hQf, hf⟩ := mvpoly_poly_ne_zero_lem_24 hτ det_exists_lem_30 (hrep m.coeff)
    choose h_mvpoly_poly_eq_hyp_28 hQx hx using fun j => mvpoly_poly_ne_zero_lem_24 hτ det_exists_lem_30 (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [mvpolyPolyDef_400, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose h_step_hyp_43168 h_supp_sum_mem_hyp_8 h_mem_hyp_98 using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      polynomial_rings_mem_lem_48 hM hτ hshift h_step_hyp_7056 det_exists_lem_30 log_height_finrank_le_lem_62 himage h_step_hyp_260 h_step_hyp_61424 φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ IsMatrixAbsMatrixExistsPred2 τ M ∧ absDef_552 u = z} := fun φ =>
      ⟨h_step_hyp_43168 φ, ⟨⟨(h_mem_hyp_98 φ m.coeff).1, Set.mem_iInter.2 fun j => (h_mem_hyp_98 φ (m.coord j)).1⟩, h_supp_sum_mem_hyp_8 φ⟩,
        funext fun j => (h_mem_hyp_98 φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : h_step_hyp_43168 φ₁ = h_step_hyp_43168 φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(h_mem_hyp_98 φ₁ r).2, (h_mem_hyp_98 φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(h_mem_hyp_98 φ m.coeff).2]
  · obtain ⟨T, hT⟩ := m.ring_fg
    have hgen : ∀ k : (T : Set (mvpolyPolyDef_804 hM ρ)),
        ∃ Q : MvPolynomial (CoreArithmeticNs3768 g M) L,
          (∀ᵐ u, mvpolyPolyDef_88 s τ σ ε Q u ≠ 0) ∧ ∀ u, mvpolyPolyDef_88 s τ σ ε Q u ≠ 0 →
            u ∈ mvpolyPolyDef_264 s τ σ ε ρ ((k : mvpolyPolyDef_804 hM ρ) : F) := by
      intro k
      have hk : (k : mvpolyPolyDef_804 hM ρ) ∈ m.ring := hT ▸ Algebra.subset_adjoin k.2
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := h_step_hyp_260.2 k hk
      exact ⟨B, complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 hB, fun u hu => ⟨(A, B), hB, hr, hu⟩⟩
    choose Q hQ h_eq_hyp_6570 using hgen
    choose R hR h_step_hyp_38272 using fun c : CoreArithmeticNs3768 g M =>
      mvpoly_poly_ne_zero_lem_24 (σ := σ) (ε := ε)
        (k := ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM)))
        hτ det_exists_lem_30 ⟨(X c, X (IsMatrixLinearLtPred38 hM)), h_step_hyp_61424, rfl⟩
    obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_37140⟩ := hsep
    have h_step_hyp_55036 : ∀ᵐ u, (∀ k, mvpolyPolyDef_88 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, mvpolyPolyDef_88 s τ σ ε (R c) u ≠ 0 := by
      filter_upwards [ae_all_iff.2 hQ, ae_all_iff.2 hR] with u h1 h2
      exact ⟨h1, h2⟩
    set N : Set (Fin g → ℂ) := {u | ¬((∀ k, mvpolyPolyDef_88 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, mvpolyPolyDef_88 s τ σ ε (R c) u ≠ 0)} ∪ Z with hN
    have h_step_hyp_48906 : volume N = 0 := measure_union_null (ae_iff.1 h_step_hyp_55036) IsConvexMeasureExistsPred82
    have h_step_hyp_58940 : ∀ u ∉ N, (∀ k, mvpolyPolyDef_88 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, mvpolyPolyDef_88 s τ σ ε (R c) u ≠ 0 := by
      intro u hu
      by_contra h
      exact hu (Set.mem_union_left Z h)
    have hreg : ∀ u ∉ N, ∀ r : m.ring,
        u ∈ mvpolyPolyDef_264 s τ σ ε ρ ((r : mvpolyPolyDef_804 hM ρ) : F) := by
      intro u hu r
      have hr : (r : mvpolyPolyDef_804 hM ρ) ∈ Algebra.adjoin L (T : Set _) := by
        rw [hT]
        exact r.2
      exact polynomial_rings_mem_lem_358 det_exists_lem_30 (fun k hk => h_eq_hyp_6570 ⟨k, hk⟩ u ((h_step_hyp_58940 u hu).1 ⟨k, hk⟩))
        hr
    have h_step_hyp_6472 : volume (absDef_552 '' (N ∩ U)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((h_mem_hyp_2866.mono Set.inter_subset_right).restrictScalars ℝ)
        (measure_mono_null Set.inter_subset_left h_step_hyp_48906)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h_step_hyp_6472] with z hz
    have hnot : ∀ u : {u // u ∈ U ∩ IsMatrixAbsMatrixExistsPred2 τ M ∧ absDef_552 u = z}, u.1 ∉ N :=
      fun u hu => hz ⟨u.1, ⟨hu, u.2.1.1⟩, u.2.2⟩
    let ψ : {u // u ∈ U ∩ IsMatrixAbsMatrixExistsPred2 τ M ∧ absDef_552 u = z} →
        {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      fun u => ⟨polynomialRingsDef_142 det_exists_lem_30 m u.1 (hreg u.1 (hnot u)),
        polynomial_rings_eq_lem_5556 det_exists_lem_30 m u.1 _, fun j => congrFun u.2.2 j⟩
    have hinj : Function.Injective ψ := by
      intro u₁ tensorLiouvilleDef_56 h
      have hφ := congrArg Subtype.val h
      by_contra coeff_ne_zero_of_val_lem
      have hne' : u₁.1 ≠ tensorLiouvilleDef_56.1 := fun h' => coeff_ne_zero_of_val_lem (Subtype.ext h')
      obtain ⟨c, hc⟩ := h_step_hyp_37140 u₁.1 ⟨u₁.2.1.2, fun h' => hnot u₁ (Or.inr h')⟩
        tensorLiouvilleDef_56.1 ⟨tensorLiouvilleDef_56.2.1.2, fun h' => hnot tensorLiouvilleDef_56 (Or.inr h')⟩ hne'
      apply hc
      rw [(h_step_hyp_38272 c u₁.1 ((h_step_hyp_58940 u₁.1 (hnot u₁)).2 c)).eq_of_nhds,
        (h_step_hyp_38272 c tensorLiouvilleDef_56.1 ((h_step_hyp_58940 tensorLiouvilleDef_56.1 (hnot tensorLiouvilleDef_56)).2 c)).eq_of_nhds]
      exact congrArg (fun φ : m.ring →+* ℂ => φ ⟨IsDiffMatrixMatrixEventuallyPred hM ρ c, h_step_hyp_260.1 c⟩) hφ
    refine le_trans (le_of_eq (tsum_congr fun u => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2)
    rfl

end Arithmetic2.AbelianHeights
