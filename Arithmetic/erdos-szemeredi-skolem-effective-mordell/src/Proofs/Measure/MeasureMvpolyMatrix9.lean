module
public import Proofs.Measure.MeasureGaloisIntermediateField
import Proofs.Measure.MeasureIntermediateFieldMvpolyEq
import Proofs.Measure.MeasurableMeasureIntegralLe7
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MeasureTheory MvPolynomial Filter Topology MeasureIntermediateFieldNs

theorem aux_lem_3621 : auxDef_12349 := by
  intro hshift h_step_6180 g M hM L _ F _ _ ρ s τ σ ε m h_step_52168 h_step_206
  obtain ⟨hτ, hε, aux_sym_5181, aux_sym_8683, himage, hsep⟩ := h_step_52168
  have h_step_54353 := ne_zero_of_ring_hom_norm_lem hM aux_sym_5181 hε m
  set aux_sym_5389 : F := ((m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) with h_step_20863
  set aux_sym_10451 : Fin g → F := fun j => ((m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) with hxF
  set U := auxDef_2459 s τ σ ε ρ aux_sym_5389 ∩ ⋂ j, auxDef_2459 s τ σ ε ρ (aux_sym_10451 j) with hU
  set aux_sym_10491 : (Fin g → ℂ) → Fin g → ℂ := fun u j => mvpolyMatrixRingHomDef_15 s τ σ ε ρ (aux_sym_10451 j) u with h_step_35875
  set H := mvpolyMatrixRingHomDef_15 s τ σ ε ρ aux_sym_5389 with hH
  have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (aux_sym_10374 g M) L ×
      MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
    intro r
    obtain ⟨d, A, B, -, -, hB, hr, -⟩ := h_step_206.2 (r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) r.2
    exact ⟨(A, B), hB, hr⟩
  have h_step_27598 : ∀ r : m.ring,
      ∀ᵐ u, u ∈ auxDef_2459 s τ σ ε ρ ((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) := by
    intro r
    obtain ⟨⟨A, B⟩, hB, hr⟩ := hrep r
    filter_upwards [ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 hB] with u hu
    exact ⟨(A, B), hB, hr, hu⟩
  have h_step_37235 : DifferentiableOn ℂ aux_sym_10491 U := differentiableOn_pi.2 fun j u hu =>
    (complex_deriv_of_ring_hom_lem hτ aux_sym_5181 (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  refine ⟨U, aux_sym_10491, H, ?_, ?_, h_step_37235, ?_, ?_, ?_, ?_⟩
  · exact (aux_lem_3258 hτ _).inter (isOpen_iInter_of_finite fun j => aux_lem_3258 hτ _)
  · have h_step_46966 : ∀ᵐ u, u ∈ U := by
      filter_upwards [h_step_27598 m.coeff, ae_all_iff.2 fun j => h_step_27598 (m.coord j)] with u h1 h2
      exact ⟨h1, Set.mem_iInter.2 h2⟩
    exact measure_mono_null (fun u hu => hu.2) (ae_iff.1 h_step_46966)
  · exact fun u hu => (complex_deriv_of_ring_hom_lem hτ aux_sym_5181 hu.1).differentiableWithinAt
  · obtain ⟨aux_sym_6353, hQf, hf⟩ := mvpoly_nhds_ne_zero_of_ring_hom_lem hτ aux_sym_5181 (hrep m.coeff)
    choose h_step_24266 hQx hx using fun j => mvpoly_nhds_ne_zero_of_ring_hom_lem hτ aux_sym_5181 (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [mvpolyMatrixDetDef_8, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose h_step_38111 h_step_41377 h_step_1129 using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      eq_of_ring_hom_alg_hom_lem_9 hM hτ hshift h_step_6180 aux_sym_5181 aux_sym_8683 himage h_step_206 h_step_54353 φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ matrixComplexDef_210 τ M ∧ aux_sym_10491 u = z} := fun φ =>
      ⟨h_step_38111 φ, ⟨⟨(h_step_1129 φ m.coeff).1, Set.mem_iInter.2 fun j => (h_step_1129 φ (m.coord j)).1⟩, h_step_41377 φ⟩,
        funext fun j => (h_step_1129 φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : h_step_38111 φ₁ = h_step_38111 φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(h_step_1129 φ₁ r).2, (h_step_1129 φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(h_step_1129 φ m.coeff).2]
  · obtain ⟨T, hT⟩ := m.fld_143
    have hgen : ∀ k : (T : Set (intermediateFieldMvpolyAlgHomDef_5 hM ρ)),
        ∃ Q : MvPolynomial (aux_sym_10374 g M) L,
          (∀ᵐ u, mvpolyMatrixRingHomDef_3 s τ σ ε Q u ≠ 0) ∧ ∀ u, mvpolyMatrixRingHomDef_3 s τ σ ε Q u ≠ 0 →
            u ∈ auxDef_2459 s τ σ ε ρ ((k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) := by
      intro k
      have hk : (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ∈ m.ring := hT ▸ Algebra.subset_adjoin k.2
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := h_step_206.2 k hk
      exact ⟨B, ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 hB, fun u hu => ⟨(A, B), hB, hr, hu⟩⟩
    choose Q hQ h_step_37700 using hgen
    choose R hR h_step_33797 using fun c : aux_sym_10374 g M =>
      mvpoly_nhds_ne_zero_of_ring_hom_lem (σ := σ) (ε := ε)
        (k := ρ (X c) / ρ (X (aux_sym_5276 hM)))
        hτ aux_sym_5181 ⟨(X c, X (aux_sym_5276 hM)), h_step_54353, rfl⟩
    obtain ⟨Z, aux_sym_5944, h_step_32800⟩ := hsep
    have h_step_48722 : ∀ᵐ u, (∀ k, mvpolyMatrixRingHomDef_3 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, mvpolyMatrixRingHomDef_3 s τ σ ε (R c) u ≠ 0 := by
      filter_upwards [ae_all_iff.2 hQ, ae_all_iff.2 hR] with u h1 h2
      exact ⟨h1, h2⟩
    set N : Set (Fin g → ℂ) := {u | ¬((∀ k, mvpolyMatrixRingHomDef_3 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, mvpolyMatrixRingHomDef_3 s τ σ ε (R c) u ≠ 0)} ∪ Z with hN
    have h_step_43274 : volume N = 0 := measure_union_null (ae_iff.1 h_step_48722) aux_sym_5944
    have h_step_52168 : ∀ u ∉ N, (∀ k, mvpolyMatrixRingHomDef_3 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, mvpolyMatrixRingHomDef_3 s τ σ ε (R c) u ≠ 0 := by
      intro u hu
      by_contra h
      exact hu (Set.mem_union_left Z h)
    have hreg : ∀ u ∉ N, ∀ r : m.ring,
        u ∈ auxDef_2459 s τ σ ε ρ ((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) := by
      intro u hu r
      have hr : (r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ∈ Algebra.adjoin L (T : Set _) := by
        rw [hT]
        exact r.2
      exact mem_of_ring_hom_complex_lem_15 aux_sym_5181 (fun k hk => h_step_37700 ⟨k, hk⟩ u ((h_step_52168 u hu).1 ⟨k, hk⟩))
        hr
    have h_step_5657 : volume (aux_sym_10491 '' (N ∩ U)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((h_step_37235.mono Set.inter_subset_right).restrictScalars ℝ)
        (measure_mono_null Set.inter_subset_left h_step_43274)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h_step_5657] with z hz
    have hnot : ∀ u : {u // u ∈ U ∩ matrixComplexDef_210 τ M ∧ aux_sym_10491 u = z}, u.1 ∉ N :=
      fun u hu => hz ⟨u.1, ⟨hu, u.2.1.1⟩, u.2.2⟩
    let ψ : {u // u ∈ U ∩ matrixComplexDef_210 τ M ∧ aux_sym_10491 u = z} →
        {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      fun u => ⟨ringHomComplexDef_10 aux_sym_5181 m u.1 (hreg u.1 (hnot u)),
        alg_hom_eq_of_ring_hom_complex_lem_7 aux_sym_5181 m u.1 _, fun j => congrFun u.2.2 j⟩
    have hinj : Function.Injective ψ := by
      intro u₁ aux_sym_2424 h
      have hφ := congrArg Subtype.val h
      by_contra aux_sym_8036
      have hne' : u₁.1 ≠ aux_sym_2424.1 := fun h' => aux_sym_8036 (Subtype.ext h')
      obtain ⟨c, hc⟩ := h_step_32800 u₁.1 ⟨u₁.2.1.2, fun h' => hnot u₁ (Or.inr h')⟩
        aux_sym_2424.1 ⟨aux_sym_2424.2.1.2, fun h' => hnot aux_sym_2424 (Or.inr h')⟩ hne'
      apply hc
      rw [(h_step_33797 c u₁.1 ((h_step_52168 u₁.1 (hnot u₁)).2 c)).eq_of_nhds,
        (h_step_33797 c aux_sym_2424.1 ((h_step_52168 aux_sym_2424.1 (hnot aux_sym_2424)).2 c)).eq_of_nhds]
      exact congrArg (fun φ : m.ring →+* ℂ => φ ⟨auxDef_13540 hM ρ c, h_step_206.1 c⟩) hφ
    refine le_trans (le_of_eq (tsum_congr fun u => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2)
    rfl

end aux_sym_5167.aux_sym_6953
