import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2782

open Arithmetic2.CoreArithmeticNs3662 IntermediateField Module Cardinal

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]

omit [Algebra ℂ Ω] in
theorem polynomial_rings_exists_lem_450 : ∃ x : F, Transcendental Ω x := by
  obtain ⟨x, hx, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := Ω) (F := F)
  exact ⟨x, hx⟩

omit [Algebra ℂ Ω] in
theorem artin_galois_prop_lem_1942 (i : Ω →+* Ω) (j : F ≃+* F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (i c)) : MatrixLinearNs2546 i j.toRingHom := by
  obtain ⟨x, hx⟩ := polynomial_rings_exists_lem_450 (Ω := Ω) (F := F)
  refine ⟨hj, ?_, ⟨j.symm x, by simpa using hx⟩⟩
  exact eq_top_iff.2 fun y _ => subset_adjoin _ _ ⟨j.symm y, by simp⟩

theorem artin_galois_eq_lem_5672 {μ : Ω} (hμ : μ ∈ absDef_170 Ω F) (σ : Ω ≃ₐ[ℂ] Ω) (hσ : ConvexMeasureNs16 F (σ : Ω → Ω)) :
    σ μ = μ := by
  have := MatrixLinearNs232.val_fld_182 (k := Ω) (F := F)
  obtain ⟨j, hj⟩ := hσ
  exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingEquiv.refl F).toRingHom j.toRingHom
    (artin_galois_prop_lem_1942 _ (RingEquiv.refl F) fun _ => rfl) (artin_galois_prop_lem_1942 _ j hj)).symm

theorem fin_place_abs_le_lem (h_step_hyp_6276 : IsTendstoExistsPred6) (hS : PolynomialRingsStruct174) :
    ∃ s : Finset Ω, absDef_170 Ω F ≤ adjoin ℂ (s : Set Ω) := by
  have := MatrixLinearNs232.val_fld_182 (k := Ω) (F := F)
  obtain ⟨s, hs⟩ := h_step_hyp_6276 Ω F 0
  refine ⟨s, fun μ hμ => (hS ℂ Ω (absDef_170 Ω F) (adjoin ℂ (s : Set Ω))).2 inferInstance μ fun σ => ?_⟩
  obtain ⟨j, hj, -⟩ := hs σ.toRingEquiv fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
  exact artin_galois_eq_lem_5672 hμ (σ.restrictScalars ℂ) ⟨j, hj⟩

omit [Algebra ℂ Ω] in
theorem zmod_eq_of_lin_indep_lem_2 (hL : LinearRecurrenceNs64) : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx⟩ := polynomial_rings_exists_lem_450 (Ω := Ω) (F := F)
  obtain ⟨D, hD⟩ := hL.val_fld_2444 Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

omit [Algebra ℂ Ω] in
theorem finrank_eq_lem_348 (hL : LinearRecurrenceNs64) (X : Frame Ω F) (hg : 2 ≤ genus Ω F) :
    FiniteDimensional Ω (X.R 2 0) ∧ finrank Ω (X.R 2 0) = 3 * genus Ω F - 3 := by
  have IsPolyCoeffNatDegLePred6 : ((2 : ℤ) • X.K + 0 : SchemesCurvesNs8 Ω F).deg_ne_lem = 2 * (2 * (genus Ω F : ℤ) - 2) := by
    rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, hL.val_fld_2456 Ω F X]
  refine ⟨hL.val_fld_3990 Ω F _, ?_⟩
  have h := hL.val_fld_3828 Ω F ((2 : ℤ) • X.K + 0) (by rw [IsPolyCoeffNatDegLePred6]; omega)
  rw [IsPolyCoeffNatDegLePred6] at h
  change finrank Ω (matrixDef_200 Ω ((2 : ℤ) • X.K + 0)) = _
  omega

theorem polynomial_rings_eq_lem_2502 (hD : IsDerivSumExistsPred4) {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) :
    ∃ d : Fin n → Derivation ℤ Ω Ω, (∀ i, PolynomialRingsChainNs4 (d i)) ∧
      ∀ i j, d i (μ j) = if j = i then 1 else 0 := by
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℂ) hμ.to_subtype_range
  classical
  have key : ∀ i, ∃ d' : Derivation ℤ Ω Ω, PolynomialRingsChainNs4 d' ∧ ∀ j, d' (μ j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨d', ⟨h0, h1⟩, -⟩ := (hD ℂ Ω).1 t (↑) ht 0 fun b => if (b : Ω) = μ i then 1 else 0
    refine ⟨d', fun c => by simpa using h0 c, fun j => ?_⟩
    rw [show μ j = ((⟨μ j, hst ⟨j, rfl⟩⟩ : t) : Ω) from rfl, h1]
    simp [hμ.injective.eq_iff, eq_comm]
  choose d hd using key
  exact ⟨d, fun i => (hd i).1, fun i j => (hd i).2 j⟩

theorem card_le_of_matrix_lem_2 (hL : LinearRecurrenceNs64) (hP : MatrixLinearStruct8) (hD : IsDerivSumExistsPred4) (h_step_hyp_61964 : ConvexMeasureNs1152) (hg : 2 ≤ genus Ω F)
    {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) (hM : ∀ i, μ i ∈ absDef_170 Ω F) :
    n ≤ 3 * genus Ω F - 3 := by
  obtain ⟨X⟩ := zmod_eq_of_lin_indep_lem_2 (Ω := Ω) (F := F) hL
  obtain ⟨hfin, hrank⟩ := finrank_eq_lem_348 hL X hg
  obtain ⟨-, θ, -, hθ, -, -⟩ := hP Ω F X
  obtain ⟨d, matrixLinearDef_1242, h_sum_hyp_218⟩ := polynomial_rings_eq_lem_2502 hD μ hμ
  by_contra hn
  have hli : ¬ LinearIndependent Ω (fun i => θ (d i)) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_linearMap, hrank, finrank_self] at this
    simp at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : Flat F (∑ j, c j • d j) := (hθ _).1 (by simpa [map_sum, map_smul] using hc)
  have h_step_hyp_622 : PolynomialRingsChainNs4 (∑ j, c j • d j) := fun z => by
    simp [matrixLinearDef_1242 _ z]
  have := h_step_hyp_61964 Ω F hg _ h_step_hyp_622 matrix_linear_exists_of_mvpoly_poly_lem_80 (μ i) (hM i)
  simp [h_sum_hyp_218] at this
  exact hi this

theorem mvpoly_poly_le_lem_284 (hL : LinearRecurrenceNs64) (hP : MatrixLinearStruct8) (hD : IsDerivSumExistsPred4) (h_step_hyp_61964 : ConvexMeasureNs1152) (hg : 2 ≤ genus Ω F) :
    Algebra.trdeg ℂ (absDef_170 Ω F) ≤ (3 * genus Ω F - 3 : ℕ) := by
  have : FaithfulSMul ℂ (absDef_170 Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ℂ _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (absDef_170 Ω F)
  rw [← hs.cardinalMk_eq_trdeg]
  by_contra h
  have h' : #(Fin (3 * genus Ω F - 3 + 1)) ≤ #s := by
    rw [mk_fin, Nat.cast_succ, ← succ_natCast]
    exact Order.succ_le_of_lt (not_le.1 h)
  obtain ⟨e⟩ := (le_def _ _).1 h'
  have hind := (hs.1.comp e e.injective).map' (f := (absDef_170 Ω F).val) Subtype.val_injective
  have := card_le_of_matrix_lem_2 hL hP hD h_step_hyp_61964 hg _ hind fun i => (e i : absDef_170 Ω F).2
  omega

end ArtinGaloisNs2782

theorem artin_galois_eq_lem_6804 : IsPolynomialRingsEqPred914 := by
  intro hL hP hD h_step_hyp_6276 _ h_step_hyp_61964 hS Ω F _ _ _ _ _ hg
  obtain ⟨s, hs⟩ := ArtinGaloisNs2782.fin_place_abs_le_lem (Ω := Ω) (F := F) h_step_hyp_6276 hS
  exact ⟨(hS ℂ Ω _ _).1 hs ⟨s, rfl⟩, ArtinGaloisNs2782.mvpoly_poly_le_lem_284 hL hP hD h_step_hyp_61964 hg⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
