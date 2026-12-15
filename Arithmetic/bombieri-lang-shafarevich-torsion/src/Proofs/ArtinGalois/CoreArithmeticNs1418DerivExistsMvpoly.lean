import Proofs.MatrixLinear.MatrixLinearNs20FinrankSubset
import Proofs.PolynomialRings.PolynomialRingsNs1114PolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418
open MatrixLinearNs2372 Matrix Complex MvPolynomial PolynomialRingsNs1114
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem deriv_exists_of_mvpoly_poly_lem_14 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.ArtinGaloisStruct628 X (F.polynomial_rings_iff_lem_218 θ)) {V : Set A}
    (hV : F.Closed2 X (F.polynomial_rings_iff_lem_218 θ) V) : ∃ δ D K, FinitelyGeneratedOfDegree D K ∧ PolynomialRingsNs2300 X θ K δ V := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨_, ⟨s, hs, rfl⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := hN.wf {Y | ∃ s : Finset (A → ℂ), ↑s ⊆ T ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, by simp, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  choose k P h1 _ h3 using fun f : s => hT (hs f.2)
  obtain ⟨r, e, b, hb, H⟩ := MatrixLinearNs20.finrank_subset_lem (Finset.univ.biUnion fun f => (P f).coeffs)
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  refine ⟨Finset.univ.sup k, _, _, ⟨r, b, _, hb, a1, a2, rfl⟩, Set.range P, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨⟨k f, Finset.le_sup (Finset.mem_univ f), h1 f⟩, fun m => ?_⟩
    by_cases h0 : (P f).coeff m = 0
    · rw [h0]
      exact IntermediateField.zero_mem _
    · exact IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, coeff_mem_coeffs m h0⟩)
  · ext τ
    refine and_congr_right fun hτ => ⟨?_, fun h f hf => ?_⟩
    · rintro h _ ⟨f, rfl⟩
      exact (congrFun (h3 f) τ).symm.trans (h f (hs f.2))
    · exact (artin_galois_exists_of_submodule_matrix_lem ⟨insert f s, by simpa [Set.insert_subset_iff, hf] using hs, rfl⟩
        (fun x hx => ⟨hx.1, fun f' hf' => hx.2 f' (Finset.mem_insert_of_mem hf')⟩)
        ⟨hτ, fun f' hf' => (congrFun (h3 ⟨f', hf'⟩) τ).trans (h _ ⟨_, rfl⟩)⟩).2 f (Finset.mem_insert_self f s)

theorem artin_galois_prop_lem_2592 (f : SchemesCurvesNs450) {M N : ℕ} {𝒯} {c C ω : ℝ} (hl : ConvexMeasureCellNs8 g M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : Over Γ M)
    (h_step_hyp_26672 : ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)) (hS : MatrixLinearNs1524 g c C) {S : Set (ArtinGaloisNs1088 g)} (h : IsMatrixLinearExistsPred94 M S N)
    (hω : C * N ^ 2 ≤ ω) : IsSubmoduleAbsExistsPred56 Γ ω (abelian_heights_le_lem_94 Γ S) := by
  obtain ⟨𝔥, τ, hA, hD, rfl⟩ := h
  obtain ⟨γ, hγ⟩ := h_step_hyp_26672 τ hA.1
  obtain ⟨hcj, -, h_prod_mem_hyp_4⟩ := f.val_fld_6048 g _ ((f.val_fld_4024 g).2.1 γ).1
  obtain ⟨h_step_hyp_41076, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_prod_mem_hyp_4 𝔥 h_step_hyp_41076 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hτ τ hA.1
  rw [← funext ((f.val_fld_4024 g).1 γ.1)] at hadm hws
  obtain ⟨h_step_hyp_32212, hdom, -⟩ := (f.val_fld_6634 g _).2.1 h_step_hyp_41076 (hadm hA)
  have hD' := hden γ rfl N hD
  obtain ⟨v, hb, core_arithmetic_eq_lem_15176⟩ := hS h_step_hyp_41076 _ N hγ h_step_hyp_32212 hD'
  have hs : ∀ (q : artinGaloisDef_1040 g × artinGaloisDef_1040 g) i j, matrix_linear_exists_lem_20 v (single q.1 q.2 1) i j = v (i, j) q := fun q i j => by
    rw [matrix_linear_exists_lem_20, Matrix.of_apply, Finset.sum_eq_single q (fun q' _ h => by
      rw [single_apply_of_ne _ _ _ _ _ fun h' => h (Prod.ext h'.1.symm h'.2.symm), mul_zero]) (by simp)]
    simp
  refine ⟨γ⁻¹, h_step_hyp_41076, ?_, fun A hA' => ?_⟩
  · rw [polynomial_rings_eq_lem_7456 f.val_fld_4024 hl hΓ fun _ h => h.1, hdom, ← hws, ← ((f.val_fld_6634 g τ).2.1 𝔥 hA).2.1, Set.image_image,
      Set.image_congr fun x hx => core_arithmetic_eq_lem_17706 f.val_fld_4024 γ hx.1, Set.image_id']
  · have h1 := ((f.val_fld_1194 g h_step_hyp_41076 _ h_step_hyp_32212).2.2.2.2.2 N v ⟨hD'.1, core_arithmetic_eq_lem_15176⟩).2.1 (toR A) (Submodule.subset_span ⟨A, hA', rfl⟩)
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hD'.1.ne'
    have e : A = ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, (A q.1 q.2 / N) • combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v (single q.1 q.2 1)) := by
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [matrix_linear_exists_lem_20, toR, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h2
      have h3 : ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, (v (i, j) q : ℚ) * A q.1 q.2 = N * A i j := by exact_mod_cast h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, combinatoricsGraphDef_32, Matrix.map_apply, hs, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div,
        mul_comm (A _ _), h3]
      rw [mul_div_cancel_left₀ _ hN]
    rw [e]
    refine sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(core_arithmetic_eq_lem_15176 _).1, _, rfl, fun i j => ?_⟩)
    rw [hs]
    exact (hb _ _).trans hω

end CoreArithmeticNs1418
