import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

open IntermediateField in
theorem artin_galois_prop_lem_242 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}
    (h : IsDerivCoeffExistsPred2 k t) : IsDerivCoeffExistsPred2 k t⁻¹ := by
  have e : k⟮t⁻¹⟯ = k⟮t⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t))) ?_
    refine IntermediateField.adjoin_simple_le_iff.2 ?_
    have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)
    rwa [inv_inv] at this
  refine ⟨fun ha => h.1 (IsAlgebraic.inv_iff.1 ha), ?_⟩
  rw [e]
  exact h.2

open KaehlerDifferential in
theorem artin_galois_eq_lem_3238 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} (ht : t ≠ 0)
    (s : K) : (t ^ 2 * s) • D k K t⁻¹ = -(s • D k K t) := by
  rw [Derivation.leibniz_inv, smul_smul, mul_neg, neg_smul]
  congr 2
  field_simp

open IntermediateField KaehlerDifferential Module in
theorem finrank_eq_lem_132 : IsCoreArithmeticEqPred234 := by
  unfold IsCoreArithmeticEqPred234 FinrankStruct116
  intro h_step_hyp_9082 h_step_hyp_3012 h_step_hyp_26658 h_eq_hyp_3614 h_step_hyp_13192 val_fld_256 k K _ _ _ _
  have two : IsFunctionField k K → FiniteDimensional k (core_arithmetic_eq_lem_2900 k K) ∧
      ∀ A B : Subalgebra k K, CoreArithmeticNs150 A B →
        FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (core_arithmetic_eq_lem_2900 k K) := by
    intro hF
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := h_step_hyp_9082 k K hF.1
    have h_ne_hyp_304 : Transcendental k t := ht.1
    have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => h_ne_hyp_304 (h ▸ isAlgebraic_zero)
    let f : K →ₗ[k] Ω[K⁄k] :=
      { toFun := fun s => s • D k K t
        map_add' := fun a b => add_smul a b _
        map_smul' := fun c a => by simp only [RingHom.id_apply]; exact smul_assoc c a _ }
    let e : K ≃ₗ[k] Ω[K⁄k] := LinearEquiv.ofBijective f (hbij t ht)
    let N : Submodule k K := (core_arithmetic_eq_lem_2900 k K).comap (e : K →ₗ[k] Ω[K⁄k])
    have hmem : ∀ s, s ∈ N ↔ TorusFourierNs6 k t s ∧ TorusFourierNs6 k t⁻¹ (t ^ 2 * s) := by
      intro s
      rw [val_fld_256 k K hF.1 t s ht, val_fld_256 k K hF.1 t⁻¹ _ (artin_galois_prop_lem_242 ht)]
      simp only [N, e, f, Submodule.mem_comap, core_arithmetic_eq_lem_2900, Submodule.mem_iInf,
        artin_galois_eq_lem_3238 matrix_linear_exists_lem_1318, neg_mem_iff, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h => ⟨fun W hW _ => h W hW, fun W hW _ => h W hW⟩,
        fun h W hW => (W.mem_or_inv_mem t).elim (h.1 W hW) (h.2 W hW)⟩
    obtain ⟨φ⟩ := h_step_hyp_13192 k K hF.1 t N ht hmem
    have hfin : FiniteDimensional k (H (convex_measure_eq_lem_122 k t) (convex_measure_eq_lem_122 k t⁻¹)) :=
      (h_eq_hyp_3614 k K hF.1 hF t h_ne_hyp_304).1
    let Ψ : core_arithmetic_eq_lem_2900 k K ≃ₗ[k] Module.Dual k (H (convex_measure_eq_lem_122 k t) (convex_measure_eq_lem_122 k t⁻¹)) :=
      (e.ofSubmodules N (core_arithmetic_eq_lem_2900 k K)
        (Submodule.map_comap_eq_of_surjective e.surjective _)).symm.trans φ
    have hreg : FiniteDimensional k (core_arithmetic_eq_lem_2900 k K) := Ψ.symm.finiteDimensional
    have hrank : finrank k (core_arithmetic_eq_lem_2900 k K) = finrank k (H (convex_measure_eq_lem_122 k t) (convex_measure_eq_lem_122 k t⁻¹)) :=
      Ψ.finrank_eq.trans Subspace.dual_finrank_eq
    refine ⟨hreg, fun A B hAB => ?_⟩
    obtain ⟨ψ⟩ := h_step_hyp_26658 k K hF.1 A B _ _ hAB (h_step_hyp_3012 k K hF.1 t h_ne_hyp_304).1
    exact ⟨ψ.symm.finiteDimensional, ψ.finrank_eq.trans hrank.symm⟩
  refine ⟨fun g => ⟨fun hg => ?_, fun hg => ?_⟩, two⟩
  · obtain ⟨⟨φ, hφ⟩, core_arithmetic_eq_lem_7230⟩ := hg
    obtain ⟨hφt, h_ne_zero_hyp_570, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core_arithmetic_eq_lem_7230 φ hφ
    have hF : IsFunctionField k K := by
      refine ⟨⟨φ, hφt, h_ne_zero_hyp_570⟩, fun x hx => ?_⟩
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      refine (core_arithmetic_eq_lem_7230 x fun hx' => ?_).1 hx
      obtain ⟨c, hc⟩ := RingHom.mem_range.1 hx'
      exact coeff_ne_zero_of_val_lem c hc
    refine ⟨hF, ?_⟩
    obtain ⟨_, hH⟩ := (two hF).2 _ _ (h_step_hyp_3012 k K hF.1 φ hφt).1
    obtain ⟨m, hm⟩ := ((h_eq_hyp_3614 k K hF.1 hF φ hφt).2.and matrix_linear_eq_of_mvpoly_poly_lem_12).exists
    exact hH.symm.trans (Nat.add_left_cancel (hm.1.trans hm.2.symm))
  · obtain ⟨hF, hr⟩ := hg
    obtain ⟨-, hAB⟩ := two hF
    obtain ⟨t, h_ne_hyp_304, -⟩ := hF.1
    have norm_sum_eq_lem_28 : ∀ φ : K, φ ∉ (algebraMap k K).range → Transcendental k φ :=
      fun φ hφ ha => by
      obtain ⟨c, hc⟩ := hF.2 φ ha
      exact hφ (RingHom.mem_range.2 ⟨c, hc⟩)
    refine ⟨⟨t, fun ht => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨c, hc⟩ := RingHom.mem_range.1 ht
      exact h_ne_hyp_304 (by rw [← hc]; exact isAlgebraic_algebraMap c)
    · have hφt := norm_sum_eq_lem_28 φ hφ
      refine ⟨hφt, (h_step_hyp_9082 k K hF.1).1 φ hφt, ?_⟩
      obtain ⟨_, hH⟩ := hAB _ _ (h_step_hyp_3012 k K hF.1 φ hφt).1
      filter_upwards [(h_eq_hyp_3614 k K hF.1 hF φ hφt).2] with m hm
      rw [← hr, ← hH]
      exact hm

end Arithmetic2.SmoothCurve
