import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticNs1246

theorem norm_iff_lem {K Ω : Type} [Field K] [Field Ω] (C : Subring K) (χ : C →+* Ω)
    (hχ : Function.Surjective χ) (w : ValuationSubring Ω) (hC : SurjValStruct2) :
    ∃ P W : ValuationSubring K, (∀ b : C, b.1 ∈ P) ∧
      (∀ b : C, P.valuation b.1 < 1 ↔ χ b = 0) ∧
      (∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → χ b ∈ w → f ∈ W) ∧
      ∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → w.valuation (χ b) < 1 →
        W.valuation f < 1 := by
  obtain ⟨P, h_le_hyp_1434, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker χ)
    (RingHom.ker_ne_top χ)
  have det_exists_lem_30 : ∀ b : C, χ b = 0 → P.valuation b.1 < 1 := fun b hb =>
    (ValuationSubring.mem_nonunits_iff P).1 (hI ⟨b, RingHom.mem_ker.2 hb, rfl⟩)
  let h_step_hyp_2570 : C →+* IsLocalRing.ResidueField P :=
    (IsLocalRing.residue P).comp (Subring.inclusion h_le_hyp_1434)
  have h_step_hyp_47754 : RingHom.ker χ ≤ RingHom.ker h_step_hyp_2570 := by
    intro b hb
    rw [RingHom.mem_ker] at hb ⊢
    simp only [h_step_hyp_2570, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.valuation_lt_one_iff P _).2 (det_exists_lem_30 b hb)
  let ι : Ω →+* IsLocalRing.ResidueField P := χ.liftOfSurjective hχ ⟨h_step_hyp_2570, h_step_hyp_47754⟩
  have hι : ∀ b : C, ι (χ b) = IsLocalRing.residue P ⟨b.1, h_le_hyp_1434 b.2⟩ := fun b =>
    χ.liftOfRightInverse_comp_apply _ _ ⟨h_step_hyp_2570, h_step_hyp_47754⟩ b
  obtain ⟨Q, hQ, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp w.subtype)
  obtain ⟨h0, W, -, hW⟩ :=
    hC K _ P (IsLocalRing.residue P) Q IsLocalRing.residue_surjective
  have hres : ∀ f (hf : f ∈ P) (b : C), P.valuation (b.1 - f) < 1 →
      IsLocalRing.residue P ⟨f, hf⟩ = ι (χ b) := by
    intro f hf b hbf
    rw [hι, ← sub_eq_zero, ← map_sub, h0]
    show P.valuation (f - b.1) < 1
    rwa [Valuation.map_sub_swap]
  refine ⟨P, W, fun b => h_le_hyp_1434 b.2, fun b => ⟨fun h => ?_, det_exists_lem_30 b⟩, ?_, ?_⟩
  · have h1 : ι (χ b) = 0 := by
      rw [hι, h0]
      exact h
    exact (map_eq_zero ι).1 h1
  · intro f hf b hbf hb
    refine (hW ⟨f, hf⟩).1.2 ?_
    rw [hres f hf b hbf]
    exact hQ ⟨χ b, hb⟩
  · intro f hf b hbf hb
    have hb' : χ b ∈ w := (ValuationSubring.valuation_le_one_iff w _).1 hb.le
    have h_mem_hyp_3396 : f ∈ W := (hW ⟨f, hf⟩).1.2 (by rw [hres f hf b hbf]; exact hQ ⟨χ b, hb'⟩)
    refine lt_of_le_of_ne ((W.valuation_le_one_iff f).2 h_mem_hyp_3396) fun h1 => ?_
    have h2 := (hW ⟨f, hf⟩).2.1 h1
    rw [hres f hf b hbf] at h2
    have hu : IsUnit ((ι.comp w.subtype).codRestrict Q.toSubring hQ ⟨χ b, hb'⟩) :=
      (ValuationSubring.valuation_eq_one_iff Q _).2 h2
    have h3 := (ValuationSubring.valuation_eq_one_iff w _).1 (IsLocalHom.map_nonunit _ hu)
    exact (ne_of_lt hb) h3

end CoreArithmeticNs1246

theorem CoreArithmeticNs1246 : IsArtinGaloisEqPred2170 := by
  intro _ _ hComp h_step_hyp_9082 h_step_hyp_18392 h_step_hyp_36218 M Γ Γ' Q Q' A A' ψ Ω _ χ w hA hA' hψ hχ h_step_hyp_62618 hπ hw hw'
  obtain ⟨P, W, h_le_hyp_1434, det_exists_lem_30, hmem, hlt⟩ :=
    CoreArithmeticNs1246.norm_iff_lem (convex_measure_eq_lem_122 M.F ψ⁻¹).toSubring χ hχ w hComp
  have h_step_hyp_51402 : ∀ c : M.F, algebraMap M.F M.K c ∈ convex_measure_eq_lem_122 M.F ψ⁻¹ := fun c =>
    (convex_measure_eq_lem_122 M.F ψ⁻¹).algebraMap_mem c
  have h_mem_hyp_3060 : ∀ a : M.O, algebraMap M.O M.K a ∈ convex_measure_eq_lem_122 M.F ψ⁻¹ := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact h_step_hyp_51402 _
  have h_step_hyp_12104 : Over M.F P := fun c => h_le_hyp_1434 ⟨_, h_step_hyp_51402 c⟩
  have tensorLiouvilleDef_62 : ψ⁻¹ ∈ convex_measure_eq_lem_122 M.F ψ⁻¹ := by
    show IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) ψ⁻¹
    exact isIntegral_algebraMap (R := Algebra.adjoin M.F {ψ⁻¹}) (A := M.K)
      (x := ⟨ψ⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩)
  have h_ne_zero_hyp_1598 : ψ ≠ 0 := fun h => hψ (h ▸ isAlgebraic_zero)
  have hPi : P.valuation ψ⁻¹ < 1 := (det_exists_lem_30 ⟨ψ⁻¹, tensorLiouvilleDef_62⟩).2 (h_step_hyp_62618 ⟨ψ⁻¹, tensorLiouvilleDef_62⟩ rfl)
  have hL : ∀ x, ψ * x ∈ P → P.valuation x < 1 := fun x hx => by
    have e : x = ψ⁻¹ * (ψ * x) := by rw [inv_mul_cancel_left₀ h_ne_zero_hyp_1598]
    rw [e, map_mul]
    exact mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 hx)
  have h_mem_hyp_2264 : ψ ∉ P := fun h => by
    have h1 := mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 h)
    rw [← map_mul, inv_mul_cancel₀ h_ne_zero_hyp_1598, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have h_ideal_hyp_28 : ϖ ∈ IsLocalRing.maximalIdeal M.O := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
    exact Ideal.mem_span_singleton_self ϖ
  have h_mem_hyp_3802 : algebraMap M.O M.F ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hϖ.ne_zero
  have key : ∀ (Γ₀ : CoreArithmeticNs1128 M) Q₀ (B : Subalgebra M.O M.K), MatrixLinearStruct96 Γ₀ Q₀ B →
      (∀ b, ∀ a ∈ B, IsMvpolyPolyNeZeroPred8 ψ B (b.1 - a) → χ b ∈ w) →
        Dominates W (B : Set M.K) := by
    intro Γ₀ Q₀ B hB h_mem_hyp_2510
    have h_step_hyp_40716 : (B : Set M.K) ⊆ P := by
      intro f hf
      by_contra hfP
      have hsub : ¬ (B : Set M.K) ⊆ P := fun h => hfP (h hf)
      obtain ⟨b, h_mem_hyp_2310, h_mem_hyp_1406, hout⟩ := (h_step_hyp_36218 M Γ₀ Q₀ B ψ hB hψ).2 0 1
        (algebraMap M.O M.F ϖ)⁻¹ one_ne_zero (by rw [one_smul]; exact B.zero_mem)
      have h1 := hL _ (hout P h_step_hyp_12104 hsub h_mem_hyp_2264)
      have h2 := h_mem_hyp_2510 ⟨b, h_mem_hyp_2310⟩ 0 B.zero_mem h_mem_hyp_1406
      let core_arithmetic_lt_lem_398 : convex_measure_eq_lem_122 M.F ψ⁻¹ := ⟨_, h_step_hyp_51402 (algebraMap M.O M.F ϖ)⁻¹⟩
      let abelianHeightsDef_792 : convex_measure_eq_lem_122 M.F ψ⁻¹ := ⟨_, h_mem_hyp_3060 ϖ⟩
      have h3 : χ (⟨b, h_mem_hyp_2310⟩ - core_arithmetic_lt_lem_398) = 0 := (det_exists_lem_30 (⟨b, h_mem_hyp_2310⟩ - core_arithmetic_lt_lem_398)).1 h1
      rw [map_sub, sub_eq_zero] at h3
      have h5 : w.valuation (χ abelianHeightsDef_792) < 1 := hπ abelianHeightsDef_792 ϖ h_ideal_hyp_28 rfl
      have core_arithmetic_eq_lem_23628 : abelianHeightsDef_792 * core_arithmetic_lt_lem_398 = 1 := by
        apply Subtype.ext
        show algebraMap M.O M.K ϖ * algebraMap M.F M.K (algebraMap M.O M.F ϖ)⁻¹ = 1
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_mul, mul_inv_cancel₀ h_mem_hyp_3802,
          map_one]
      have h7 := mul_lt_one_of_lt_of_le h5 ((w.valuation_le_one_iff _).2 (h3 ▸ h2))
      rw [← map_mul, ← map_mul, core_arithmetic_eq_lem_23628, map_one, map_one] at h7
      exact lt_irrefl _ h7
    obtain ⟨⟨t, ht⟩, h_step_hyp_828⟩ := h_step_hyp_18392 M Γ₀ Q₀ B ψ hB hψ
    have h_mem_hyp_3230 : (B : Set M.K) ⊆ W := by
      intro f hf
      obtain ⟨b, h_mem_hyp_2310, h_mem_hyp_1406, -⟩ := (h_step_hyp_36218 M Γ₀ Q₀ B ψ hB hψ).2 f 1 0 one_ne_zero
        (by rw [one_smul]; exact hf)
      exact hmem f (h_step_hyp_40716 hf) ⟨b, h_mem_hyp_2310⟩ (hL _ (h_mem_hyp_1406 P h_step_hyp_12104 h_step_hyp_40716 h_mem_hyp_2264)) (h_mem_hyp_2510 ⟨b, h_mem_hyp_2310⟩ f hf h_mem_hyp_1406)
    refine (h_step_hyp_828 t ht).2.2 W h_mem_hyp_3230 ?_ ?_
    · obtain ⟨c, hc, h_eq_hyp_5226⟩ := (ht.2 t ht.1).2 ⟨1, B.one_mem, (mul_one t).symm⟩
      have hcF : algebraMap M.O M.F c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hc
      have h_step_hyp_56020 : ψ * t ∈ P := by
        have e : ψ * t = algebraMap M.F M.K (algebraMap M.O M.F c)⁻¹ * c • (t * ψ) := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
            ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul, mul_comm]
        rw [e]
        exact P.mul_mem _ _ (h_step_hyp_12104 _) (h_step_hyp_40716 h_eq_hyp_5226)
      refine hlt t (h_step_hyp_40716 ht.1) 0 ?_ ?_
      · show P.valuation (0 - t) < 1
        rw [zero_sub, Valuation.map_neg]
        exact hL t h_step_hyp_56020
      · show w.valuation (χ 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_one
    · intro a ha
      refine hlt _ (h_le_hyp_1434 ⟨_, h_mem_hyp_3060 a⟩) ⟨_, h_mem_hyp_3060 a⟩ ?_ (hπ ⟨_, h_mem_hyp_3060 a⟩ a ha rfl)
      show P.valuation (algebraMap M.O M.K a - algebraMap M.O M.K a) < 1
      rw [sub_self, map_zero]
      exact zero_lt_one
  exact (h_step_hyp_9082 M Γ Γ' Q Q' A A' hA hA').1 W (key Γ Q A hA hw) (key Γ' Q' A' hA' hw')

end Arithmetic2.SmoothCurve
