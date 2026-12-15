import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticNs642

open Arithmetic2.MilnorWood.Field (IsArtinGaloisExistsPred56)

theorem val_iff_lem_102 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (c : F) (hc : c ≠ 0) :
    W.valuation (algebraMap F K c) = 1 := by
  have hu : IsUnit (⟨algebraMap F K c, hW c⟩ : W) := by
    refine ⟨⟨⟨_, hW c⟩, ⟨_, hW c⁻¹⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change algebraMap F K c * algebraMap F K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    · apply Subtype.ext
      change algebraMap F K c⁻¹ * algebraMap F K c = 1
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  exact (W.valuation_eq_one_iff _).mp hu

theorem abs_exists_of_has_deriv_lem {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F) (hc : c ≠ 0)
    (h : W.valuation (s - algebraMap F K c) < 1) : W.valuation s = 1 := by
  have h1 := val_iff_lem_102 W hW c hc
  have h2 := Valuation.map_add_eq_of_lt_right (v := W.valuation) (x := s - algebraMap F K c)
    (y := algebraMap F K c) (by rwa [h1])
  rwa [sub_add_cancel, h1] at h2

theorem matrix_linear_prop_of_submodule_lem_2 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F)
    (h : W.valuation (s - algebraMap F K c) < 1) : s ∈ W := by
  have := add_mem ((W.valuation_le_one_iff _).1 h.le) (hW c)
  rwa [sub_add_cancel] at this

theorem val_eq_lem_290 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c d : F)
    (hc : W.valuation (s - algebraMap F K c) < 1)
    (hd : W.valuation (s - algebraMap F K d) < 1) : c = d := by
  by_contra coeff_ne_zero_of_val_lem
  have h := Valuation.map_sub_lt W.valuation hd hc
  have e : s - algebraMap F K d - (s - algebraMap F K c) = algebraMap F K (c - d) := by
    rw [map_sub]; ring
  rw [e, val_iff_lem_102 W hW _ (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)] at h
  exact lt_irrefl _ h

theorem val_lt_lem_186 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s g : K) (a b : F) (ha : a ≠ 0)
    (hs : W.valuation s = 1) (hsa : W.valuation (s - algebraMap F K a) < 1)
    (finrank_le_lem_260 : W.valuation (s * g - algebraMap F K b) < 1) :
    W.valuation (g - algebraMap F K (b / a)) < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have ha' : algebraMap F K a ≠ 0 := (map_ne_zero _).mpr ha
  have key : g - algebraMap F K (b / a) = s⁻¹ * ((s * g - algebraMap F K b) -
      algebraMap F K (b / a) * (s - algebraMap F K a)) := by
    rw [map_div₀]; field_simp; ring
  rw [key, map_mul, map_inv₀, hs, inv_one, one_mul]
  refine Valuation.map_sub_lt _ finrank_le_lem_260 ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).2 (hW _))).trans_lt hsa

end CoreArithmeticNs642

theorem CoreArithmeticNs642 : IsCoreArithmeticEqPred1606 := by
  intro hB h_step_hyp_56438 hV F _ _ C x j hx
  classical
  obtain ⟨h_mem_hyp_2840, -, hG, e0, he0⟩ := hB.words' F C
  have h_step_hyp_31830 : IsArtinGaloisExistsPred16 F C.field := h_mem_hyp_2840.1
  have ht : ∃ t, (j t).order = 1 := hx.1
  have hPL := (hB.prime_abs_eq_lem F C.field C.genus j hG ht).1
  obtain ⟨sumDef_200, hy0, h_step_hyp_22050⟩ := hB.val_fld_2594 F C.field C.genus j hG ht
  obtain ⟨n, hn, core_arithmetic_le_lem_1142⟩ : ∃ n : ℕ, (j sumDef_200).order = -(n : ℤ) ∧ 0 < n :=
    ⟨(-(j sumDef_200).order).toNat, by omega, by omega⟩
  obtain ⟨matrix_linear_mem_lem_1702, -, hA⟩ := h_step_hyp_56438 F C.field C.genus j hG ht sumDef_200 n hy0 hn core_arithmetic_le_lem_1142
  have h_step_hyp_49488 := (hB.val_fld_1666 F C.field h_step_hyp_31830 sumDef_200 matrix_linear_mem_lem_1702).1.1
  have h_step_hyp_61058 := hB.val_fld_2674 C.field (convex_measure_eq_lem_122 F sumDef_200).toSubring h_step_hyp_49488.val_fld_3698 h_step_hyp_49488.fraction
  have matrix_inj_eq_lem_10 : Function.Injective j := j.toRingHom.injective
  have mem : ∀ f, Field.IsArtinGaloisExistsPred56 j f → j f ∈ regularOff j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have off : ∀ f (a : regularOff j), j f = a.1 → Field.IsArtinGaloisExistsPred56 j f := by
    intro f a h
    obtain ⟨f', hf', h'⟩ := (hPL a.1).1 a.2
    rwa [matrix_inj_eq_lem_10 (h'.trans h.symm)] at hf'
  have hPx : ∀ f, f ∈ (e0 x).1 ↔ 0 ≤ (j f).order := by
    intro f
    rw [hx.2 f, ← he0 x]
    rfl
  have h_step_hyp_8956 : sumDef_200 ∉ (e0 x).1 := by rw [hPx]; exact not_le.mpr h_step_hyp_22050
  have h_ne_hyp_14 : ∀ W ∈ card_le_lem_860 F C.field, W ≠ ⊤ := by
    rintro W ⟨-, val_fld_2744⟩ rfl
    obtain ⟨c, hc⟩ := val_fld_2744 sumDef_200 (ValuationSubring.mem_top _)
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hc
    rcases hc with hc | hc
    · rw [sub_eq_zero] at hc
      rw [hc] at h_step_hyp_8956
      exact h_step_hyp_8956 ((e0 x).2.1 c)
    · exact hc (ValuationSubring.mem_top _)
  have key : ∀ W : ValuationSubring C.field, (∀ f, Field.IsArtinGaloisExistsPred56 j f → f ∈ W) →
      ∀ g ∈ W, ∃ s, Field.IsArtinGaloisExistsPred56 j s ∧ W.valuation s = 1 ∧ Field.IsArtinGaloisExistsPred56 j (s * g) := by
    intro W hW g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      (h_step_hyp_61058.2.2 W (fun f hf => hW f ((hA f).1 hf))).1 g hg
    exact ⟨s, (hA s).1 hs, hs1, (hA _).1 hsg⟩
  have zmodDef_48 : ∀ (y : C.CoreArithmeticNs62) (χ : regularOff j →ₐ[F] F), CombinatoricsGraphAnalyticNs j y χ ↔
      ∀ f (hf : Field.IsArtinGaloisExistsPred56 j f),
        (e0 y).1.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
    intro y χ
    have core_arithmetic_eq_lem_15176 := (hV F C y.polynomial_rings_prop_lem_22 (e0 y).1 (he0 y)).1
    constructor
    · intro h f hf
      exact (core_arithmetic_eq_lem_15176 _).1 (h f ⟨j f, mem f hf⟩ rfl)
    · intro h f a matrix_eq_lem_2288
      have hf := off f a matrix_eq_lem_2288
      obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext matrix_eq_lem_2288.symm
      exact (core_arithmetic_eq_lem_15176 _).2 (h f hf)
  have PolynomialRingsNs994 : ∀ (y : C.CoreArithmeticNs62) (χ χ' : regularOff j →ₐ[F] F),
      CombinatoricsGraphAnalyticNs j y χ → CombinatoricsGraphAnalyticNs j y χ' → χ = χ' := by
    intro y χ χ' h h'
    rw [zmodDef_48] at h h'
    refine AlgHom.ext fun a => ?_
    obtain ⟨f, hf, matrix_eq_lem_2288⟩ := (hPL a.1).1 a.2
    obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext matrix_eq_lem_2288.symm
    exact CoreArithmeticNs642.val_eq_lem_290 _ (e0 y).2.1 f _ _ (h f hf) (h' f hf)
  have core_arithmetic_le_lem_5160 : ∀ (W W' : ValuationSubring C.field) (χ : regularOff j →ₐ[F] F),
      (∀ c : F, algebraMap F _ c ∈ W) → (∀ c : F, algebraMap F _ c ∈ W') →
      (∀ f (hf : Field.IsArtinGaloisExistsPred56 j f), W.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      (∀ f (hf : Field.IsArtinGaloisExistsPred56 j f), W'.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      W ≤ W' := by
    intro W W' χ hW hW' h h' g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      key W (fun f hf => CoreArithmeticNs642.matrix_linear_prop_of_submodule_lem_2 W hW f _ (h f hf)) g hg
    have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
      intro h0
      have := h s hs
      rw [h0, map_zero, sub_zero, hs1] at this
      exact lt_irrefl _ this
    have h_ne_zero_hyp_1010 := CoreArithmeticNs642.abs_exists_of_has_deriv_lem W' hW' s _ ha (h' s hs)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs1
    have h_mem_hyp_1616 : s * g ∈ W' := CoreArithmeticNs642.matrix_linear_prop_of_submodule_lem_2 W' hW' _ _ (h' _ hsg)
    rw [← W'.valuation_le_one_iff] at h_mem_hyp_1616 ⊢
    have e : g = s * g * s⁻¹ := by
      rw [mul_comm s g, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e, map_mul, map_inv₀, h_ne_zero_hyp_1010, inv_one, mul_one]
    exact h_mem_hyp_1616
  let ψ : convex_measure_eq_lem_122 F sumDef_200 →ₐ[F] regularOff j :=
    (j.comp (convex_measure_eq_lem_122 F sumDef_200).val).codRestrict (regularOff j)
      (fun a => mem a.1 ((hA a.1).1 a.2))
  have h_eq_hyp_188 : Function.Bijective ψ := by
    refine ⟨fun a b h => Subtype.ext (matrix_inj_eq_lem_10 (a₁ := a.1) (a₂ := b.1) (congrArg Subtype.val h)),
      fun a => ?_⟩
    obtain ⟨f, hf, matrix_eq_lem_2288⟩ := (hPL a.1).1 a.2
    exact ⟨⟨f, (hA f).2 hf⟩, Subtype.ext matrix_eq_lem_2288⟩
  let h_bij_eq_hyp := AlgEquiv.ofBijective ψ h_eq_hyp_188
  have CoreArithmeticNs3744 : ∀ y : C.CoreArithmeticNs62, y ≠ x → ∃ χ, CombinatoricsGraphAnalyticNs j y χ := by
    intro y hyx
    have h_eq_hyp_8942 : ∀ c : F, algebraMap F _ c ∈ (e0 y).1 := (e0 y).2.1
    have h_eq_hyp_6030 := (e0 y).2.2
    have coeff_ne_zero_of_val_lem : (e0 y).1 ≠ (e0 x).1 := fun h => hyx (e0.injective (Subtype.ext h))
    have matrix_linear_eq_lem_10524 := ((hB.val_fld_6026 F C.field h_step_hyp_31830).2.2.2 (e0 y).1 h_eq_hyp_8942).1 (h_ne_hyp_14 _ (e0 y).2)
    have hnle : ¬ (e0 y).1 ≤ (e0 x).1 :=
      fun h => h_ne_hyp_14 _ (e0 x).2 (matrix_linear_eq_lem_10524.2.2 _ (lt_of_le_of_ne h coeff_ne_zero_of_val_lem))
    obtain ⟨z, h_le_hyp_14420, hzx⟩ := SetLike.not_le_iff_exists.mp hnle
    have hz : (j z).order < 0 := by rw [hPx] at hzx; exact not_le.mp hzx
    have hsub : ∀ f, Field.IsArtinGaloisExistsPred56 j f → f ∈ (e0 y).1 := fun f hf => hf _ h_eq_hyp_8942 ⟨z, h_le_hyp_14420, hz⟩
    let W := (e0 y).1
    let ι : F →+* W := (algebraMap F C.field).codRestrict W h_eq_hyp_8942
    let r := IsLocalRing.residue W
    have hbij : Function.Bijective (r.comp ι) := by
      refine ⟨(r.comp ι).injective, fun q => ?_⟩
      obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective q
      obtain ⟨c, hc⟩ := h_eq_hyp_6030 w.1 w.2
      refine ⟨c, Ideal.Quotient.eq.2 ?_⟩
      rw [W.valuation_lt_one_iff]
      change W.valuation (algebraMap F _ c - w.1) < 1
      rw [Valuation.map_sub_swap]
      exact hc
    let σ := RingEquiv.ofBijective (r.comp ι) hbij
    let ρ : W →+* F := σ.symm.toRingHom.comp r
    have hρ : ∀ w : W, W.valuation (w.1 - algebraMap F _ (ρ w)) < 1 := by
      intro w
      have h1 : r (ι (ρ w)) = r w := σ.apply_symm_apply (r w)
      have h2 := (W.valuation_lt_one_iff _).1 (Ideal.Quotient.eq.1 h1)
      rw [Valuation.map_sub_swap]
      exact h2
    let inc : convex_measure_eq_lem_122 F sumDef_200 →+* W :=
      ((convex_measure_eq_lem_122 F sumDef_200).val : convex_measure_eq_lem_122 F sumDef_200 →+* C.field).codRestrict W
        (fun a => hsub a.1 ((hA a.1).1 a.2))
    let h_step_hyp_24602 : regularOff j →+* F := ρ.comp (inc.comp h_bij_eq_hyp.symm.toAlgHom.toRingHom)
    let χ : regularOff j →ₐ[F] F :=
      { h_step_hyp_24602 with
        commutes' := fun c => by
          change ρ (inc (h_bij_eq_hyp.symm (algebraMap F _ c))) = c
          rw [AlgEquiv.commutes]
          exact σ.symm_apply_apply c }
    refine ⟨χ, (zmodDef_48 y χ).2 fun f hf => ?_⟩
    have e : h_bij_eq_hyp.symm ⟨j f, mem f hf⟩ = ⟨f, (hA f).2 hf⟩ := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change W.valuation (f - algebraMap F _ (ρ (inc (h_bij_eq_hyp.symm ⟨j f, mem f hf⟩)))) < 1
    rw [e]
    exact hρ ⟨f, hsub f hf⟩
  have E2 : ∀ χ : regularOff j →ₐ[F] F, ∃ y : C.CoreArithmeticNs62, y ≠ x ∧ CombinatoricsGraphAnalyticNs j y χ := by
    intro χ
    let norm_le_fld_2 : convex_measure_eq_lem_122 F sumDef_200 →ₐ[F] F := χ.comp ψ
    obtain ⟨B, hAB, h_step_hyp_6472⟩ := Ideal.image_subset_nonunits_valuationSubring
      (A := (convex_measure_eq_lem_122 F sumDef_200).toSubring) (RingHom.ker (norm_le_fld_2 : convex_measure_eq_lem_122 F sumDef_200 →+* F))
      (RingHom.ker_ne_top _)
    have h_step_hyp_1302 : ∀ c : F, algebraMap F _ c ∈ B :=
      fun c => hAB ((convex_measure_eq_lem_122 F sumDef_200).algebraMap_mem c)
    have h_step_hyp_47996 : ∀ f (hf : Field.IsArtinGaloisExistsPred56 j f),
        B.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
      intro f hf
      rw [← ValuationSubring.mem_nonunits_iff]
      refine h_step_hyp_6472 ⟨(⟨f, (hA f).2 hf⟩ - algebraMap F (convex_measure_eq_lem_122 F sumDef_200) (χ ⟨j f, mem f hf⟩) :
        convex_measure_eq_lem_122 F sumDef_200), ?_, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      change norm_le_fld_2 ⟨f, _⟩ - norm_le_fld_2 (algebraMap F _ _) = 0
      rw [AlgHom.commutes, sub_eq_zero]
      rfl
    have h_exists_hyp_308 : ∀ g ∈ B, ∃ c : F, B.valuation (g - algebraMap F _ c) < 1 := by
      intro g hg
      obtain ⟨s, hs, hs1, hsg⟩ :=
        key B (fun f hf => CoreArithmeticNs642.matrix_linear_prop_of_submodule_lem_2 B h_step_hyp_1302 f _ (h_step_hyp_47996 f hf)) g hg
      have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
        intro h0
        have := h_step_hyp_47996 s hs
        rw [h0, map_zero, sub_zero, hs1] at this
        exact lt_irrefl _ this
      exact ⟨_, CoreArithmeticNs642.val_lt_lem_186 B h_step_hyp_1302 s g _ _ ha hs1 (h_step_hyp_47996 s hs) (h_step_hyp_47996 _ hsg)⟩
    let y := e0.symm ⟨B, h_step_hyp_1302, h_exists_hyp_308⟩
    have hy : (e0 y).1 = B := by simp [y]
    refine ⟨y, fun h => ?_, (zmodDef_48 y χ).2 (by rw [hy]; exact h_step_hyp_47996)⟩
    have : sumDef_200 ∈ (e0 x).1 := by
      rw [← h, hy]; exact hAB ((hA sumDef_200).2 hy0)
    exact h_step_hyp_8956 this
  have PolynomialRingsNs2000 : ∀ (y y' : C.CoreArithmeticNs62) (χ : regularOff j →ₐ[F] F),
      CombinatoricsGraphAnalyticNs j y χ → CombinatoricsGraphAnalyticNs j y' χ → y = y' := by
    intro y y' χ h h'
    rw [zmodDef_48] at h h'
    exact e0.injective (Subtype.ext (le_antisymm (core_arithmetic_le_lem_5160 _ _ χ (e0 y).2.1 (e0 y').2.1 h h')
      (core_arithmetic_le_lem_5160 _ _ χ (e0 y').2.1 (e0 y).2.1 h' h)))
  choose fwd h_mem_hyp_1448 using fun y : {y : C.CoreArithmeticNs62 // y ≠ x} => CoreArithmeticNs3744 y.1 y.2
  refine ⟨Equiv.ofBijective fwd ⟨fun a b hab => Subtype.ext
    (PolynomialRingsNs2000 _ _ _ (h_mem_hyp_1448 a) (by rw [hab]; exact h_mem_hyp_1448 b)), fun χ => ?_⟩,
    fun y χ => ⟨fun h => PolynomialRingsNs994 _ _ _ h (h_mem_hyp_1448 y), fun h => by rw [h]; exact h_mem_hyp_1448 y⟩⟩
  obtain ⟨y, hyx, hy⟩ := E2 χ
  exact ⟨⟨y, hyx⟩, PolynomialRingsNs994 _ _ _ (h_mem_hyp_1448 _) hy⟩

end Arithmetic2.SmoothCurve
