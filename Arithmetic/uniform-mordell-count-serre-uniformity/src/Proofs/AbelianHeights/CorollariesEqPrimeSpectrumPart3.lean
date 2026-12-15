module
public import Proofs.AbelianHeights.CorollariesAbelianHeights358

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace AbelianHeightsNs412

private lemma val_eq_of_prime_spectrum_lem_4 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h12 : w.valuation L 12 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have := w.valuation_le_one (K := L) (2 : 𝓞 L)
    convert this using 2; rfl
  have h3 : w.valuation L 3 ≤ 1 := by
    have := w.valuation_le_one (K := L) (3 : 𝓞 L)
    convert this using 2; rfl
  have h_eq_hyp_6714 : w.valuation L 2 * (w.valuation L 2 * w.valuation L 3) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num; exact h12
  have h23 : w.valuation L 2 * w.valuation L 3 ≤ 1 := mul_le_one' h2 h3
  have hb : w.valuation L 2 * w.valuation L 3 = 1 := by
    refine le_antisymm h23 ?_
    have := mul_le_of_le_one_left' (a := w.valuation L 2 * w.valuation L 3) h2
    rwa [h_eq_hyp_6714] at this
  have ha : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    have := mul_le_of_le_one_right' (a := w.valuation L 2) h3
    rwa [hb] at this
  refine ⟨ha, ?_⟩
  rw [ha, one_mul] at hb
  exact hb

private lemma abelian_heights_prop_lem_344 {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (IsCoreArithmeticLePred120 : WeierstrassCurve L) (P : IsCoreArithmeticLePred120.toAffine.Point) :
    (Affine.Point.map (W' := IsCoreArithmeticLePred120) (Algebra.ofId L L')
      (P : (IsCoreArithmeticLePred120.baseChange L).toAffine.Point)).xRep 0 =
      algebraMap L L' (P.xRep 0) := by
  cases P with
  | zero =>
    change ((0 : (IsCoreArithmeticLePred120.baseChange L').toAffine.Point)).xRep 0 = algebraMap L L' 1
    rw [Affine.Point.xRep_zero, map_one]; rfl
  | some h => rfl

private lemma abelian_heights_eq_lem_784 {K : Type} [Field K] {W : WeierstrassCurve K}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some hP' =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some hQ' =>
      simp only [Affine.Point.xRep_some] at h ⊢
      simpa using h

lemma abelian_heights_prop_of_prime_spectrum_val_lem_2 {L : Type} [Field L] [NumberField L] (IsCoreArithmeticLePred120 : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (T : IsCoreArithmeticLePred120.toAffine.Point) (l : ℕ) (j₀ : ℤ) (θ ρ : L)
    (h_mem_hyp_3830 : (j₀ = 1728 ∧ ρ = -1 ∧ w.valuation L IsCoreArithmeticLePred120.c₄ ^ 3 = w.valuation L IsCoreArithmeticLePred120.Δ) ∨
      (j₀ = 0 ∧ ρ = θ ∧ w.valuation L IsCoreArithmeticLePred120.c₆ ^ 2 = w.valuation L IsCoreArithmeticLePred120.Δ))
    (h12 : w.valuation L 12 = 1) (val_fld_2864 : T ≠ 0) (val_fld_5822 : T.xRep 0 ≠ 1)
    (h_norm_hyp_30 : l • T ≠ 0)
    (IsConvexMeasureExistsPred82 : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * IsCoreArithmeticLePred120.b₂) ^ 6 <
      w.valuation L IsCoreArithmeticLePred120.Δ) :
    ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
      (e : ℕ) (t₀ : L') (C : VariableChange L')
      (ε : (C • IsCoreArithmeticLePred120.baseChange L').toAffine.Point ≃+ (IsCoreArithmeticLePred120.baseChange L').toAffine.Point)
      (T' : (C • IsCoreArithmeticLePred120.baseChange L').toAffine.Point), 0 < e →
      (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
      C • IsCoreArithmeticLePred120.baseChange L' = abelianHeightsDef_358 j₀ t₀ →
      (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
      (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
        w'.valuation L' ((l • T').xRep 0 - abelianHeightsDef_506 j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1 := by
  intro L' _ _ _ w' e t₀ C ε T' he core_arithmetic_eq_lem_15176 hC hε hT'
  have hf : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  obtain ⟨h2, h3⟩ := val_eq_of_prime_spectrum_lem_4 w h12
  have hu : (C.u : L') ≠ 0 := C.u.ne_zero
  have hb2 : (C • IsCoreArithmeticLePred120.baseChange L').b₂ = 0 := by
    rw [hC]; unfold abelianHeightsDef_358; split_ifs <;> simp [WeierstrassCurve.b₂]
  rw [variableChange_b₂] at hb2
  have hb2' : (IsCoreArithmeticLePred120.baseChange L').b₂ = algebraMap L L' IsCoreArithmeticLePred120.b₂ := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  have hr : 12 * C.r = - algebraMap L L' IsCoreArithmeticLePred120.b₂ := by
    have hu' : ((C.u⁻¹ : L'ˣ) : L') ^ 2 ≠ 0 := pow_ne_zero _ (C.u⁻¹).ne_zero
    have := (mul_eq_zero.mp hb2).resolve_left hu'
    rw [hb2'] at this
    linear_combination this
  have h_step_hyp_24714 : T' ≠ 0 := by
    rintro rfl
    apply val_fld_5822
    apply hf
    rw [← hT', map_zero, Affine.Point.xRep_zero, map_one]
    rfl
  set core_arithmetic_le_lem_1384 : (IsCoreArithmeticLePred120.baseChange L').toAffine.Point :=
    Affine.Point.map (W' := IsCoreArithmeticLePred120) (Algebra.ofId L L') (T : (IsCoreArithmeticLePred120.baseChange L).toAffine.Point) with h_mem_hyp_3310
  have h_step_hyp_40788 : ∀ P : (IsCoreArithmeticLePred120.baseChange L).toAffine.Point,
      Affine.Point.map (W' := IsCoreArithmeticLePred120) (Algebra.ofId L L') P = 0 → P = 0 := by
    intro P hP
    apply Affine.Point.map_injective (W' := IsCoreArithmeticLePred120) (Algebra.ofId L L')
    rw [hP, Affine.Point.map_zero]
  have h_ne_zero_hyp_936 : core_arithmetic_le_lem_1384 ≠ 0 := fun h => val_fld_2864 (h_step_hyp_40788 _ h)
  have h_ne_zero_hyp_1204 : ε T' ≠ 0 := by
    intro h; apply h_step_hyp_24714; exact ε.injective (h.trans (map_zero ε).symm)
  have hxr : (ε T').xRep = core_arithmetic_le_lem_1384.xRep := by
    apply abelian_heights_eq_lem_784 h_ne_zero_hyp_1204 h_ne_zero_hyp_936
    rw [hT', h_mem_hyp_3310, abelian_heights_prop_lem_344]
  have matrix_linear_eq_lem_7668 := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have h_step_hyp_28592 : l • core_arithmetic_le_lem_1384 = Affine.Point.map (W' := IsCoreArithmeticLePred120) (Algebra.ofId L L')
      ((l • T : IsCoreArithmeticLePred120.toAffine.Point) : (IsCoreArithmeticLePred120.baseChange L).toAffine.Point) := by
    rw [h_mem_hyp_3310]
    exact (map_nsmul (Affine.Point.map (W' := IsCoreArithmeticLePred120) (Algebra.ofId L L')) l
      (T : (IsCoreArithmeticLePred120.baseChange L).toAffine.Point)).symm
  have h_le_hyp_90 : ε (l • T') = l • core_arithmetic_le_lem_1384 ∨ ε (l • T') = -(l • core_arithmetic_le_lem_1384) := by
    rw [map_nsmul]
    rcases matrix_linear_eq_lem_7668 with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, smul_neg])
  have h_ne_zero_hyp_1050 : l • core_arithmetic_le_lem_1384 ≠ 0 := by
    rw [h_step_hyp_28592]; intro h; exact h_norm_hyp_30 (h_step_hyp_40788 _ h)
  have h_ne_zero_hyp_1886 : l • T' ≠ 0 := by
    intro h
    rw [h, map_zero] at h_le_hyp_90
    rcases h_le_hyp_90 with h' | h'
    · exact h_ne_zero_hyp_1050 h'.symm
    · exact h_ne_zero_hyp_1050 (neg_eq_zero.mp h'.symm)
  have hxl : (ε (l • T')).xRep 0 = algebraMap L L' ((l • T).xRep 0) := by
    have : (ε (l • T')).xRep = (l • core_arithmetic_le_lem_1384).xRep := by
      rcases h_le_hyp_90 with h | h
      · rw [h]
      · rw [h, Affine.Point.xRep_neg]
    rw [this, h_step_hyp_28592, abelian_heights_prop_lem_344]
  have e1 := hε _ h_ne_zero_hyp_1886
  have e2 := hε _ h_step_hyp_24714
  rw [hxl] at e1
  rw [hT'] at e2
  have hv' : ∀ x : L, w.valuation L x = 1 → w'.valuation L' (algebraMap L L' x) = 1 := by
    intro x hx; rw [core_arithmetic_eq_lem_15176, hx, one_pow]
  have core_arithmetic_eq_lem_23628 : w.valuation L 6 = 1 := by
    have : (6 : L) = 2 * 3 := by norm_num
    rw [this, map_mul, h2, h3, one_mul]
  have h_le_hyp_9886 : w'.valuation L' 6 = 1 := by
    have := hv' 6 core_arithmetic_eq_lem_23628; rwa [map_ofNat] at this
  have h_val_hyp_180 : w'.valuation L' 12 = 1 := by
    have := hv' 12 h12; rwa [map_ofNat] at this
  have h_step_hyp_13926 : w'.valuation L' (C.u : L') ^ 12 = w.valuation L IsCoreArithmeticLePred120.Δ ^ e := by
    rcases h_mem_hyp_3830 with ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩
    · have h_eq_hyp_1426 : (C • IsCoreArithmeticLePred120.baseChange L').c₄ = 1296 := by
        rw [hC]; unfold abelianHeightsDef_358; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄]; norm_num
      rw [variableChange_c₄] at h_eq_hyp_1426
      have h_eq_hyp_458 : (IsCoreArithmeticLePred120.baseChange L').c₄ = algebraMap L L' IsCoreArithmeticLePred120.c₄ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [h_eq_hyp_458] at h_eq_hyp_1426
      have key : algebraMap L L' IsCoreArithmeticLePred120.c₄ = 6 ^ 4 * (C.u : L') ^ 4 := by
        have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
        linear_combination (C.u : L') ^ 4 * h_eq_hyp_1426 - algebraMap L L' IsCoreArithmeticLePred120.c₄ *
          (((C.u⁻¹ : L'ˣ) : L') ^ 3 * (C.u : L') ^ 3 + ((C.u⁻¹ : L'ˣ) : L') ^ 2 * (C.u : L') ^ 2 +
            ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') + 1) * hinv
      have := congrArg (w'.valuation L') key
      rw [core_arithmetic_eq_lem_15176, map_mul, map_pow, map_pow, h_le_hyp_9886, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 3 e, pow_mul, this, ← pow_mul]
    · have h_step_hyp_53056 : (C • IsCoreArithmeticLePred120.baseChange L').c₆ = 46656 := by
        rw [hC]; unfold abelianHeightsDef_358; simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆]; norm_num
      rw [variableChange_c₆] at h_step_hyp_53056
      have h_eq_hyp_4240 : (IsCoreArithmeticLePred120.baseChange L').c₆ = algebraMap L L' IsCoreArithmeticLePred120.c₆ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      rw [h_eq_hyp_4240] at h_step_hyp_53056
      have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
      have key : algebraMap L L' IsCoreArithmeticLePred120.c₆ = 6 ^ 6 * (C.u : L') ^ 6 := by
        have h_ne_zero_hyp_922 : (((C.u⁻¹ : L'ˣ) : L') * (C.u : L')) ^ 6 = 1 := by rw [hinv, one_pow]
        linear_combination (C.u : L') ^ 6 * h_step_hyp_53056 - algebraMap L L' IsCoreArithmeticLePred120.c₆ * h_ne_zero_hyp_922
      have := congrArg (w'.valuation L') key
      rw [core_arithmetic_eq_lem_15176, map_mul, map_pow, map_pow, h_le_hyp_9886, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 2 e, pow_mul, this, ← pow_mul]
  have h_step_hyp_53306 : abelianHeightsDef_506 j₀ (algebraMap L L' θ) (T'.xRep 0) = algebraMap L L' ρ * T'.xRep 0 := by
    rcases h_mem_hyp_3830 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [abelianHeightsDef_506]
  rw [h_step_hyp_53306]
  set q := (l • T').xRep 0 - algebraMap L L' ρ * T'.xRep 0 with h_step_hyp_38540
  have hq : q * (12 * (C.u : L') ^ 2) = algebraMap L L'
      (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * IsCoreArithmeticLePred120.b₂) := by
    simp only [h_step_hyp_38540, map_add, map_mul, map_sub, map_ofNat, map_one]
    linear_combination (-12) * e1 + 12 * algebraMap L L' ρ * e2 - (1 - algebraMap L L' ρ) * hr
  have h_le_hyp_120 := congrArg (w'.valuation L') hq
  rw [core_arithmetic_eq_lem_15176, map_mul, map_mul, map_pow, h_val_hyp_180, one_mul] at h_le_hyp_120
  have hlt : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * IsCoreArithmeticLePred120.b₂) ^ e <
      w'.valuation L' (C.u : L') ^ 2 := by
    apply lt_of_pow_lt_pow_left' 6
    rw [← pow_mul, mul_comm e 6, pow_mul, ← pow_mul _ 2 6, h_step_hyp_13926]
    exact pow_lt_pow_left₀ IsConvexMeasureExistsPred82 zero_le he.ne'
  by_contra hcon
  have h1 : 1 ≤ w'.valuation L' q := not_lt.mp hcon
  have := le_mul_of_one_le_left' (a := w'.valuation L' (C.u : L') ^ 2) h1
  rw [h_le_hyp_120] at this
  exact absurd hlt (not_lt.mpr this)


end AbelianHeightsNs412

end Corollaries
