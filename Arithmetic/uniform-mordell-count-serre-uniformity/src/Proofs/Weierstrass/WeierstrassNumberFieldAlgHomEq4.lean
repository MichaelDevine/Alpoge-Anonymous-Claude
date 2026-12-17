module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace AuxNs4738

private lemma eq_of_number_field_lem_5 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h12 : w.valuation L 12 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have := w.valuation_le_one (K := L) (2 : 𝓞 L)
    convert this using 2; rfl
  have h3 : w.valuation L 3 ≤ 1 := by
    have := w.valuation_le_one (K := L) (3 : 𝓞 L)
    convert this using 2; rfl
  have h_step_38535 : w.valuation L 2 * (w.valuation L 2 * w.valuation L 3) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num; exact h12
  have h23 : w.valuation L 2 * w.valuation L 3 ≤ 1 := mul_le_one' h2 h3
  have hb : w.valuation L 2 * w.valuation L 3 = 1 := by
    refine le_antisymm h23 ?_
    have := mul_le_of_le_one_left' (a := w.valuation L 2 * w.valuation L 3) h2
    rwa [h_step_38535] at this
  have ha : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    have := mul_le_of_le_one_right' (a := w.valuation L 2) h3
    rwa [hb] at this
  refine ⟨ha, ?_⟩
  rw [ha, one_mul] at hb
  exact hb

private lemma of_weierstrass_lem_34 {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (aux_sym_2901 : WeierstrassCurve L) (P : aux_sym_2901.toAffine.Point) :
    (Affine.Point.map (W' := aux_sym_2901) (Algebra.ofId L L')
      (P : (aux_sym_2901.baseChange L).toAffine.Point)).xRep 0 =
      algebraMap L L' (P.xRep 0) := by
  cases P with
  | zero =>
    change ((0 : (aux_sym_2901.baseChange L').toAffine.Point)).xRep 0 = algebraMap L L' 1
    rw [Affine.Point.xRep_zero, map_one]; rfl
  | some h => rfl

private lemma aux_sym_2852 {K : Type} [Field K] {W : WeierstrassCurve K}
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

lemma number_field_alg_hom_ne_zero_of_weierstrass_lem {L : Type} [Field L] [NumberField L] (aux_sym_2901 : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (T : aux_sym_2901.toAffine.Point) (l : ℕ) (j₀ : ℤ) (θ ρ : L)
    (h_step_49023 : (j₀ = 1728 ∧ ρ = -1 ∧ w.valuation L aux_sym_2901.c₄ ^ 3 = w.valuation L aux_sym_2901.Δ) ∨
      (j₀ = 0 ∧ ρ = θ ∧ w.valuation L aux_sym_2901.c₆ ^ 2 = w.valuation L aux_sym_2901.Δ))
    (h12 : w.valuation L 12 = 1) (aux_sym_4786 : T ≠ 0) (aux_sym_9572 : T.xRep 0 ≠ 1)
    (h_step_10141 : l • T ≠ 0)
    (aux_sym_5944 : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * aux_sym_2901.b₂) ^ 6 <
      w.valuation L aux_sym_2901.Δ) :
    ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
      (e : ℕ) (t₀ : L') (C : VariableChange L')
      (ε : (C • aux_sym_2901.baseChange L').toAffine.Point ≃+ (aux_sym_2901.baseChange L').toAffine.Point)
      (T' : (C • aux_sym_2901.baseChange L').toAffine.Point), 0 < e →
      (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
      C • aux_sym_2901.baseChange L' = aux_sym_4300 j₀ t₀ →
      (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
      (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
        w'.valuation L' ((l • T').xRep 0 - aux_sym_6330 j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1 := by
  intro L' _ _ _ w' e t₀ C ε T' he aux_sym_6589 hC hε hT'
  have hf : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  obtain ⟨h2, h3⟩ := eq_of_number_field_lem_5 w h12
  have hu : (C.u : L') ≠ 0 := C.u.ne_zero
  have hb2 : (C • aux_sym_2901.baseChange L').b₂ = 0 := by
    rw [hC]; unfold aux_sym_4300; split_ifs <;> simp [WeierstrassCurve.b₂]
  rw [variableChange_b₂] at hb2
  have hb2' : (aux_sym_2901.baseChange L').b₂ = algebraMap L L' aux_sym_2901.b₂ := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  have hr : 12 * C.r = - algebraMap L L' aux_sym_2901.b₂ := by
    have hu' : ((C.u⁻¹ : L'ˣ) : L') ^ 2 ≠ 0 := pow_ne_zero _ (C.u⁻¹).ne_zero
    have := (mul_eq_zero.mp hb2).resolve_left hu'
    rw [hb2'] at this
    linear_combination this
  have h_step_21873 : T' ≠ 0 := by
    rintro rfl
    apply aux_sym_9572
    apply hf
    rw [← hT', map_zero, Affine.Point.xRep_zero, map_one]
    rfl
  set aux_sym_2321 : (aux_sym_2901.baseChange L').toAffine.Point :=
    Affine.Point.map (W' := aux_sym_2901) (Algebra.ofId L L') (T : (aux_sym_2901.baseChange L).toAffine.Point) with h_step_43054
  have h_step_36033 : ∀ P : (aux_sym_2901.baseChange L).toAffine.Point,
      Affine.Point.map (W' := aux_sym_2901) (Algebra.ofId L L') P = 0 → P = 0 := by
    intro P hP
    apply Affine.Point.map_injective (W' := aux_sym_2901) (Algebra.ofId L L')
    rw [hP, Affine.Point.map_zero]
  have h_step_26182 : aux_sym_2321 ≠ 0 := fun h => aux_sym_4786 (h_step_36033 _ h)
  have h_step_33736 : ε T' ≠ 0 := by
    intro h; apply h_step_21873; exact ε.injective (h.trans (map_zero ε).symm)
  have hxr : (ε T').xRep = aux_sym_2321.xRep := by
    apply aux_sym_2852 h_step_33736 h_step_26182
    rw [hT', h_step_43054, of_weierstrass_lem_34]
  have aux_sym_6094 := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have h_step_25271 : l • aux_sym_2321 = Affine.Point.map (W' := aux_sym_2901) (Algebra.ofId L L')
      ((l • T : aux_sym_2901.toAffine.Point) : (aux_sym_2901.baseChange L).toAffine.Point) := by
    rw [h_step_43054]
    exact (map_nsmul (Affine.Point.map (W' := aux_sym_2901) (Algebra.ofId L L')) l
      (T : (aux_sym_2901.baseChange L).toAffine.Point)).symm
  have h_step_402 : ε (l • T') = l • aux_sym_2321 ∨ ε (l • T') = -(l • aux_sym_2321) := by
    rw [map_nsmul]
    rcases aux_sym_6094 with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, smul_neg])
  have h_step_28897 : l • aux_sym_2321 ≠ 0 := by
    rw [h_step_25271]; intro h; exact h_step_10141 (h_step_36033 _ h)
  have h_step_50393 : l • T' ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_402
    rcases h_step_402 with h' | h'
    · exact h_step_28897 h'.symm
    · exact h_step_28897 (neg_eq_zero.mp h'.symm)
  have hxl : (ε (l • T')).xRep 0 = algebraMap L L' ((l • T).xRep 0) := by
    have : (ε (l • T')).xRep = (l • aux_sym_2321).xRep := by
      rcases h_step_402 with h | h
      · rw [h]
      · rw [h, Affine.Point.xRep_neg]
    rw [this, h_step_25271, of_weierstrass_lem_34]
  have e1 := hε _ h_step_50393
  have e2 := hε _ h_step_21873
  rw [hxl] at e1
  rw [hT'] at e2
  have hv' : ∀ x : L, w.valuation L x = 1 → w'.valuation L' (algebraMap L L' x) = 1 := by
    intro x hx; rw [aux_sym_6589, hx, one_pow]
  have aux_sym_10106 : w.valuation L 6 = 1 := by
    have : (6 : L) = 2 * 3 := by norm_num
    rw [this, map_mul, h2, h3, one_mul]
  have h_step_35262 : w'.valuation L' 6 = 1 := by
    have := hv' 6 aux_sym_10106; rwa [map_ofNat] at this
  have h_step_30348 : w'.valuation L' 12 = 1 := by
    have := hv' 12 h12; rwa [map_ofNat] at this
  have h_step_12282 : w'.valuation L' (C.u : L') ^ 12 = w.valuation L aux_sym_2901.Δ ^ e := by
    rcases h_step_49023 with ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩
    · have h_step_8279 : (C • aux_sym_2901.baseChange L').c₄ = 1296 := by
        rw [hC]; unfold aux_sym_4300; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄]; norm_num
      rw [variableChange_c₄] at h_step_8279
      have h_step_2916 : (aux_sym_2901.baseChange L').c₄ = algebraMap L L' aux_sym_2901.c₄ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [h_step_2916] at h_step_8279
      have key : algebraMap L L' aux_sym_2901.c₄ = 6 ^ 4 * (C.u : L') ^ 4 := by
        have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
        linear_combination (C.u : L') ^ 4 * h_step_8279 - algebraMap L L' aux_sym_2901.c₄ *
          (((C.u⁻¹ : L'ˣ) : L') ^ 3 * (C.u : L') ^ 3 + ((C.u⁻¹ : L'ˣ) : L') ^ 2 * (C.u : L') ^ 2 +
            ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') + 1) * hinv
      have := congrArg (w'.valuation L') key
      rw [aux_sym_6589, map_mul, map_pow, map_pow, h_step_35262, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 3 e, pow_mul, this, ← pow_mul]
    · have h_step_46974 : (C • aux_sym_2901.baseChange L').c₆ = 46656 := by
        rw [hC]; unfold aux_sym_4300; simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆]; norm_num
      rw [variableChange_c₆] at h_step_46974
      have h_step_24054 : (aux_sym_2901.baseChange L').c₆ = algebraMap L L' aux_sym_2901.c₆ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      rw [h_step_24054] at h_step_46974
      have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
      have key : algebraMap L L' aux_sym_2901.c₆ = 6 ^ 6 * (C.u : L') ^ 6 := by
        have h_step_25839 : (((C.u⁻¹ : L'ˣ) : L') * (C.u : L')) ^ 6 = 1 := by rw [hinv, one_pow]
        linear_combination (C.u : L') ^ 6 * h_step_46974 - algebraMap L L' aux_sym_2901.c₆ * h_step_25839
      have := congrArg (w'.valuation L') key
      rw [aux_sym_6589, map_mul, map_pow, map_pow, h_step_35262, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 2 e, pow_mul, this, ← pow_mul]
  have h_step_47203 : aux_sym_6330 j₀ (algebraMap L L' θ) (T'.xRep 0) = algebraMap L L' ρ * T'.xRep 0 := by
    rcases h_step_49023 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [aux_sym_6330]
  rw [h_step_47203]
  set q := (l • T').xRep 0 - algebraMap L L' ρ * T'.xRep 0 with h_step_34025
  have hq : q * (12 * (C.u : L') ^ 2) = algebraMap L L'
      (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * aux_sym_2901.b₂) := by
    simp only [h_step_34025, map_add, map_mul, map_sub, map_ofNat, map_one]
    linear_combination (-12) * e1 + 12 * algebraMap L L' ρ * e2 - (1 - algebraMap L L' ρ) * hr
  have h_step_508 := congrArg (w'.valuation L') hq
  rw [aux_sym_6589, map_mul, map_mul, map_pow, h_step_30348, one_mul] at h_step_508
  have hlt : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * aux_sym_2901.b₂) ^ e <
      w'.valuation L' (C.u : L') ^ 2 := by
    apply lt_of_pow_lt_pow_left' 6
    rw [← pow_mul, mul_comm e 6, pow_mul, ← pow_mul _ 2 6, h_step_12282]
    exact pow_lt_pow_left₀ aux_sym_5944 zero_le he.ne'
  by_contra hcon
  have h1 : 1 ≤ w'.valuation L' q := not_lt.mp hcon
  have := le_mul_of_one_le_left' (a := w'.valuation L' (C.u : L') ^ 2) h1
  rw [h_step_508] at this
  exact absurd hlt (not_lt.mpr this)


end AuxNs4738

end AuxNs3019
