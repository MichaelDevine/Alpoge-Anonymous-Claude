module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace AuxNs3019
namespace WeierstrassNumberFieldNs7
open IsDedekindDomain NumberField WeierstrassCurve Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private lemma aux_eq_lem_11785 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (aux_sym_6589 : IsNonarchimedean v)
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (aux_sym_6589 a b).trans (max_le le_rfl h.le)
  · by_contra! h'
    have : v a ≤ max (v (a + b)) (v (-b)) := by simpa using aux_sym_6589 (a + b) (-b)
    rw [AbsoluteValue.map_neg] at this
    exact absurd this (not_le.mpr (max_lt h' h))

private lemma aux_le_lem_10617 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (aux_sym_6589 : IsNonarchimedean v)
    (n : ℕ) : v n ≤ 1 :=
  aux_sym_6589.apply_natCast_le_one (by simp) (by simp)

section Node

variable {K : Type} [Field K]

private noncomputable def weierstrassDef_5 (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

private lemma aux_eq_lem_3643 (j : K) : (weierstrassDef_5 j).b₂ = 1 := by
  simp [weierstrassDef_5, WeierstrassCurve.b₂]

private lemma aux_eq_lem_16324 (j : K) : (weierstrassDef_5 j).b₄ = -72 / (j - 1728) := by
  simp [weierstrassDef_5, WeierstrassCurve.b₄]; ring

private lemma aux_eq_lem_12807 (j : K) : (weierstrassDef_5 j).b₆ = -4 / (j - 1728) := by
  simp [weierstrassDef_5, WeierstrassCurve.b₆]; ring

private lemma aux_eq_lem_10496 (j : K) (hD : j - 1728 ≠ 0) :
    (weierstrassDef_5 j).b₈ = -(j - 1728 + 1296) / (j - 1728) ^ 2 := by
  simp [weierstrassDef_5, WeierstrassCurve.b₈]; field_simp; ring

private lemma aux_eq_lem_6396 (j : K) (hD : j - 1728 ≠ 0) : (weierstrassDef_5 j).c₄ = j / (j - 1728) := by
  simp [weierstrassDef_5, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; field_simp; ring

private lemma aux_eq_lem_11035 (j : K) (hD : j - 1728 ≠ 0) : (weierstrassDef_5 j).c₆ = -j / (j - 1728) := by
  simp [weierstrassDef_5, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]; field_simp; ring

private lemma aux_eq_lem_7880 (j : K) (hD : j - 1728 ≠ 0) : (weierstrassDef_5 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp [weierstrassDef_5, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; field_simp; ring

private lemma aux_eq_lem_10646 (j : K) (hj : j ≠ 0) (hD : j - 1728 ≠ 0) : (weierstrassDef_5 j).c₄ ^ 3 / (weierstrassDef_5 j).Δ = j := by
  rw [aux_eq_lem_6396 j hD, aux_eq_lem_7880 j hD]; field_simp

private lemma aux_eq_lem_16631 (u a b : K) (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    u⁻¹ ^ 4 * a * b / (u⁻¹ ^ 6 * b * a) = u ^ 2 := by
  field_simp

private lemma aux_eq_lem_1326 [CharZero K] (u b r : K) (hu : u ≠ 0) :
    (u ^ 2 * (u⁻¹ ^ 2 * (b + 12 * r)) - b) / 12 = r := by
  field_simp; ring

end Node

private lemma alg_hom_eq_of_weierstrass_lem_2 (W : WeierstrassCurve F) [(W.baseChange (AlgebraicClosure F)).IsElliptic] :
    (W.baseChange (AlgebraicClosure F)).j = algebraMap F _ (W.c₄ ^ 3 / W.Δ) := by
  simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, map_div₀, map_pow]
  ring

theorem aux_lem_5303 (h_step_9551 : weierstrassDef_73) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (aux_sym_6589 : IsNonarchimedean v) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : 1 < v (algebraMap F (AlgebraicClosure F) (aux_sym_4971 W))) :
    ∃ (aux_sym_5737 : WeierstrassCurve F) (aux_sym_8753 r : F), aux_sym_5737.Δ ≠ 0 ∧ aux_sym_8753 ≠ 0 ∧
      weierstrassDef_52 v (aux_sym_5737.baseChange (AlgebraicClosure F)) ∧
      v (algebraMap F (AlgebraicClosure F) aux_sym_5737.Δ) * v (algebraMap F (AlgebraicClosure F) (aux_sym_4971 W)) = 1 ∧
      ∃ e : auxDef_4766 aux_sym_5737 ≃+ auxDef_4766 W, ∀ P, P ≠ 0 →
        (e P).xRep 0 = algebraMap F _ aux_sym_8753 * P.xRep 0 + algebraMap F _ r := by
  set K := AlgebraicClosure F
  set j := aux_sym_4971 W with h_step_49728
  set φ := algebraMap F K with hφ
  set x := v (φ j) with hx
  have hx0 : 0 < x := by linarith
  have hj0 : j ≠ 0 := by intro h; rw [hx, h, map_zero, map_zero] at hj; linarith
  have h_step_41736 : ∀ n : ℕ, v (φ n) < x := fun n => by
    rw [map_natCast]; exact (aux_le_lem_10617 aux_sym_6589 n).trans_lt hj
  have hD : v (φ (j - 1728)) = x := by
    rw [map_sub, sub_eq_add_neg]
    refine aux_eq_lem_11785 aux_sym_6589 ?_
    rw [AbsoluteValue.map_neg]; simpa using h_step_41736 1728
  have hD0 : j - 1728 ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hD; linarith
  have hD' : v (φ (j - 1728 + 1296)) = x := by
    rw [map_add, ← hD]
    refine aux_eq_lem_11785 aux_sym_6589 ?_
    rw [hD]; simpa using h_step_41736 1296
  set aux_sym_5737 := weierstrassDef_5 j with h_step_30850
  have h_step_36501 : aux_sym_5737.Δ ≠ 0 := by rw [h_step_30850, aux_eq_lem_7880 j hD0]; exact div_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hD0)
  have h_step_2926 : v (φ aux_sym_5737.b₈) = x⁻¹ := by
    rw [h_step_30850, aux_eq_lem_10496 j hD0, map_div₀, map_neg, map_pow, map_div₀, AbsoluteValue.map_neg,
      map_pow, hD', hD]; field_simp
  have h_step_34045 : v (φ aux_sym_5737.b₄) ≤ x⁻¹ := by
    rw [h_step_30850, aux_eq_lem_16324 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-72)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using aux_le_lem_10617 aux_sym_6589 72
    nlinarith [inv_pos.mpr hx0]
  have h_step_30172 : v (φ aux_sym_5737.b₆) ≤ x⁻¹ := by
    rw [h_step_30850, aux_eq_lem_12807 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-4)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using aux_le_lem_10617 aux_sym_6589 4
    nlinarith [inv_pos.mpr hx0]
  have aux_sym_10268 : weierstrassDef_52 v (aux_sym_5737.baseChange K) := by
    simp only [weierstrassDef_52, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]
    refine ⟨by rw [h_step_30850, aux_eq_lem_3643, map_one, AbsoluteValue.map_one], by rw [h_step_2926]; exact h_step_34045,
      by rw [h_step_2926]; exact h_step_30172, by rw [h_step_2926]; exact inv_lt_one_of_one_lt₀ hj, ?_⟩
    intro h; rw [h, AbsoluteValue.map_zero] at h_step_2926; exact (inv_pos.mpr hx0).ne' h_step_2926.symm
  have h_step_38616 : v (φ aux_sym_5737.Δ) * x = 1 := by
    rw [h_step_30850, aux_eq_lem_7880 j hD0, map_div₀, map_pow, map_pow, map_div₀, map_pow,
      map_pow, hD]; field_simp; rfl
  set E := W.baseChange K with hE
  set E' := aux_sym_5737.baseChange K with h_step_42058
  have h_step_34412 : E.IsElliptic := ⟨by
    rw [hE, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr hΔ)⟩
  have h_step_45286 : E'.IsElliptic := ⟨by
    rw [h_step_42058, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr h_step_36501)⟩
  have h_step_34372 : E.j = E'.j := by
    rw [@alg_hom_eq_of_weierstrass_lem_2 F _ _ W h_step_34412, @alg_hom_eq_of_weierstrass_lem_2 F _ _ aux_sym_5737 h_step_45286, h_step_30850, aux_eq_lem_10646 j hj0 hD0]; rfl
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq E E' h_step_34372
  have h_step_8279 : φ aux_sym_5737.c₄ = (C.u⁻¹ : Kˣ) ^ 4 * φ W.c₄ := by
    have := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at this
    simpa [hE, h_step_42058, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] using this.symm
  have h_step_46974 : φ aux_sym_5737.c₆ = (C.u⁻¹ : Kˣ) ^ 6 * φ W.c₆ := by
    have := congrArg WeierstrassCurve.c₆ hC
    rw [WeierstrassCurve.variableChange_c₆] at this
    simpa [hE, h_step_42058, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆] using this.symm
  have hb2 : φ aux_sym_5737.b₂ = (C.u⁻¹ : Kˣ) ^ 2 * (φ W.b₂ + 12 * C.r) := by
    have := congrArg WeierstrassCurve.b₂ hC
    rw [WeierstrassCurve.variableChange_b₂] at this
    simpa [hE, h_step_42058, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using this.symm
  have h_step_8295 : W.c₄ ≠ 0 := by
    intro h; apply hj0; rw [h_step_49728, aux_sym_4971, h]; simp
  have h_step_41727 : aux_sym_5737.c₆ ≠ 0 := by
    rw [h_step_30850, aux_eq_lem_11035 j hD0]; exact div_ne_zero (neg_ne_zero.mpr hj0) hD0
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  set aux_sym_8753 := aux_sym_5737.c₄ * W.c₆ / (aux_sym_5737.c₆ * W.c₄) with hu2
  have h_step_50719 : φ W.c₆ ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr h_step_41727; rw [h_step_46974, h, mul_zero]
  have h_step_46857 : φ aux_sym_8753 = (C.u : K) ^ 2 := by
    rw [hu2, map_div₀, map_mul, map_mul, h_step_8279, h_step_46974]
    have : φ W.c₄ ≠ 0 := (map_ne_zero φ).mpr h_step_8295
    simp only [Units.val_inv_eq_inv_val]
    exact aux_eq_lem_16631 _ _ _ hu0 this h_step_50719
  set r := (aux_sym_8753 * aux_sym_5737.b₂ - W.b₂) / 12 with hr
  have h_step_16293 : φ r = C.r := by
    rw [hr, map_div₀, map_sub, map_mul, h_step_46857, hb2]
    simp only [Units.val_inv_eq_inv_val]
    rw [map_ofNat]
    exact aux_eq_lem_1326 _ _ _ hu0
  have h_step_38763 : aux_sym_8753 ≠ 0 := by
    intro h; apply pow_ne_zero 2 hu0; rw [← h_step_46857, h, map_zero]
  refine ⟨aux_sym_5737, aux_sym_8753, r, h_step_36501, h_step_38763, aux_sym_10268, by rw [hx] at h_step_38616; exact h_step_38616, ?_⟩
  have h := h_step_9551 K E C
  rw [hC] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun P hP => ?_⟩
  rw [he P hP, h_step_46857, h_step_16293]

end WeierstrassNumberFieldNs7
end AuxNs3019
