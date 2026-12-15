module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve
open scoped Classical

section Maps

variable {K L : Type} [Field K] [Field L]

private noncomputable def matrixLinearDef_1164 (f : K →+* L) : LaurentSeries K →+* LaurentSeries L where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

private theorem coeff_eq_lem_562 (f : K →+* L) (x : LaurentSeries K) (n : ℤ) :
    (matrixLinearDef_1164 f x).coeff n = f (x.coeff n) := rfl

private theorem poly_inj_ne_zero_lem (f : K →+* L) : Function.Injective (matrixLinearDef_1164 f) := by
  intro x y h
  ext n
  have h' := congrArg (fun z : LaurentSeries L ↦ z.coeff n) h
  simp only [coeff_eq_lem_562] at h'
  exact f.injective h'

private theorem abelian_heights_eq_lem_3132 (f : K →+* L) (x : K⟦X⟧) :
    matrixLinearDef_1164 f (HahnSeries.ofPowerSeries ℤ K x) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f x) := by
  ext n
  rw [coeff_eq_lem_562]
  rcases lt_or_ge n 0 with hn | hn
  · simp [PowerSeries.coeff_coe, hn]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]

private theorem abelian_heights_eq_lem_82 (f : K →+* L) :
    matrixLinearDef_1164 f (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  ext n
  rw [coeff_eq_lem_562, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem mvpoly_poly_eq_lem_2114 (f : K →+* L) (s : LaurentSeries K) (P : Polynomial K) :
    matrixLinearDef_1164 f (Polynomial.aeval s P) = Polynomial.aeval (matrixLinearDef_1164 f s) (P.map f) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, HahnSeries.algebraMap_apply',
    abelian_heights_eq_lem_3132]
  congr 1
  simp

private theorem abelian_heights_eq_lem_1762 {A B : Type} [CommRing A] [CommRing B] (F : A →+* B) (j₀ : ℤ)
    (t : A) : (abelianHeightsDef_358 j₀ t).map F = abelianHeightsDef_358 j₀ (F t) := by
  unfold abelianHeightsDef_358
  split_ifs <;> ext <;>
    simp only [neg_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_mul, neg_inj] <;>
    rw [map_ofNat]

private theorem abelian_heights_eq_lem_1600 (f : K →+* L) (j₀ : ℤ) :
    (abelianHeightsDef_486 K j₀).map (matrixLinearDef_1164 f) = abelianHeightsDef_486 L j₀ := by
  change (abelianHeightsDef_358 j₀ _).map _ = abelianHeightsDef_358 j₀ _
  rw [abelian_heights_eq_lem_1762, abelian_heights_eq_lem_82]

private theorem deriv_eq_lem_20 (f : K →+* L) (ψ : K⟦X⟧) :
    derivative (PowerSeries.map f ψ) = PowerSeries.map f (derivative ψ) := by
  ext n
  simp [coeff_derivative, PowerSeries.coeff_map]

end Maps

section Points

variable {A B : Type} [Field A] [Field B]

private noncomputable def schemesCurvesDef_512 (F : A →+* B) (W : WeierstrassCurve A) :
    W.toAffine.Point →+ (W.map F).toAffine.Point :=
  letI : Algebra A B := F.toAlgebra
  Affine.Point.map (W' := W) (S := A) (Algebra.ofId A B)

private theorem abelian_heights_eq_lem_992 (F : A →+* B) (W : WeierstrassCurve A) {x y : A}
    (h : W.toAffine.Nonsingular x y) (h' : (W.map F).toAffine.Nonsingular (F x) (F y)) :
    schemesCurvesDef_512 F W (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := rfl

private theorem inj_abs_eq_lem_24 (F : A →+* B) (W : WeierstrassCurve A) :
    Function.Injective (schemesCurvesDef_512 F W) := by
  let _ : Algebra A B := F.toAlgebra
  exact Affine.Point.map_injective (W' := W) (S := A) (Algebra.ofId A B)

private theorem abelian_heights_eq_lem_2988 (F : A →+* B) (W : WeierstrassCurve A) (P : W.toAffine.Point)
    (i : Fin 2) : (schemesCurvesDef_512 F W P).xRep i = F (P.xRep i) := by
  rcases P with _ | ⟨x, y, h⟩
  · change (schemesCurvesDef_512 F W 0).xRep i = F ((0 : W.toAffine.Point).xRep i)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases i <;> simp
  · rw [abelian_heights_eq_lem_992 F W h ((Affine.map_nonsingular _ F.injective x y).mpr h),
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    fin_cases i <;> simp

private noncomputable def abelianHeightsDef_116 (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst hW
  exact schemesCurvesDef_512 F W

private theorem abelian_heights_eq_lem_1066 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') {x y : A} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (F x) (F y)) :
    abelianHeightsDef_116 F hW (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := by
  subst hW
  rfl

private theorem inj_prop_lem_180 (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : Function.Injective (abelianHeightsDef_116 F hW) := by
  subst hW
  exact inj_abs_eq_lem_24 F W

private theorem abelian_heights_eq_lem_230 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (P : W.toAffine.Point) (i : Fin 2) :
    (abelianHeightsDef_116 F hW P).xRep i = F (P.xRep i) := by
  subst hW
  exact abelian_heights_eq_lem_2988 F W P i

private theorem abelian_heights_eq_lem_2782 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') : F (jInv W) = jInv W' := by
  subst hW
  simp only [jInv, map_div₀, map_pow, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

private theorem abelian_heights_eq_lem_790 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (p : ℕ) (P : W.toAffine.Point) :
    F (abelianHeightsDef_226 W p P) = abelianHeightsDef_226 W' p (abelianHeightsDef_116 F hW P) := by
  subst hW
  have hk : ∀ k : ℕ, k • abelianHeightsDef_116 F rfl P = abelianHeightsDef_116 F rfl (k • P) :=
    fun k ↦ (map_nsmul _ k P).symm
  simp only [abelianHeightsDef_226, abelianHeightsDef_502, twoCubic, hk, abelian_heights_eq_lem_230, WeierstrassCurve.map_c₄,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_Δ, map_div₀, map_mul, map_pow, map_sum, map_prod, map_add, map_ofNat]

end Points

section Transfer

variable {K L : Type} [Field K] [Field L]

private theorem abelian_heights_iff_lem_48 (f : K →+* L) (p : ℕ) (j₀ a b l : ℤ) (θ : K) :
    IsAbelianHeightsEqZeroPred p j₀ a b l (f θ) ↔ IsAbelianHeightsEqZeroPred p j₀ a b l θ := by
  have h₁ : f θ ^ 2 + 1 = f (θ ^ 2 + 1) := by simp
  have h₂ : f θ ^ 2 + f θ + 1 = f (θ ^ 2 + θ + 1) := by simp
  simp only [IsAbelianHeightsEqZeroPred, h₁, h₂, map_eq_zero_iff f f.injective]

private theorem abelian_heights_eq_lem_954 (f : K →+* L) (j₀ : ℤ) (θ x : K) :
    abelianHeightsDef_506 j₀ (f θ) (f x) = f (abelianHeightsDef_506 j₀ θ x) := by
  unfold abelianHeightsDef_506
  split_ifs <;> simp

private def IsDerivEqPred4 {R : Type} [CommRing R] (φ x y : R⟦X⟧) : Prop :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
    derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem abelian_heights_iff_lem_160 (f : K →+* L) (φ x y : K⟦X⟧) :
    IsDerivEqPred4 (PowerSeries.map f φ) (PowerSeries.map f x) (PowerSeries.map f y) ↔
      IsDerivEqPred4 φ x y := by
  refine Iff.trans ?_ (PowerSeries.map_injective f f.injective).eq_iff
  simp only [IsDerivEqPred4, map_mul, map_sub, map_add, map_pow, map_ofNat, deriv_eq_lem_20]

private theorem abelian_heights_iff_lem_20 (f : K →+* L) (j u : K) (φ : K⟦X⟧) :
    IsMvpolyPolyCoeffEqZeroPred2 (f j) (f u) (PowerSeries.map f φ) ↔ IsMvpolyPolyCoeffEqZeroPred2 j u φ := by
  have hx : PowerSeries.map f (C j + X) = C (f j) + X := by simp
  have hy : PowerSeries.map f (C j + φ) = C (f j) + PowerSeries.map f φ := by simp
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply] at h₀
      exact (map_eq_zero_iff f f.injective).mp h₀
    · rw [PowerSeries.coeff_map] at h₁
      exact f.injective h₁
    · rintro x y rfl rfl
      exact (abelian_heights_iff_lem_160 f φ _ _).mp (h₂ _ _ hx hy)
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply, h₀, map_zero]
    · rw [PowerSeries.coeff_map, h₁]
    · rintro x y rfl rfl
      have h := (abelian_heights_iff_lem_160 f φ (C j + X) (C j + φ)).mpr (h₂ _ _ rfl rfl)
      rwa [hx, hy] at h

private noncomputable abbrev abelianHeightsDef_432 (f : K →+* L) (j₀ : ℤ) :
    (abelianHeightsDef_486 K j₀).toAffine.Point →+ (abelianHeightsDef_486 L j₀).toAffine.Point :=
  abelianHeightsDef_116 (matrixLinearDef_1164 f) (abelian_heights_eq_lem_1600 f j₀)

private theorem poly_eq_lem_10 (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (φ : K⟦X⟧) (μ : ℕ) :
    matrixLinearDef_1164 f (abelianHeightsDef_226 (abelianHeightsDef_486 K j₀) p T - j₀ -
        Polynomial.aeval (jInv (abelianHeightsDef_486 K j₀) - j₀) (trunc μ φ)) =
      abelianHeightsDef_226 (abelianHeightsDef_486 L j₀) p (abelianHeightsDef_432 f j₀ T) - j₀ -
        Polynomial.aeval (jInv (abelianHeightsDef_486 L j₀) - j₀) (trunc μ (PowerSeries.map f φ)) := by
  rw [map_sub, map_sub, map_intCast, abelian_heights_eq_lem_790, mvpoly_poly_eq_lem_2114, map_sub, map_intCast,
    abelian_heights_eq_lem_2782 (matrixLinearDef_1164 f) (abelian_heights_eq_lem_1600 f j₀), trunc_map]

private theorem abelian_heights_eq_lem_2032 (f : K →+* L) (j₀ : ℤ) (g : K⟦X⟧) (μ : ℕ) :
    matrixLinearDef_1164 f ((jInv (abelianHeightsDef_486 K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g) =
      (jInv (abelianHeightsDef_486 L j₀) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f g) := by
  rw [map_mul, map_pow, map_sub, map_intCast, abelian_heights_eq_lem_2782 (matrixLinearDef_1164 f) (abelian_heights_eq_lem_1600 f j₀),
    abelian_heights_eq_lem_3132]

private theorem abelian_heights_prop_lem_582 (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (φ : K⟦X⟧) (h : IsAbelianHeightsPropPred16 p j₀ T φ) :
    IsAbelianHeightsPropPred16 p j₀ (abelianHeightsDef_432 f j₀ T) (PowerSeries.map f φ) := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, h.1, map_zero]
  · obtain ⟨g, hg⟩ := h.2 μ
    exact ⟨PowerSeries.map f g, by rw [← poly_eq_lem_10, ← abelian_heights_eq_lem_2032, hg]⟩

private theorem abelian_heights_eq_lem_512 (f : K →+* L) (j₀ : ℤ)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (k : ℕ) :
    (k • abelianHeightsDef_432 f j₀ T).xRep 0 = matrixLinearDef_1164 f ((k • T).xRep 0) := by
  rw [← map_nsmul, abelian_heights_eq_lem_230]

end Transfer


section Descent

variable {K L : Type} [Field K] [Field L]

private theorem abelian_heights_eq_lem_816 (f : K →+* L) (z : K⟦X⟧) :
    constantCoeff (PowerSeries.map f z) = f (constantCoeff z) := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply]

private theorem abelian_heights_eq_of_coeff_lem_4 (K₀ : Subfield K) (x : LaurentSeries K)
    (hx : ∀ n, x.coeff n ∈ K₀) : ∃ z : LaurentSeries K₀, matrixLinearDef_1164 K₀.subtype z = x :=
  ⟨{ coeff := fun n ↦ ⟨x.coeff n, hx n⟩
     isPWO_support' := x.isPWO_support.mono fun _ hn h ↦ hn (Subtype.ext h) }, by ext; rfl⟩

private theorem abelian_heights_eq_of_coeff_lem (K₀ : Subfield K) (x : K⟦X⟧) (hx : ∀ n, coeff n x ∈ K₀) :
    ∃ z : K₀⟦X⟧, PowerSeries.map K₀.subtype z = x :=
  ⟨PowerSeries.mk fun n ↦ ⟨coeff n x, hx n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

end Descent

theorem coeff_abs_exists_lem_2 : IsAbelianHeightsEqPred266 := by
  intro h_eq_hyp_2418 hC K _ _ p j₀ a b l θ T x₁ h_step_hyp_49506 φ hp prop_fld_1748 h_step_hyp_44144 hT hx₁ h_step_hyp_15924 hc h_step_hyp_47926
  rcases T with _ | ⟨x, y, hxy⟩
  · exact absurd (hT.symm.trans addOrderOf_zero) hp.ne_one
  choose g hg using h_step_hyp_47926.2
  obtain ⟨K₀, hθ, hx, hy, h_step_hyp_62942, h_step_hyp_50546, h_measurable_hyp_72, hgm, hK₀⟩ : ∃ K₀ : Subfield K, θ ∈ K₀ ∧
      (∀ n, x.coeff n ∈ K₀) ∧ (∀ n, y.coeff n ∈ K₀) ∧ (∀ n, coeff n x₁ ∈ K₀) ∧
      (∀ n, coeff n h_step_hyp_49506 ∈ K₀) ∧ (∀ n, coeff n φ ∈ K₀) ∧ (∀ μ n, coeff n (g μ) ∈ K₀) ∧
      Countable K₀ := by
    let S : Set K := insert θ (Set.range x.coeff ∪ Set.range y.coeff ∪ Set.range (coeff · x₁) ∪
      Set.range (coeff · h_step_hyp_49506) ∪ Set.range (coeff · φ) ∪
      Set.range fun q : ℕ × ℕ ↦ coeff q.2 (g q.1))
    have hS : S.Countable :=
      ((((((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).insert θ
    refine ⟨Subfield.closure S, Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]),
      fun μ n ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨(μ, n), rfl⟩)), ?_⟩
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hS) le_rfl)
  have : CharZero K₀ := K₀.subtype.charZero
  obtain ⟨e⟩ := h_eq_hyp_2418 K₀
  obtain ⟨val_fld_6330, rfl⟩ : ∃ val_fld_6330 : K₀, K₀.subtype val_fld_6330 = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨x₀, rfl⟩ := abelian_heights_eq_of_coeff_lem_4 K₀ x hx
  obtain ⟨y₀, rfl⟩ := abelian_heights_eq_of_coeff_lem_4 K₀ y hy
  obtain ⟨h_step_hyp_41312, rfl⟩ := abelian_heights_eq_of_coeff_lem K₀ x₁ h_step_hyp_62942
  obtain ⟨h_step_hyp_21048, rfl⟩ := abelian_heights_eq_of_coeff_lem K₀ h_step_hyp_49506 h_step_hyp_50546
  obtain ⟨φ₀, rfl⟩ := abelian_heights_eq_of_coeff_lem K₀ φ h_measurable_hyp_72
  choose g₀ hg₀ using fun μ ↦ abelian_heights_eq_of_coeff_lem K₀ (g μ) (hgm μ)
  have h₀ : (abelianHeightsDef_486 K₀ j₀).toAffine.Nonsingular x₀ y₀ := by
    refine (Affine.map_nonsingular _ (poly_inj_ne_zero_lem K₀.subtype) x₀ y₀).mp ?_
    have hxy' := hxy
    rw [← abelian_heights_eq_lem_1600 K₀.subtype j₀] at hxy'
    exact hxy'
  set T₀ : (abelianHeightsDef_486 K₀ j₀).toAffine.Point := Affine.Point.some x₀ y₀ h₀
  have h_step_hyp_26376 : abelianHeightsDef_432 K₀.subtype j₀ T₀ = Affine.Point.some _ _ hxy :=
    abelian_heights_eq_lem_1066 _ _ h₀ hxy
  rw [← h_step_hyp_26376] at hT hx₁ h_step_hyp_15924 hg
  have hT₀ : addOrderOf T₀ = p :=
    (addOrderOf_injective _ (inj_prop_lem_180 _ _) T₀).symm.trans hT
  have h_step_hyp_46904 : T₀.xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ h_step_hyp_41312 := poly_inj_ne_zero_lem K₀.subtype
    (by rw [abelian_heights_eq_lem_3132, ← hx₁, abelian_heights_eq_lem_230])
  have h_eq_hyp_2732 : (l • T₀).xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ h_step_hyp_21048 :=
    poly_inj_ne_zero_lem K₀.subtype (by rw [abelian_heights_eq_lem_3132, ← h_step_hyp_15924, abelian_heights_eq_lem_512])
  have hc₀ : constantCoeff h_step_hyp_21048 = abelianHeightsDef_506 j₀ val_fld_6330 (constantCoeff h_step_hyp_41312) := by
    apply K₀.subtype.injective
    rw [← abelian_heights_eq_lem_954, ← abelian_heights_eq_lem_816, ← abelian_heights_eq_lem_816]
    exact hc
  have h_step_hyp_61578 : IsAbelianHeightsEqZeroPred p j₀ a b l val_fld_6330 := (abelian_heights_iff_lem_48 K₀.subtype p j₀ a b l val_fld_6330).mp h_step_hyp_44144
  have h_step_hyp_47836 : IsAbelianHeightsPropPred16 p j₀ T₀ φ₀ := by
    refine ⟨K₀.subtype.injective ?_, fun μ ↦ ⟨g₀ μ, poly_inj_ne_zero_lem K₀.subtype ?_⟩⟩
    · rw [map_zero, ← abelian_heights_eq_lem_816]
      exact h_step_hyp_47926.1
    · rw [poly_eq_lem_10, abelian_heights_eq_lem_2032, hg₀]
      exact hg μ
  have h_step_hyp_40584 := hC p j₀ a b l (e val_fld_6330) (abelianHeightsDef_432 e j₀ T₀) (PowerSeries.map e h_step_hyp_41312)
    (PowerSeries.map e h_step_hyp_21048) (PowerSeries.map e φ₀) hp prop_fld_1748
    ((abelian_heights_iff_lem_48 e p j₀ a b l val_fld_6330).mpr h_step_hyp_61578)
    ((addOrderOf_injective _ (inj_prop_lem_180 _ _) T₀).trans hT₀)
    (by rw [abelian_heights_eq_lem_230, h_step_hyp_46904, abelian_heights_eq_lem_3132])
    (by rw [abelian_heights_eq_lem_512, h_eq_hyp_2732, abelian_heights_eq_lem_3132])
    (by rw [abelian_heights_eq_lem_816, abelian_heights_eq_lem_816, hc₀, abelian_heights_eq_lem_954])
    (abelian_heights_prop_lem_582 e p j₀ T₀ φ₀ h_step_hyp_47836)
  rw [PowerSeries.coeff_map, ← map_intCast e j₀] at h_step_hyp_40584
  rw [PowerSeries.coeff_map, ← map_intCast K₀.subtype j₀]
  exact (abelian_heights_iff_lem_20 K₀.subtype _ _ _).mpr ((abelian_heights_iff_lem_20 e _ _ _).mp h_step_hyp_40584)

end Corollaries
