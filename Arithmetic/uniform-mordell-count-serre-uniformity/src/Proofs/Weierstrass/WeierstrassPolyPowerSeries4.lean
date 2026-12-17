module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve
open scoped Classical

section Maps

variable {K L : Type} [Field K] [Field L]

private noncomputable def laurentRingHomDef_2 (f : K →+* L) : LaurentSeries K →+* LaurentSeries L where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

private theorem coeff_eq_of_laurent_ring_hom_lem_6 (f : K →+* L) (x : LaurentSeries K) (n : ℤ) :
    (laurentRingHomDef_2 f x).coeff n = f (x.coeff n) := rfl

private theorem aux_sym_4156 (f : K →+* L) : Function.Injective (laurentRingHomDef_2 f) := by
  intro x y h
  ext n
  have h' := congrArg (fun z : LaurentSeries L ↦ z.coeff n) h
  simp only [coeff_eq_of_laurent_ring_hom_lem_6] at h'
  exact f.injective h'

private theorem power_series_laurent_of_ring_hom_lem_2 (f : K →+* L) (x : K⟦X⟧) :
    laurentRingHomDef_2 f (HahnSeries.ofPowerSeries ℤ K x) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f x) := by
  ext n
  rw [coeff_eq_of_laurent_ring_hom_lem_6]
  rcases lt_or_ge n 0 with hn | hn
  · simp [PowerSeries.coeff_coe, hn]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]

private theorem laurent_eq_of_ring_hom_lem (f : K →+* L) :
    laurentRingHomDef_2 f (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  ext n
  rw [coeff_eq_of_laurent_ring_hom_lem_6, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem aeval_of_laurent_ring_hom_lem (f : K →+* L) (s : LaurentSeries K) (P : Polynomial K) :
    laurentRingHomDef_2 f (Polynomial.aeval s P) = Polynomial.aeval (laurentRingHomDef_2 f s) (P.map f) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, HahnSeries.algebraMap_apply',
    power_series_laurent_of_ring_hom_lem_2]
  congr 1
  simp

private theorem eq_of_ring_hom_lem_251 {A B : Type} [CommRing A] [CommRing B] (F : A →+* B) (j₀ : ℤ)
    (t : A) : (aux_sym_4300 j₀ t).map F = aux_sym_4300 j₀ (F t) := by
  unfold aux_sym_4300
  split_ifs <;> ext <;>
    simp only [neg_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_mul, neg_inj] <;>
    rw [map_ofNat]

private theorem eq_of_ring_hom_lem_232 (f : K →+* L) (j₀ : ℤ) :
    (weierstrassLaurentDef K j₀).map (laurentRingHomDef_2 f) = weierstrassLaurentDef L j₀ := by
  change (aux_sym_4300 j₀ _).map _ = aux_sym_4300 j₀ _
  rw [eq_of_ring_hom_lem_251, laurent_eq_of_ring_hom_lem]

private theorem aux_lem_471 (f : K →+* L) (ψ : K⟦X⟧) :
    derivative (PowerSeries.map f ψ) = PowerSeries.map f (derivative ψ) := by
  ext n
  simp [coeff_derivative, PowerSeries.coeff_map]

end Maps

section Points

variable {A B : Type} [Field A] [Field B]

private noncomputable def auxDef_7842 (F : A →+* B) (W : WeierstrassCurve A) :
    W.toAffine.Point →+ (W.map F).toAffine.Point :=
  letI : Algebra A B := F.toAlgebra
  Affine.Point.map (W' := W) (S := A) (Algebra.ofId A B)

private theorem eq_of_weierstrass_ring_hom_lem_9 (F : A →+* B) (W : WeierstrassCurve A) {x y : A}
    (h : W.toAffine.Nonsingular x y) (h' : (W.map F).toAffine.Nonsingular (F x) (F y)) :
    auxDef_7842 F W (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := rfl

private theorem aux_injective_lem_267 (F : A →+* B) (W : WeierstrassCurve A) :
    Function.Injective (auxDef_7842 F W) := by
  let _ : Algebra A B := F.toAlgebra
  exact Affine.Point.map_injective (W' := W) (S := A) (Algebra.ofId A B)

private theorem eq_of_weierstrass_lem_88 (F : A →+* B) (W : WeierstrassCurve A) (P : W.toAffine.Point)
    (i : Fin 2) : (auxDef_7842 F W P).xRep i = F (P.xRep i) := by
  rcases P with _ | ⟨x, y, h⟩
  · change (auxDef_7842 F W 0).xRep i = F ((0 : W.toAffine.Point).xRep i)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases i <;> simp
  · rw [eq_of_weierstrass_ring_hom_lem_9 F W h ((Affine.map_nonsingular _ F.injective x y).mpr h),
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    fin_cases i <;> simp

private noncomputable def weierstrassRingHomDef (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst hW
  exact auxDef_7842 F W

private theorem eq_of_weierstrass_ring_hom_lem_10 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') {x y : A} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (F x) (F y)) :
    weierstrassRingHomDef F hW (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := by
  subst hW
  rfl

private theorem injective_of_weierstrass_ring_hom_lem (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : Function.Injective (weierstrassRingHomDef F hW) := by
  subst hW
  exact aux_injective_lem_267 F W

private theorem eq_of_weierstrass_ring_hom_lem_2 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (P : W.toAffine.Point) (i : Fin 2) :
    (weierstrassRingHomDef F hW P).xRep i = F (P.xRep i) := by
  subst hW
  exact eq_of_weierstrass_lem_88 F W P i

private theorem eq_of_weierstrass_ring_hom_lem_21 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') : F (aux_sym_4971 W) = aux_sym_4971 W' := by
  subst hW
  simp only [aux_sym_4971, map_div₀, map_pow, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

private theorem eq_of_weierstrass_ring_hom_lem_7 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (p : ℕ) (P : W.toAffine.Point) :
    F (weierstrassFinsetSumDef_2 W p P) = weierstrassFinsetSumDef_2 W' p (weierstrassRingHomDef F hW P) := by
  subst hW
  have hk : ∀ k : ℕ, k • weierstrassRingHomDef F rfl P = weierstrassRingHomDef F rfl (k • P) :=
    fun k ↦ (map_nsmul _ k P).symm
  simp only [weierstrassFinsetSumDef_2, weierstrassFinsetProdDef, aux_sym_6085, hk, eq_of_weierstrass_ring_hom_lem_2, WeierstrassCurve.map_c₄,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_Δ, map_div₀, map_mul, map_pow, map_sum, map_prod, map_add, map_ofNat]

end Points

section Transfer

variable {K L : Type} [Field K] [Field L]

private theorem iff_of_ring_hom_lem_11 (f : K →+* L) (p : ℕ) (j₀ a b l : ℤ) (θ : K) :
    auxDef_806 p j₀ a b l (f θ) ↔ auxDef_806 p j₀ a b l θ := by
  have h₁ : f θ ^ 2 + 1 = f (θ ^ 2 + 1) := by simp
  have h₂ : f θ ^ 2 + f θ + 1 = f (θ ^ 2 + θ + 1) := by simp
  simp only [auxDef_806, h₁, h₂, map_eq_zero_iff f f.injective]

private theorem eq_of_ring_hom_lem_143 (f : K →+* L) (j₀ : ℤ) (θ x : K) :
    aux_sym_6330 j₀ (f θ) (f x) = f (aux_sym_6330 j₀ θ x) := by
  unfold aux_sym_6330
  split_ifs <;> simp

private def powerSeriesDef_13 {R : Type} [CommRing R] (φ x y : R⟦X⟧) : Prop :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
    derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem power_series_iff_of_ring_hom_lem_2 (f : K →+* L) (φ x y : K⟦X⟧) :
    powerSeriesDef_13 (PowerSeries.map f φ) (PowerSeries.map f x) (PowerSeries.map f y) ↔
      powerSeriesDef_13 φ x y := by
  refine Iff.trans ?_ (PowerSeries.map_injective f f.injective).eq_iff
  simp only [powerSeriesDef_13, map_mul, map_sub, map_add, map_pow, map_ofNat, aux_lem_471]

private theorem power_series_iff_of_ring_hom_lem (f : K →+* L) (j u : K) (φ : K⟦X⟧) :
    auxDef_9398 (f j) (f u) (PowerSeries.map f φ) ↔ auxDef_9398 j u φ := by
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
      exact (power_series_iff_of_ring_hom_lem_2 f φ _ _).mp (h₂ _ _ hx hy)
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply, h₀, map_zero]
    · rw [PowerSeries.coeff_map, h₁]
    · rintro x y rfl rfl
      have h := (power_series_iff_of_ring_hom_lem_2 f φ (C j + X) (C j + φ)).mpr (h₂ _ _ rfl rfl)
      rwa [hx, hy] at h

private noncomputable abbrev ringHomDef_74 (f : K →+* L) (j₀ : ℤ) :
    (weierstrassLaurentDef K j₀).toAffine.Point →+ (weierstrassLaurentDef L j₀).toAffine.Point :=
  weierstrassRingHomDef (laurentRingHomDef_2 f) (eq_of_ring_hom_lem_232 f j₀)

private theorem poly_power_series_of_ring_hom_lem (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (φ : K⟦X⟧) (μ : ℕ) :
    laurentRingHomDef_2 f (weierstrassFinsetSumDef_2 (weierstrassLaurentDef K j₀) p T - j₀ -
        Polynomial.aeval (aux_sym_4971 (weierstrassLaurentDef K j₀) - j₀) (trunc μ φ)) =
      weierstrassFinsetSumDef_2 (weierstrassLaurentDef L j₀) p (ringHomDef_74 f j₀ T) - j₀ -
        Polynomial.aeval (aux_sym_4971 (weierstrassLaurentDef L j₀) - j₀) (trunc μ (PowerSeries.map f φ)) := by
  rw [map_sub, map_sub, map_intCast, eq_of_weierstrass_ring_hom_lem_7, aeval_of_laurent_ring_hom_lem, map_sub, map_intCast,
    eq_of_weierstrass_ring_hom_lem_21 (laurentRingHomDef_2 f) (eq_of_ring_hom_lem_232 f j₀), trunc_map]

private theorem power_series_laurent_of_ring_hom_lem (f : K →+* L) (j₀ : ℤ) (g : K⟦X⟧) (μ : ℕ) :
    laurentRingHomDef_2 f ((aux_sym_4971 (weierstrassLaurentDef K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g) =
      (aux_sym_4971 (weierstrassLaurentDef L j₀) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f g) := by
  rw [map_mul, map_pow, map_sub, map_intCast, eq_of_weierstrass_ring_hom_lem_21 (laurentRingHomDef_2 f) (eq_of_ring_hom_lem_232 f j₀),
    power_series_laurent_of_ring_hom_lem_2]

private theorem power_series_of_ring_hom_lem (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (φ : K⟦X⟧) (h : polyPowerSeriesLaurentDef_2 p j₀ T φ) :
    polyPowerSeriesLaurentDef_2 p j₀ (ringHomDef_74 f j₀ T) (PowerSeries.map f φ) := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, h.1, map_zero]
  · obtain ⟨g, hg⟩ := h.2 μ
    exact ⟨PowerSeries.map f g, by rw [← poly_power_series_of_ring_hom_lem, ← power_series_laurent_of_ring_hom_lem, hg]⟩

private theorem eq_of_ring_hom_lem_91 (f : K →+* L) (j₀ : ℤ)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (k : ℕ) :
    (k • ringHomDef_74 f j₀ T).xRep 0 = laurentRingHomDef_2 f ((k • T).xRep 0) := by
  rw [← map_nsmul, eq_of_weierstrass_ring_hom_lem_2]

end Transfer


section Descent

variable {K L : Type} [Field K] [Field L]

private theorem power_series_eq_of_ring_hom_lem_3 (f : K →+* L) (z : K⟦X⟧) :
    constantCoeff (PowerSeries.map f z) = f (constantCoeff z) := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply]

private theorem laurent_eq_of_subfield_coeff_lem (K₀ : Subfield K) (x : LaurentSeries K)
    (hx : ∀ n, x.coeff n ∈ K₀) : ∃ z : LaurentSeries K₀, laurentRingHomDef_2 K₀.subtype z = x :=
  ⟨{ coeff := fun n ↦ ⟨x.coeff n, hx n⟩
     isPWO_support' := x.isPWO_support.mono fun _ hn h ↦ hn (Subtype.ext h) }, by ext; rfl⟩

private theorem aux_sym_5390 (K₀ : Subfield K) (x : K⟦X⟧) (hx : ∀ n, coeff n x ∈ K₀) :
    ∃ z : K₀⟦X⟧, PowerSeries.map K₀.subtype z = x :=
  ⟨PowerSeries.mk fun n ↦ ⟨coeff n x, hx n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

end Descent

theorem aux_lem_19421 : auxDef_3345 := by
  intro h_step_13798 hC K _ _ p j₀ a b l θ T x₁ h_step_43829 φ hp aux_sym_8215 h_step_38998 hT hx₁ h_step_14039 hc h_step_42392
  rcases T with _ | ⟨x, y, hxy⟩
  · exact absurd (hT.symm.trans addOrderOf_zero) hp.ne_one
  choose g hg using h_step_42392.2
  obtain ⟨K₀, hθ, hx, hy, h_step_55719, h_step_44741, h_step_32964, hgm, hK₀⟩ : ∃ K₀ : Subfield K, θ ∈ K₀ ∧
      (∀ n, x.coeff n ∈ K₀) ∧ (∀ n, y.coeff n ∈ K₀) ∧ (∀ n, coeff n x₁ ∈ K₀) ∧
      (∀ n, coeff n h_step_43829 ∈ K₀) ∧ (∀ n, coeff n φ ∈ K₀) ∧ (∀ μ n, coeff n (g μ) ∈ K₀) ∧
      Countable K₀ := by
    let S : Set K := insert θ (Set.range x.coeff ∪ Set.range y.coeff ∪ Set.range (coeff · x₁) ∪
      Set.range (coeff · h_step_43829) ∪ Set.range (coeff · φ) ∪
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
  obtain ⟨e⟩ := h_step_13798 K₀
  obtain ⟨aux_sym_10320, rfl⟩ : ∃ aux_sym_10320 : K₀, K₀.subtype aux_sym_10320 = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨x₀, rfl⟩ := laurent_eq_of_subfield_coeff_lem K₀ x hx
  obtain ⟨y₀, rfl⟩ := laurent_eq_of_subfield_coeff_lem K₀ y hy
  obtain ⟨h_step_36466, rfl⟩ := aux_sym_5390 K₀ x₁ h_step_55719
  obtain ⟨h_step_18628, rfl⟩ := aux_sym_5390 K₀ h_step_43829 h_step_44741
  obtain ⟨φ₀, rfl⟩ := aux_sym_5390 K₀ φ h_step_32964
  choose g₀ hg₀ using fun μ ↦ aux_sym_5390 K₀ (g μ) (hgm μ)
  have h₀ : (weierstrassLaurentDef K₀ j₀).toAffine.Nonsingular x₀ y₀ := by
    refine (Affine.map_nonsingular _ (aux_sym_4156 K₀.subtype) x₀ y₀).mp ?_
    have hxy' := hxy
    rw [← eq_of_ring_hom_lem_232 K₀.subtype j₀] at hxy'
    exact hxy'
  set T₀ : (weierstrassLaurentDef K₀ j₀).toAffine.Point := Affine.Point.some x₀ y₀ h₀
  have h_step_23329 : ringHomDef_74 K₀.subtype j₀ T₀ = Affine.Point.some _ _ hxy :=
    eq_of_weierstrass_ring_hom_lem_10 _ _ h₀ hxy
  rw [← h_step_23329] at hT hx₁ h_step_14039 hg
  have hT₀ : addOrderOf T₀ = p :=
    (addOrderOf_injective _ (injective_of_weierstrass_ring_hom_lem _ _) T₀).symm.trans hT
  have h_step_41436 : T₀.xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ h_step_36466 := aux_sym_4156 K₀.subtype
    (by rw [power_series_laurent_of_ring_hom_lem_2, ← hx₁, eq_of_weierstrass_ring_hom_lem_2])
  have h_step_15701 : (l • T₀).xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ h_step_18628 :=
    aux_sym_4156 K₀.subtype (by rw [power_series_laurent_of_ring_hom_lem_2, ← h_step_14039, eq_of_ring_hom_lem_91])
  have hc₀ : constantCoeff h_step_18628 = aux_sym_6330 j₀ aux_sym_10320 (constantCoeff h_step_36466) := by
    apply K₀.subtype.injective
    rw [← eq_of_ring_hom_lem_143, ← power_series_eq_of_ring_hom_lem_3, ← power_series_eq_of_ring_hom_lem_3]
    exact hc
  have h_step_54487 : auxDef_806 p j₀ a b l aux_sym_10320 := (iff_of_ring_hom_lem_11 K₀.subtype p j₀ a b l aux_sym_10320).mp h_step_38998
  have h_step_42319 : polyPowerSeriesLaurentDef_2 p j₀ T₀ φ₀ := by
    refine ⟨K₀.subtype.injective ?_, fun μ ↦ ⟨g₀ μ, aux_sym_4156 K₀.subtype ?_⟩⟩
    · rw [map_zero, ← power_series_eq_of_ring_hom_lem_3]
      exact h_step_42392.1
    · rw [poly_power_series_of_ring_hom_lem, power_series_laurent_of_ring_hom_lem, hg₀]
      exact hg μ
  have h_step_35866 := hC p j₀ a b l (e aux_sym_10320) (ringHomDef_74 e j₀ T₀) (PowerSeries.map e h_step_36466)
    (PowerSeries.map e h_step_18628) (PowerSeries.map e φ₀) hp aux_sym_8215
    ((iff_of_ring_hom_lem_11 e p j₀ a b l aux_sym_10320).mpr h_step_54487)
    ((addOrderOf_injective _ (injective_of_weierstrass_ring_hom_lem _ _) T₀).trans hT₀)
    (by rw [eq_of_weierstrass_ring_hom_lem_2, h_step_41436, power_series_laurent_of_ring_hom_lem_2])
    (by rw [eq_of_ring_hom_lem_91, h_step_15701, power_series_laurent_of_ring_hom_lem_2])
    (by rw [power_series_eq_of_ring_hom_lem_3, power_series_eq_of_ring_hom_lem_3, hc₀, eq_of_ring_hom_lem_143])
    (power_series_of_ring_hom_lem e p j₀ T₀ φ₀ h_step_42319)
  rw [PowerSeries.coeff_map, ← map_intCast e j₀] at h_step_35866
  rw [PowerSeries.coeff_map, ← map_intCast K₀.subtype j₀]
  exact (power_series_iff_of_ring_hom_lem K₀.subtype _ _ _).mpr ((power_series_iff_of_ring_hom_lem e _ _ _).mp h_step_35866)

end AuxNs3019
