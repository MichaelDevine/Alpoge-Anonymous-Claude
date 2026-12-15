import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120

open PolynomialRingsNs50

section Series

variable {R S : Type} [CommRing R] [CommRing S]

private def coreArithmeticDef_2200 (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := by
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) (HahnSeries.map_mul (f : R →ₙ+* S) (x := x) (y := y))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma core_arithmetic_eq_lem_22786 (f : R →+* S) (x : R⸨X⸩) : coreArithmeticDef_2200 f x = x.map f := rfl

private lemma inj_coeff_eq_lem_2 (f : R →+* S) (c : R) (x : R⸨X⸩) : (c • x).map f = f c • x.map f := by
  ext n
  simp [HahnSeries.coeff_smul]

private lemma inj_eq_lem_256 (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (fun x : R⸨X⸩ => x.map f) := by
  intro x y h
  ext n
  apply hf
  simpa using congrArg (fun z : S⸨X⸩ => z.coeff n) h

private lemma core_arithmetic_eq_lem_13650 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma core_arithmetic_eq_lem_10158 (f : R →+* S) (c : R) :
    (algebraMap R R⸨X⸩ c).map f = algebraMap S S⸨X⸩ (f c) := by
  rw [core_arithmetic_eq_lem_13650, core_arithmetic_eq_lem_13650, HahnSeries.map_C]

private lemma coeff_sum_eq_zero_lem_4 (hS : WittSubspaceNs56) {g : ℕ} (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) {y : R⸨X⸩}
    (hy : y ∈ C.ring) : ∃ N : ℕ, (∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) ∧
      y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  have hN : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 := by
    refine ⟨(-y.order).toNat + 1, fun l hl => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
    omega
  obtain ⟨N, hN⟩ := hN
  refine ⟨N, hN, ?_⟩
  conv_lhs => rw [((hS.val_fld_5560 R g C hC).1 y).1 hy]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff _ • C.f l = 0; rw [hN l (not_lt.mp h), zero_smul])

end Series

variable {L : Type} [Field L] {O : ValuationSubring L} {g : ℕ}

private lemma mvpoly_poly_deriv_exists_lem_10 (hS : WittSubspaceNs56) (D : CoreArithmeticNs2430 O g) (hD : D.CoreArithmeticModelNs) {y : L⸨X⸩}
    (hy : y ∈ (D.map O.subtype).ring) (hy0 : y ≠ 0) :
    ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y = a • y₀.map O.subtype ∧
      ∃ n, y.coeff n = a := by
  have hV := ((hS.val_fld_5560 O g D hD).2.2.2.2.2.1 L O.subtype).1
  obtain ⟨N, hN, hsum⟩ := coeff_sum_eq_zero_lem_4 hS (D.map O.subtype) hV hy
  have coeff_ne_zero_of_val_lem : (Finset.range N).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    exact hy0 hsum
  obtain ⟨l₀, -, hmax⟩ :=
    Finset.exists_max_image (Finset.range N) (fun l => O.valuation (y.coeff (-(l : ℤ)))) coeff_ne_zero_of_val_lem
  have hle : ∀ l : ℕ, O.valuation (y.coeff (-(l : ℤ))) ≤ O.valuation (y.coeff (-(l₀ : ℤ))) := by
    intro l
    by_cases hl : l ∈ Finset.range N
    · exact hmax l hl
    · rw [hN l (by simpa using hl), map_zero]
      exact zero_le
  have ha0 : y.coeff (-(l₀ : ℤ)) ≠ 0 := by
    intro ha
    apply hy0
    rw [hsum]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h := hle l
    rw [ha, map_zero, le_zero_iff, Valuation.zero_iff] at h
    rw [h, zero_smul]
  have hb : ∀ l : ℕ, y.coeff (-(l : ℤ)) / y.coeff (-(l₀ : ℤ)) ∈ O := by
    intro l
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hle l) zero_le
  set a := y.coeff (-(l₀ : ℤ)) with ha
  set Y : O⸨X⸩ := ∑ l ∈ Finset.range N, (⟨y.coeff (-(l : ℤ)) / a, hb l⟩ : O) • D.f l with hY
  have h_step_hyp_57948 : Y.map O.subtype = a⁻¹ • y := by
    rw [← core_arithmetic_eq_lem_22786, hY, map_sum]
    conv_rhs => arg 2; rw [hsum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [core_arithmetic_eq_lem_22786, inj_coeff_eq_lem_2, smul_smul]
    show ((y.coeff (-(l : ℤ)) / a) • (D.f l).map O.subtype) = _
    rw [div_eq_inv_mul]
    rfl
  refine ⟨a, Y, ?_, ?_, ?_, ⟨_, rfl⟩⟩
  · refine Subalgebra.sum_mem _ fun l _ => ?_
    have hf : D.f l ∈ D.ring := Algebra.subset_adjoin (Set.mem_range_self l)
    rw [← HahnSeries.C_mul_eq_smul]
    convert D.ring.mul_mem (D.ring.algebraMap_mem (⟨y.coeff (-(l : ℤ)) / a, hb l⟩ : O)) hf using 2
    simp [HahnSeries.algebraMap_apply']
  · intro h0
    have h1 := congrArg (fun z : L⸨X⸩ => z.coeff (-(l₀ : ℤ))) h_step_hyp_57948
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_smul, smul_eq_mul] at h1
    rw [← ha, inv_mul_cancel₀ ha0] at h1
    have h3 : Y.coeff (-(l₀ : ℤ)) = 1 := Subtype.ext h1
    have h2 := congrArg (fun z : (ResidueField O)⸨X⸩ => z.coeff (-(l₀ : ℤ))) h0
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_zero, h3, map_one] at h2
    exact one_ne_zero h2
  · rw [h_step_hyp_57948, smul_smul, mul_inv_cancel₀ ha0, one_smul]

private lemma core_arithmetic_mem_lem_1188 (hS : WittSubspaceNs56) (D : CoreArithmeticNs2430 O g) (hD : D.CoreArithmeticModelNs) :
    ∀ y ∈ D.ring, y.map O.subtype ∈ (D.map O.subtype).ring :=
  ((hS.val_fld_5560 O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1


section Valuation

variable (D : CoreArithmeticNs2430 O g) (K : Type) [Field K] [Algebra (D.map O.subtype).ring K]
  (mvpoly_poly_coeff_eq_lem_106 : ∀ y ∈ D.ring, y.map O.subtype ∈ (D.map O.subtype).ring)

private def IsMvpolyPolyIdealIffPred20 : D.ring →+* K :=
  (algebraMap (D.map O.subtype).ring K).comp
    (((coreArithmeticDef_2200 O.subtype).comp (D.ring.val : D.ring →+* O⸨X⸩)).codRestrict (D.map O.subtype).ring
      fun y => mvpoly_poly_coeff_eq_lem_106 y.1 y.2)

private def reduce : D.ring →+* (ResidueField O)⸨X⸩ :=
  (coreArithmeticDef_2200 (residue O)).comp (D.ring.val : D.ring →+* O⸨X⸩)

private def coreArithmeticDef_2530 : L →+* K :=
  (algebraMap (D.map O.subtype).ring K).comp (algebraMap L (D.map O.subtype).ring)

private lemma core_arithmetic_eq_lem_14460 (c : O) :
    reduce D (algebraMap O D.ring c) = HahnSeries.C (residue O c) := by
  show (algebraMap O O⸨X⸩ c).map (residue O) = _
  rw [core_arithmetic_eq_lem_13650, HahnSeries.map_C]

private lemma core_arithmetic_eq_lem_13914 (t : (D.map O.subtype).ring) (a : L) (y₀ : D.ring)
    (h : t.1 = a • y₀.1.map O.subtype) :
    algebraMap (D.map O.subtype).ring K t = coreArithmeticDef_2530 D K a * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 y₀ := by
  have ht : t = algebraMap L (D.map O.subtype).ring a * ⟨y₀.1.map O.subtype, mvpoly_poly_coeff_eq_lem_106 _ y₀.2⟩ := by
    apply Subtype.ext
    rw [h, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, core_arithmetic_eq_lem_13650, HahnSeries.C_mul_eq_smul]
  rw [ht, map_mul]
  rfl

private lemma core_arithmetic_eq_lem_15870 (c : O) :
    IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 (algebraMap O D.ring c) = coreArithmeticDef_2530 D K (c : L) := by
  show algebraMap _ K (⟨(algebraMap O O⸨X⸩ c).map O.subtype, mvpoly_poly_coeff_eq_lem_106 _ (algebraMap O D.ring c).2⟩ :
      (D.map O.subtype).ring) =
    algebraMap _ K (algebraMap L (D.map O.subtype).ring (c : L))
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap]
  exact core_arithmetic_eq_lem_10158 O.subtype c

variable [IsFractionRing (D.map O.subtype).ring K]

private lemma inj_eq_lem_134 : Function.Injective (IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106) := by
  intro x y h
  have h1 := IsFractionRing.injective (D.map O.subtype).ring K h
  have h2 : x.1.map O.subtype = y.1.map O.subtype := congrArg Subtype.val h1
  exact Subtype.ext (inj_eq_lem_256 O.subtype (fun a b hab => Subtype.ext hab) h2)

private lemma core_arithmetic_eq_lem_18122 {x : K} {u s u' s' : D.ring} (hs : reduce D s ≠ 0)
    (hs' : reduce D s' ≠ 0) (h : x * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 u)
    (h' : x * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s' = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 u') :
    reduce D u / reduce D s = reduce D u' / reduce D s' := by
  have key : IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 (u * s') = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 (u' * s) := by
    rw [map_mul, map_mul, ← h, ← h']
    ring
  have := congrArg (reduce D) (inj_eq_lem_134 D K mvpoly_poly_coeff_eq_lem_106 key)
  rw [map_mul, map_mul] at this
  rw [div_eq_div_iff hs hs']
  exact this

private def schemes_curves_eq_lem_3550 (hS : WittSubspaceNs56) (hD : D.CoreArithmeticModelNs) : ValuationSubring K where
  carrier := {x | ∃ u s : D.ring, reduce D s ≠ 0 ∧ x * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 u}
  mul_mem' := by
    rintro x y ⟨u, s, hs, h⟩ ⟨u', s', hs', h'⟩
    refine ⟨u * u', s * s', by rw [map_mul]; exact mul_ne_zero hs hs', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [one_mul]⟩
  add_mem' := by
    rintro x y ⟨u, s, hs, h⟩ ⟨u', s', hs', h'⟩
    refine ⟨u * s' + u' * s, s * s', by rw [map_mul]; exact mul_ne_zero hs hs', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [zero_mul, map_zero]⟩
  neg_mem' := by
    rintro x ⟨u, s, hs, h⟩
    exact ⟨-u, s, hs, by rw [map_neg, ← h, neg_mul]⟩
  mem_or_inv_mem' := by
    intro x
    obtain ⟨⟨y, z, hz⟩, hxz⟩ := IsLocalization.surj (nonZeroDivisors (D.map O.subtype).ring) x
    simp only at hxz
    have h_step_hyp_21172 : (z : L⸨X⸩) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hz (Subtype.ext h0)
    have IsConvexMeasureExistsPred82 : algebraMap _ K z ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hz
    by_cases hy0 : (y : L⸨X⸩) = 0
    · left
      have hx : x = 0 := by
        have : y = 0 := Subtype.ext hy0
        rw [this, map_zero] at hxz
        exact (mul_eq_zero.1 hxz).resolve_right IsConvexMeasureExistsPred82
      rw [hx]
      exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [zero_mul, map_zero]⟩
    obtain ⟨a, y₀, hy₀, h_step_hyp_59334, hya, -⟩ := mvpoly_poly_deriv_exists_lem_10 hS D hD y.2 hy0
    obtain ⟨b, z₀, hz₀, h_ne_zero_hyp_1034, hzb, -⟩ := mvpoly_poly_deriv_exists_lem_10 hS D hD z.2 h_step_hyp_21172
    rw [core_arithmetic_eq_lem_13914 D K mvpoly_poly_coeff_eq_lem_106 y a ⟨y₀, hy₀⟩ hya,
      core_arithmetic_eq_lem_13914 D K mvpoly_poly_coeff_eq_lem_106 z b ⟨z₀, hz₀⟩ hzb] at hxz
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [hya, zero_smul])
    have polynomial_rings_eq_lem_496 : b ≠ 0 := by
      rintro rfl
      exact h_step_hyp_21172 (by rw [hzb, zero_smul])
    rcases O.mem_or_inv_mem (a / b) with hc | hc
    · left
      refine ⟨algebraMap O D.ring ⟨a / b, hc⟩ * ⟨y₀, hy₀⟩, ⟨z₀, hz₀⟩, h_ne_zero_hyp_1034, ?_⟩
      rw [map_mul, core_arithmetic_eq_lem_15870]
      apply mul_left_cancel₀ ((map_ne_zero (coreArithmeticDef_2530 D K)).2 polynomial_rings_eq_lem_496)
      have e : b * (a / b) = a := by field_simp
      calc coreArithmeticDef_2530 D K b * (x * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨z₀, hz₀⟩)
          = x * (coreArithmeticDef_2530 D K b * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨z₀, hz₀⟩) := by ring
        _ = coreArithmeticDef_2530 D K a * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩ := hxz
        _ = coreArithmeticDef_2530 D K b * (coreArithmeticDef_2530 D K (a / b) * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩) := by
          rw [← mul_assoc, ← map_mul, e]
    · right
      have matrix_eq_zero_lem_168 : IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩ ≠ 0 := by
        intro h0
        rw [← map_zero (IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106)] at h0
        have := inj_eq_lem_134 D K mvpoly_poly_coeff_eq_lem_106 h0
        exact h_step_hyp_59334 (by rw [← map_zero (reduce D), ← this]; rfl)
      have hx : x ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hxz
        exact mul_ne_zero ((map_ne_zero (coreArithmeticDef_2530 D K)).2 ha0) matrix_eq_zero_lem_168 hxz.symm
      refine ⟨algebraMap O D.ring ⟨(a / b)⁻¹, hc⟩ * ⟨z₀, hz₀⟩, ⟨y₀, hy₀⟩, h_step_hyp_59334, ?_⟩
      rw [map_mul, core_arithmetic_eq_lem_15870]
      apply mul_left_cancel₀ ((map_ne_zero (coreArithmeticDef_2530 D K)).2 ha0)
      have e : a * (a / b)⁻¹ = b := by field_simp
      calc coreArithmeticDef_2530 D K a * (x⁻¹ * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩)
          = x⁻¹ * (coreArithmeticDef_2530 D K a * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩) := by ring
        _ = x⁻¹ * (x * (coreArithmeticDef_2530 D K b * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨z₀, hz₀⟩)) := by rw [hxz]
        _ = coreArithmeticDef_2530 D K b * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨z₀, hz₀⟩ := by
          rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
        _ = coreArithmeticDef_2530 D K a * (coreArithmeticDef_2530 D K ((a / b)⁻¹) * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨z₀, hz₀⟩) := by
          rw [← mul_assoc, ← map_mul, e]

variable (hS : WittSubspaceNs56) (hD : D.CoreArithmeticModelNs)

private lemma core_arithmetic_ne_zero_lem_642 {x : K} : x ∈ schemes_curves_eq_lem_3550 D K mvpoly_poly_coeff_eq_lem_106 hS hD ↔
    ∃ u s : D.ring, reduce D s ≠ 0 ∧ x * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 u := Iff.rfl

private def coreArithmeticDef_212 (x : schemes_curves_eq_lem_3550 D K mvpoly_poly_coeff_eq_lem_106 hS hD) : (ResidueField O)⸨X⸩ :=
  reduce D (Classical.choose ((core_arithmetic_ne_zero_lem_642 D K mvpoly_poly_coeff_eq_lem_106 hS hD).1 x.2)) /
    reduce D (Classical.choose (Classical.choose_spec ((core_arithmetic_ne_zero_lem_642 D K mvpoly_poly_coeff_eq_lem_106 hS hD).1 x.2)))

private lemma core_arithmetic_eq_lem_4276 (x : schemes_curves_eq_lem_3550 D K mvpoly_poly_coeff_eq_lem_106 hS hD) {u s : D.ring} (hs : reduce D s ≠ 0)
    (h : (x : K) * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 u) :
    coreArithmeticDef_212 D K mvpoly_poly_coeff_eq_lem_106 hS hD x = reduce D u / reduce D s := by
  obtain ⟨hs₀, h₀⟩ := Classical.choose_spec (Classical.choose_spec ((core_arithmetic_ne_zero_lem_642 D K mvpoly_poly_coeff_eq_lem_106 hS hD).1 x.2))
  exact core_arithmetic_eq_lem_18122 D K mvpoly_poly_coeff_eq_lem_106 hs₀ hs h₀ h

private def coreArithmeticDef_2834 : schemes_curves_eq_lem_3550 D K mvpoly_poly_coeff_eq_lem_106 hS hD →+* (ResidueField O)⸨X⸩ where
  toFun := coreArithmeticDef_212 D K mvpoly_poly_coeff_eq_lem_106 hS hD
  map_one' := by
    have h1 : reduce D 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    rw [core_arithmetic_eq_lem_4276 D K mvpoly_poly_coeff_eq_lem_106 hS hD 1 h1 (by rw [map_one, mul_one]; rfl), div_self h1]
  map_mul' x y := by
    obtain ⟨u, s, hs, h⟩ := (core_arithmetic_ne_zero_lem_642 D K mvpoly_poly_coeff_eq_lem_106 hS hD).1 x.2
    obtain ⟨u', s', hs', h'⟩ := (core_arithmetic_ne_zero_lem_642 D K mvpoly_poly_coeff_eq_lem_106 hS hD).1 y.2
    have hss : reduce D (s * s') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs hs'
    rw [core_arithmetic_eq_lem_4276 D K mvpoly_poly_coeff_eq_lem_106 hS hD (x * y) hss (u := u * u') (by
        show (x : K) * y * _ = _
        rw [map_mul, map_mul, ← h, ← h']
        ring),
      core_arithmetic_eq_lem_4276 D K mvpoly_poly_coeff_eq_lem_106 hS hD x hs h, core_arithmetic_eq_lem_4276 D K mvpoly_poly_coeff_eq_lem_106 hS hD y hs' h', map_mul, map_mul,
      div_mul_div_comm]
  map_zero' := by
    have h1 : reduce D 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    rw [core_arithmetic_eq_lem_4276 D K mvpoly_poly_coeff_eq_lem_106 hS hD 0 h1 (u := 0) (by
        show (0 : K) * _ = _
        rw [zero_mul, map_zero]), map_zero, zero_div]
  map_add' x y := by
    obtain ⟨u, s, hs, h⟩ := (core_arithmetic_ne_zero_lem_642 D K mvpoly_poly_coeff_eq_lem_106 hS hD).1 x.2
    obtain ⟨u', s', hs', h'⟩ := (core_arithmetic_ne_zero_lem_642 D K mvpoly_poly_coeff_eq_lem_106 hS hD).1 y.2
    have hss : reduce D (s * s') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs hs'
    rw [core_arithmetic_eq_lem_4276 D K mvpoly_poly_coeff_eq_lem_106 hS hD (x + y) hss (u := u * s' + u' * s) (by
        show ((x : K) + y) * _ = _
        rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
        ring),
      core_arithmetic_eq_lem_4276 D K mvpoly_poly_coeff_eq_lem_106 hS hD x hs h, core_arithmetic_eq_lem_4276 D K mvpoly_poly_coeff_eq_lem_106 hS hD y hs' h',
      div_add_div _ _ hs hs', map_add, map_mul, map_mul, map_mul]
    ring

private lemma core_arithmetic_eq_lem_25328 (x : schemes_curves_eq_lem_3550 D K mvpoly_poly_coeff_eq_lem_106 hS hD) {u s : D.ring} (hs : reduce D s ≠ 0)
    (h : (x : K) * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 u) :
    coreArithmeticDef_2834 D K mvpoly_poly_coeff_eq_lem_106 hS hD x = reduce D u / reduce D s :=
  core_arithmetic_eq_lem_4276 D K mvpoly_poly_coeff_eq_lem_106 hS hD x hs h

end Valuation

theorem core_arithmetic_eq_lem_22068 : IsCoreArithmeticEqPred2248 := by
  intro hC L K _ _ O g D _ _ hD
  have hS := hC.core_arithmetic_eq_lem_24118
  have mvpoly_poly_coeff_eq_lem_106 := core_arithmetic_mem_lem_1188 hS D hD
  have hr1 : reduce D 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  refine ⟨schemes_curves_eq_lem_3550 D K mvpoly_poly_coeff_eq_lem_106 hS hD, coreArithmeticDef_2834 D K mvpoly_poly_coeff_eq_lem_106 hS hD, ?_, fun y => ⟨?_, ?_, ?_⟩⟩
  · intro h
    rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    obtain ⟨u, s, hs, hus⟩ := h.2
    rw [core_arithmetic_eq_lem_25328 D K mvpoly_poly_coeff_eq_lem_106 hS hD h hs hus, div_eq_zero_iff, or_iff_left hs]
    constructor
    · intro hu hunit
      obtain ⟨h', hh'⟩ := hunit.exists_right_inv
      obtain ⟨u', s', hs', h_eq_hyp_7826⟩ := h'.2
      have e1 : (h : K) * (h' : K) = 1 := congrArg Subtype.val hh'
      have key : IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 (u * u') = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 (s * s') := by
        rw [map_mul, map_mul, ← hus, ← h_eq_hyp_7826]
        calc (h : K) * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s * ((h' : K) * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s')
            = ((h : K) * (h' : K)) * (IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s') := by ring
          _ = _ := by rw [e1, one_mul]
      have := congrArg (reduce D) (inj_eq_lem_134 D K mvpoly_poly_coeff_eq_lem_106 key)
      rw [map_mul, map_mul, hu, zero_mul] at this
      exact mul_ne_zero hs hs' this.symm
    · intro hnot
      by_contra hu
      apply hnot
      have hx : (h : K) ≠ 0 := by
        intro h0
        rw [h0, zero_mul, ← map_zero (IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106)] at hus
        exact hu (by rw [inj_eq_lem_134 D K mvpoly_poly_coeff_eq_lem_106 hus.symm, map_zero])
      have hmem : (h : K)⁻¹ ∈ schemes_curves_eq_lem_3550 D K mvpoly_poly_coeff_eq_lem_106 hS hD :=
        ⟨s, u, hu, by rw [← hus, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]⟩
      exact isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩
  · constructor
    · rintro ⟨u, s, hs, hus⟩
      by_cases hy0 : y.1 = 0
      · intro n
        rw [hy0, HahnSeries.coeff_zero]
        exact zero_mem O
      obtain ⟨a, y₀, hy₀, hr, hya, -⟩ := mvpoly_poly_deriv_exists_lem_10 hS D hD y.2 hy0
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hy0 (by rw [hya, zero_smul])
      by_cases ha : a ∈ O
      · intro n
        rw [hya, HahnSeries.coeff_smul, smul_eq_mul]
        exact mul_mem ha (by simp)
      exfalso
      have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left ha
      have hres : residue O ⟨a⁻¹, hinv⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hunit
        obtain ⟨w, hw⟩ := hunit.exists_right_inv
        have hw' : a⁻¹ * (w : L) = 1 := congrArg Subtype.val hw
        exact ha ((inv_mul_eq_one₀ ha0).1 hw' ▸ w.2)
      have e1 := core_arithmetic_eq_lem_13914 D K mvpoly_poly_coeff_eq_lem_106 y a ⟨y₀, hy₀⟩ hya
      rw [e1] at hus
      have key : IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 (⟨y₀, hy₀⟩ * s) = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 (algebraMap O D.ring ⟨a⁻¹, hinv⟩ * u) := by
        rw [map_mul, map_mul, core_arithmetic_eq_lem_15870, ← hus]
        have : coreArithmeticDef_2530 D K (a⁻¹) * coreArithmeticDef_2530 D K a = 1 := by
          rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
        calc IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩ * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s
            = (coreArithmeticDef_2530 D K (a⁻¹) * coreArithmeticDef_2530 D K a) * (IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩ * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 s) := by
              rw [this, one_mul]
          _ = _ := by ring
      have := congrArg (reduce D) (inj_eq_lem_134 D K mvpoly_poly_coeff_eq_lem_106 key)
      rw [map_mul, map_mul, core_arithmetic_eq_lem_14460, hres, map_zero, zero_mul] at this
      exact mul_ne_zero hr hs this
    · intro hW
      by_cases hy0 : y.1 = 0
      · have : y = 0 := Subtype.ext hy0
        rw [this, map_zero]
        exact zero_mem _
      obtain ⟨a, y₀, hy₀, -, hya, n, hn⟩ := mvpoly_poly_deriv_exists_lem_10 hS D hD y.2 hy0
      have ha : a ∈ O := hn ▸ hW n
      refine ⟨algebraMap O D.ring ⟨a, ha⟩ * ⟨y₀, hy₀⟩, 1, hr1, ?_⟩
      rw [map_one, mul_one, map_mul, core_arithmetic_eq_lem_15870, core_arithmetic_eq_lem_13914 D K mvpoly_poly_coeff_eq_lem_106 y a ⟨y₀, hy₀⟩ hya]
  · intro y₀ hy₀ h_step_hyp_32508
    have hm : IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩ * IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 1 = IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩ := by
      rw [map_one, mul_one]
    refine ⟨⟨IsMvpolyPolyIdealIffPred20 D K mvpoly_poly_coeff_eq_lem_106 ⟨y₀, hy₀⟩, (core_arithmetic_ne_zero_lem_642 D K mvpoly_poly_coeff_eq_lem_106 hS hD).2 ⟨_, 1, hr1, hm⟩⟩, ?_, ?_⟩
    · show algebraMap _ K _ = _
      congr 1
      exact Subtype.ext h_step_hyp_32508
    · rw [core_arithmetic_eq_lem_25328 D K mvpoly_poly_coeff_eq_lem_106 hS hD _ hr1 hm, map_one, div_one]
      rfl
  · intro hy
    obtain ⟨a, y₀, h1, h2, h3, -⟩ := mvpoly_poly_deriv_exists_lem_10 hS D hD y.2 (fun h => hy (Subtype.ext h))
    exact ⟨a, y₀, h1, h2, h3⟩

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
