import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
open Arithmetic2.MilnorWood.Genus

variable {R : Type} [CommRing R]

private def idealIdealDef_70 (J : Ideal R) : Ideal R⸨X⸩ where
  carrier := {y | ConvexMeasureNs78 (J : Set R) y}
  add_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_add]
    exact J.add_mem (hx n) (hy n)
  zero_mem' n := by simp
  smul_mem' c y hy n := by
    rw [smul_eq_mul, HahnSeries.coeff_mul]
    exact J.sum_mem fun _ _ => J.mul_mem_left _ (hy _)

private theorem ideal_iff_lem_24 {J : Ideal R} {y : R⸨X⸩} : y ∈ idealIdealDef_70 J ↔ ConvexMeasureNs78 (J : Set R) y :=
  Iff.rfl

private theorem matrix_linear_mem_of_ideal_lem_20 {I J : Ideal R} {x y : R⸨X⸩} (hx : x ∈ idealIdealDef_70 I)
    (hy : y ∈ idealIdealDef_70 J) : x * y ∈ idealIdealDef_70 (I * J) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_mul (hx _) (hy _)

private theorem ideal_coeff_abs_ne_zero_lem (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem sum_mem_of_ideal_lem_14 {ι : Type*} {J : Ideal R} {f : ι → R} (hf : ∀ i, f i ∈ J) :
    ∑ᶠ i, f i ∈ J := by
  classical
  rw [finsum_def]
  split_ifs
  · exact J.sum_mem fun i _ => hf _
  · exact J.zero_mem

variable {g : ℕ}

private theorem supp_coeff_eq_lem_26 (C : CoreArithmeticNs2430 R g) (i : ℕ) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))).Finite :=
  (ideal_coeff_abs_ne_zero_lem y).subset fun _ hl => left_ne_zero_of_mul hl

private theorem core_arithmetic_eq_lem_11356 (C : CoreArithmeticNs2430 R g) (i : ℕ) (x y : R⸨X⸩) :
    C.derivDef_2 i (x + y) = C.derivDef_2 i x + C.derivDef_2 i y := by
  unfold CoreArithmeticNs2430.derivDef_2
  simp only [HahnSeries.coeff_add, add_mul]
  rw [finsum_add_distrib (supp_coeff_eq_lem_26 C i x) (supp_coeff_eq_lem_26 C i y)]
  ring

private theorem matrix_linear_eq_lem_4862 (C : CoreArithmeticNs2430 R g) (i : ℕ) (a : R) (y : R⸨X⸩) :
    C.derivDef_2 i (a • y) = a * C.derivDef_2 i y := by
  unfold CoreArithmeticNs2430.derivDef_2
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  rw [← mul_finsum' _ _ (supp_coeff_eq_lem_26 C i y)]
  ring

private theorem matrix_linear_mem_of_ideal_lem_60 (C : CoreArithmeticNs2430 R g) (i : ℕ) {J : Ideal R} {y : R⸨X⸩} (hy : ConvexMeasureNs78 (J : Set R) y) :
    C.derivDef_2 i y ∈ J := by
  unfold CoreArithmeticNs2430.derivDef_2
  exact J.sub_mem (hy _) (sum_mem_of_ideal_lem_14 fun _ => J.mul_mem_right _ (hy _))

private def IsMatrixLinearLtPred14 (C : CoreArithmeticNs2430 R g) (i : ℕ) : R⸨X⸩ →+ R :=
  AddMonoidHom.mk' (C.derivDef_2 i) (core_arithmetic_eq_lem_11356 C i)

private theorem matrix_linear_dvd_lem_58 (hg : 0 < g) (h : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hd : 2 * g ∣ small g :=
    Nat.dvd_factorial (by omega) ((by omega : 2 * g ≤ 4 * g + 2).trans (Nat.le_self_pow (by norm_num) _))
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) h

private theorem coeff_eq_zero_lem_260 (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) {h : ℕ} (hh : h < 2 * g) {n : ℤ}
    (hn : n ≤ -(2 * g : ℕ)) : (C.f h).coeff n = 0 := by
  by_cases val_fld_2332 : h ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero h val_fld_2332]
    simp
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.card_le_of_prime_lem_16 := fun hi => by
    have := (hC.range i hi).2
    omega
  rw [hC.mvpoly_poly_submodule_exists_lem_28 h val_fld_2332 i hi, ite_eq_right_iff.2 fun e => absurd e (by omega)]

private theorem polynomial_rings_prop_lem_1166 (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs)
    (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (b : Fin (2 * g) → R) : CoreArithmeticEchelonNs2 (2 * g) (C.polynomial_rings_eq_lem_74 b) := by
  have hsum : ∀ n ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun h _ => by
      rw [HahnSeries.coeff_smul, coeff_eq_zero_lem_260 C hC h.2 hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, HahnSeries.coeff_add, hsum _ le_rfl, h2g, HahnSeries.coeff_single_same, add_zero]
  · rw [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, HahnSeries.coeff_add, hsum _ hn.le, h2g, HahnSeries.coeff_single_of_ne hn.ne, add_zero]

private theorem matrix_linear_mem_of_ideal_lem_62 (C : CoreArithmeticNs2430 R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) :
    C.polynomial_rings_eq_lem_74 b - single (-(2 * g : ℕ) : ℤ) 1 ∈ idealIdealDef_70 I := by
  rw [ideal_iff_lem_24]
  intro n
  rw [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, h2g, add_sub_cancel_left, HahnSeries.coeff_sum]
  exact I.sum_mem fun h _ => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)

private theorem matrix_linear_mem_of_ideal_lem_6 (hS : WittSubspaceNs56) (C : CoreArithmeticNs2430 R g) (hg : 0 < g)
    (h_step_hyp_47216 : IsUnit (small g : R)) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) {I : Ideal R}
    {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ)
    (h_step_hyp_11622 : Φ (C.polynomial_rings_eq_lem_74 b) = single (-(2 * g : ℕ) : ℤ) 1) (y : R⸨X⸩) : Φ y - y ∈ idealIdealDef_70 I := by
  classical
  set ρ := Ideal.Quotient.mk I
  obtain ⟨Φ', h_step_hyp_48670, h_step_hyp_10408⟩ := (((hS.val_fld_4804 R).2 1).2 Φ hΦ).2.2.1 (R ⧸ I) ρ
  rw [map_one] at h_step_hyp_48670
  have h_prod_hyp_2 : (single (-(2 * g : ℕ) : ℤ) (1 : R)).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hy0 : (C.polynomial_rings_eq_lem_74 b).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← h_prod_hyp_2]
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using matrix_linear_mem_of_ideal_lem_62 C h2g hb n)
  have hmonic : CoreArithmeticEchelonNs2 (2 * g) ((C.polynomial_rings_eq_lem_74 b).map ρ) := by
    rw [hy0]
    refine ⟨HahnSeries.coeff_single_same _ _, fun n hn => HahnSeries.coeff_single_of_ne hn.ne⟩
  have hunit : IsUnit ((2 * g : ℕ) : R ⧸ I) := by
    have := (matrix_linear_dvd_lem_58 hg h_step_hyp_47216).map ρ
    rwa [map_natCast] at this
  have hrefl : Φ' = AlgEquiv.refl :=
    (hS.root (R ⧸ I) (2 * g) ((C.polynomial_rings_eq_lem_74 b).map ρ) (by omega) hunit hmonic).unique
      ⟨h_step_hyp_48670, by rw [h_step_hyp_10408, h_step_hyp_11622, h_prod_hyp_2]⟩ ⟨(hS.val_fld_4804 (R ⧸ I)).1, hy0⟩
  have mvpoly_poly_coeff_eq_lem_106 : (Φ y).map ρ = y.map ρ := by rw [← h_step_hyp_10408, hrefl]; rfl
  intro n
  have := congrArg (fun z : (R ⧸ I)⸨X⸩ => z.coeff n) mvpoly_poly_coeff_eq_lem_106
  simp only [HahnSeries.map_coeff] at this
  simpa [HahnSeries.coeff_sub] using Ideal.Quotient.eq.1 this

private theorem matrix_linear_prop_of_ideal_lem_12 (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : ∀ y, Φ y - y ∈ idealIdealDef_70 I) : IsUnit (C.mvpolyPolyMatrixDef_90 Φ C.card_le_of_prime_lem_16) := by
  classical
  set ρ := Ideal.Quotient.mk I
  have hinf : {n : ℕ | n ∉ C.card_le_of_prime_lem_16}.Infinite := C.card_le_of_prime_lem_16.finite_toSet.infinite_compl
  have diff_det_eq_of_matrix_lem_6 : ρ (C.mvpolyPolyMatrixDef_90 Φ C.card_le_of_prime_lem_16) = ρ 1 := by
    unfold CoreArithmeticNs2430.mvpolyPolyMatrixDef_90
    rw [RingHom.map_det, map_one, ← Matrix.det_one (n := Fin g) (R := R ⧸ I)]
    congr 1
    ext a a'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have hm0 := hΦ (C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a)) (-(Nat.nth (· ∉ C.card_le_of_prime_lem_16) a' : ℤ))
    rw [HahnSeries.coeff_sub] at hm0
    have hm := Ideal.Quotient.eq.2 hm0
    rw [hm, hC.mvpoly_poly_submodule_exists_lem_28 _ (Nat.nth_mem_of_infinite hinf a) _ (Nat.nth_mem_of_infinite hinf a')]
    by_cases h : a = a'
    · subst h
      simp
    · have coeff_ne_zero_of_val_lem : Nat.nth (· ∉ C.card_le_of_prime_lem_16) a' ≠ Nat.nth (· ∉ C.card_le_of_prime_lem_16) a :=
        fun e => h (Fin.ext (Nat.nth_injective hinf e).symm)
      simp [coeff_ne_zero_of_val_lem, h]
  have hmem : C.mvpolyPolyMatrixDef_90 Φ C.card_le_of_prime_lem_16 - 1 ∈ Ideal.jacobson ⊥ := hI (Ideal.Quotient.eq.1 diff_det_eq_of_matrix_lem_6)
  simpa using Ideal.mem_jacobson_bot.1 hmem 1

private theorem matrix_linear_mem_of_ideal_lem_34 (hS : WittSubspaceNs56) (C C' : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs)
    (h_step_hyp_30238 : C'.card_le_of_prime_lem_16 = C.card_le_of_prime_lem_16) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.MatrixLinearNs62 C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ idealIdealDef_70 I) (j : ℕ) (w : ℤ) : C'.c j w - C.c j w ∈ I := by
  classical
  set ρ := Ideal.Quotient.mk I
  have mvpoly_poly_coeff_eq_lem_106 : ∀ y : R⸨X⸩, (Φ y).map ρ = y.map ρ := fun y => by
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using hΦ y n)
  obtain ⟨hvalid, -, -, -, h_step_hyp_26206⟩ := (hS.val_fld_5560 R g C hC).2.2.2.2.2.1 (R ⧸ I) ρ
  have hvalid' := ((hS.val_fld_5560 R g C' hC').2.2.2.2.2.1 (R ⧸ I) ρ).1
  have h_step_hyp_7510 : IsCoeffEqZeroPred6 (Units.map (ρ : R →* R ⧸ I) 1) AlgEquiv.refl := by
    rw [map_one]
    exact (hS.val_fld_4804 (R ⧸ I)).1
  have h_eq_hyp_6194 := (h_step_hyp_26206 C' 1 Φ AlgEquiv.refl hC' hiso h_step_hyp_7510 fun y => (mvpoly_poly_coeff_eq_lem_106 y).symm).2
  have h_eq_hyp_4548 : (C'.map ρ).ring = (C.map ρ).ring := by
    rw [← h_eq_hyp_6194]
    ext z
    simp
  have heq := (hS.val_fld_5560 (R ⧸ I) g (C.map ρ) hvalid).2.2.1 (C'.map ρ) hvalid'
    (by simp only [CoreArithmeticNs2430.map, h_step_hyp_30238]) h_eq_hyp_4548
  have := congrArg (fun D : CoreArithmeticNs2430 (R ⧸ I) g => (D.f j).coeff (w - j)) heq
  simp only [CoreArithmeticNs2430.map, HahnSeries.map_coeff] at this
  exact Ideal.Quotient.eq.1 this

private theorem sum_mem_of_ideal_lem_24 (hS : WittSubspaceNs56) (C : CoreArithmeticNs2430 R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ)
    (h_mem_hyp_1192 : ∀ y, Φ y - y ∈ idealIdealDef_70 I) (h_step_hyp_11622 : Φ (C.polynomial_rings_eq_lem_74 b) = single (-(2 * g : ℕ) : ℤ) 1) :
    (2 * g : ℕ) • (Φ (single 1 1) - single 1 1) - single (2 * g + 1 : ℤ) 1 * ∑ h, b h • C.f h ∈
      idealIdealDef_70 (I ^ 2) := by
  set ε := Φ (single 1 1) - single 1 1
  set B := ∑ h, b h • C.f h
  set mvpoly_poly_det_exists_lem_2 := LaurentSeries.derivative R (single (-(2 * g : ℕ) : ℤ) (1 : R))
  have hy0 : C.polynomial_rings_eq_lem_74 b = single (-(2 * g : ℕ) : ℤ) 1 + B := by rw [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, h2g]
  have IsConvexMeasureExistsPred82 := ((((hS.val_fld_4804 R).2 1).2 Φ hΦ).2.2.2 I (h_mem_hyp_1192 (single 1 1)) (C.polynomial_rings_eq_lem_74 b)).2
  rw [h_step_hyp_11622, hy0, map_add] at IsConvexMeasureExistsPred82
  have hB : B ∈ idealIdealDef_70 I := (idealIdealDef_70 I).sum_mem fun h _ n => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)
  have hB' : LaurentSeries.derivative R B ∈ idealIdealDef_70 I := fun n => by
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
    exact zsmul_mem (hB _) _
  have h_le_hyp_13180 : ε * LaurentSeries.derivative R B ∈ idealIdealDef_70 (I ^ 2) := by
    rw [sq]
    exact matrix_linear_mem_of_ideal_lem_20 (h_mem_hyp_1192 _) hB'
  have artin_galois_eq_lem_3870 : single (2 * g + 1 : ℤ) 1 * mvpoly_poly_det_exists_lem_2 = -((2 * g : ℕ) : R⸨X⸩) := by
    rw [← HahnSeries.single_zero_natCast, ← HahnSeries.single_neg]
    simp only [mvpoly_poly_det_exists_lem_2, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
      HahnSeries.single_mul_single, Ring.choose_one_right, one_mul]
    congr 1
    · congr 1
      push_cast
      ring
    · simp
  have key : (2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * B =
      single (2 * g + 1 : ℤ) 1 * (single (-(2 * g : ℕ) : ℤ) 1 - (single (-(2 * g : ℕ) : ℤ) 1 + B) -
        ε * (mvpoly_poly_det_exists_lem_2 + LaurentSeries.derivative R B)) + single (2 * g + 1 : ℤ) 1 * (ε * LaurentSeries.derivative R B) := by
    rw [nsmul_eq_mul]
    linear_combination ε * artin_galois_eq_lem_3870
  rw [key]
  exact (idealIdealDef_70 (I ^ 2)).add_mem ((idealIdealDef_70 (I ^ 2)).mul_mem_left _ IsConvexMeasureExistsPred82)
    ((idealIdealDef_70 (I ^ 2)).mul_mem_left _ h_le_hyp_13180)

private theorem coeff_mem_of_ideal_lem_2 (hS : WittSubspaceNs56) (C C' : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs)
    (h_step_hyp_30238 : C'.card_le_of_prime_lem_16 = C.card_le_of_prime_lem_16) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.MatrixLinearNs62 C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ idealIdealDef_70 I) (k : ℕ) :
    (C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) - C.derivDef_2 C.top (Φ (C.f k) - C.f k) ∈
      I ^ 2 := by
  set t := C.top
  set y := Φ (C.f k)
  have hfin : ∀ (x : R⸨X⸩) (e : ℕ → R), (Function.support fun l : ℕ => x.coeff (-(l : ℤ)) * e l).Finite :=
    fun x e => (ideal_coeff_abs_ne_zero_lem x).subset fun l hl => left_ne_zero_of_mul hl
  have hy : y ∈ C'.ring := by
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩
  have matrix_linear_eq_lem_5150 := ((hS.val_fld_5560 R g C' hC').1 y).1 hy
  have h_step_hyp_40776 : y.coeff (-(t : ℤ)) = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    have hs : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • C'.f l).Finite :=
      (ideal_coeff_abs_ne_zero_lem y).subset fun l hl h0 => hl (by simp only [h0, zero_smul])
    have := (HahnSeries.coeff.addMonoidHom (R := R) (-(t : ℤ))).map_finsum hs
    simp only [HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [← this, ← matrix_linear_eq_lem_5150]
  have hA : ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) = (C'.f k).coeff (-(t : ℤ)) := by
    rw [finsum_eq_single _ k]
    · by_cases hk : k ∈ C.card_le_of_prime_lem_16
      · simp [hC.zero k hk, hC'.zero k (h_step_hyp_30238 ▸ hk)]
      · simp [hC.mvpoly_poly_submodule_exists_lem_28 k hk k hk]
    · intro l hl
      by_cases hlg : l ∈ C.card_le_of_prime_lem_16
      · simp [hC'.zero l (h_step_hyp_30238 ▸ hlg)]
      by_cases hk : k ∈ C.card_le_of_prime_lem_16
      · simp [hC.zero k hk]
      · simp [hC.mvpoly_poly_submodule_exists_lem_28 k hk l hlg, hl]
  have hdiff : ∀ l : ℕ, (C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ)) ∈ I := fun l => by
    have := matrix_linear_mem_of_ideal_lem_34 hS C C' hC hC' h_step_hyp_30238 hiso hΦ l ((l : ℤ) - t)
    simpa only [CoreArithmeticNs2430.c, sub_sub_cancel_left] using this
  have h1 : ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) =
      ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) +
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_add_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by rw [HahnSeries.coeff_sub]; ring
  have h2 : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) =
      ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) -
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_sub_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by ring
  have hmem : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) *
      ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) ∈ I ^ 2 :=
    sum_mem_of_ideal_lem_14 fun l => by
      rw [sq]
      exact Ideal.mul_mem_mul (hΦ (C.f k) _) (hdiff l)
  have hE : (C'.f k).coeff (-(t : ℤ)) - (C.f k).coeff (-(t : ℤ)) - C.derivDef_2 t (y - C.f k) =
      -∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) := by
    unfold CoreArithmeticNs2430.derivDef_2
    rw [HahnSeries.coeff_sub]
    linear_combination (-1 : R) * h_step_hyp_40776 - h1 - hA + h2
  rw [hE]
  exact (I ^ 2).neg_mem hmem

theorem matrix_linear_eq_lem_3408 : IsArtinGaloisEqPred1342 := by
  intro hS R _ g C I b hg h_step_hyp_47216 hC h2g hI h_eq_hyp_5670 h_step_hyp_49438
  obtain ⟨Φ, ⟨hΦ, h_step_hyp_11622⟩, -⟩ :=
    hS.root R (2 * g) (C.polynomial_rings_eq_lem_74 b) (by omega) (matrix_linear_dvd_lem_58 hg h_step_hyp_47216) (polynomial_rings_prop_lem_1166 C hC h2g b)
  have h_mem_hyp_1192 := matrix_linear_mem_of_ideal_lem_6 hS C hg h_step_hyp_47216 h2g h_eq_hyp_5670 hΦ h_step_hyp_11622
  obtain ⟨C', hC', h_step_hyp_30238, hiso⟩ :=
    (hS.move R g C 1 Φ C.card_le_of_prime_lem_16 hC hΦ ⟨hC.card, hC.range⟩).1 (matrix_linear_prop_of_ideal_lem_12 C hC hI h_mem_hyp_1192)
  refine ⟨C', ⟨h_step_hyp_49438, hC', h_step_hyp_30238, Φ, hiso, h_step_hyp_11622⟩, matrix_linear_mem_of_ideal_lem_34 hS C C' hC hC' h_step_hyp_30238 hiso h_mem_hyp_1192, ?_⟩
  intro h _
  have htop : C'.top = C.top := by simp only [CoreArithmeticNs2430.top, h_step_hyp_30238]
  set k := C.top + 2 * g - h
  set P := IsMatrixLinearLtPred14 C C.top
  set ε := Φ (single 1 1) - single 1 1
  set d := LaurentSeries.derivative R (C.f k)
  have h1 := coeff_mem_of_ideal_lem_2 hS C C' hC hC' h_step_hyp_30238 hiso h_mem_hyp_1192 k
  have h2 := sum_mem_of_ideal_lem_24 hS C h2g h_eq_hyp_5670 hΦ h_mem_hyp_1192 h_step_hyp_11622
  have h3 : P (Φ (C.f k) - C.f k - ε * d) ∈ I ^ 2 :=
    matrix_linear_mem_of_ideal_lem_60 C C.top ((((hS.val_fld_4804 R).2 1).2 Φ hΦ).2.2.2 I (h_mem_hyp_1192 (single 1 1)) (C.f k)).2
  have h4 : P (((2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * ∑ h', b h' • C.f h') * d) ∈ I ^ 2 :=
    matrix_linear_mem_of_ideal_lem_60 C C.top ((idealIdealDef_70 (I ^ 2)).mul_mem_right d h2)
  have h5 : P (single (2 * g + 1 : ℤ) 1 * (∑ h', b h' • C.f h') * d) =
      ∑ h', b h' * C.derivDef_2 C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) := by
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [show single (2 * g + 1 : ℤ) 1 * (b h' • C.f h'.1) * d =
        b h' • (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) by
      rw [polynomial_rings_eq_lem_646, polynomial_rings_eq_lem_646]; ring]
    exact matrix_linear_eq_lem_4862 C C.top _ _
  rw [sub_mul, map_sub, smul_mul_assoc, map_nsmul, h5] at h4
  rw [map_sub] at h3
  have hP : ∀ y, P y = C.derivDef_2 C.top y := fun _ => rfl
  simp only [hP] at h1 h3 h4
  unfold CoreArithmeticNs2430.coeff_tot_deg_le_of_abs_lem
  rw [htop]
  have key : ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ))) -
      ∑ h', b h' * C.derivDef_2 C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) =
      ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) -
        C.derivDef_2 C.top (Φ (C.f k) - C.f k)) +
      ((2 * g : ℕ) : R) * (C.derivDef_2 C.top (Φ (C.f k) - C.f k) - C.derivDef_2 C.top (ε * d)) +
      ((2 * g : ℕ) • C.derivDef_2 C.top (ε * d) -
        ∑ h', b h' * C.derivDef_2 C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d)) := by
    rw [nsmul_eq_mul]
    ring
  rw [key]
  exact (I ^ 2).add_mem ((I ^ 2).add_mem ((I ^ 2).mul_mem_left _ h1) ((I ^ 2).mul_mem_left _ h3)) h4

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
