import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
open HahnSeries (single)

variable {R : Type} [CommRing R]

private lemma coeff_eq_zero_lem_182 {x y : R⸨X⸩} {p q : ℤ} (hx : ∀ m < p, x.coeff m = 0)
    (hy : ∀ m < q, y.coeff m = 0) : ∀ m < p + q, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : mvpolyPolyAbsDef_78.1 < p
  · rw [hx _ h, zero_mul]
  · rw [hy mvpolyPolyAbsDef_78.2 (by omega), mul_zero]

private lemma matrix_linear_prop_of_ideal_lem_42 {I : Ideal R} {x y : R⸨X⸩} (hx : ConvexMeasureNs78 (I : Set R) x)
    (hy : ConvexMeasureNs78 (I : Set R) y) : ConvexMeasureNs78 (I : Set R) (x + y) := fun n => by
  rw [HahnSeries.coeff_add]; exact I.add_mem (hx n) (hy n)

private lemma matrix_linear_prop_of_ideal_lem_38 {I : Ideal R} {x : R⸨X⸩} (hx : ConvexMeasureNs78 (I : Set R) x) :
    ConvexMeasureNs78 (I : Set R) (-x) := fun n => by
  rw [HahnSeries.coeff_neg]; exact I.neg_mem (hx n)

private lemma matrix_linear_prop_of_ideal_lem_8 {I : Ideal R} (x : R⸨X⸩) {y : R⸨X⸩} (hy : ConvexMeasureNs78 (I : Set R) y) :
    ConvexMeasureNs78 (I : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact I.sum_mem fun mvpolyPolyAbsDef_78 _ => I.mul_mem_left _ (hy mvpolyPolyAbsDef_78.2)

private lemma matrix_linear_prop_of_ideal_lem_52 {I : Ideal R} {x : R⸨X⸩} (y : R⸨X⸩) (hx : ConvexMeasureNs78 (I : Set R) x) :
    ConvexMeasureNs78 (I : Set R) (x * y) := by
  rw [mul_comm]; exact matrix_linear_prop_of_ideal_lem_8 y hx

private lemma ideal_prop_lem_76 {I : Ideal R} {x y : R⸨X⸩} (hx : ConvexMeasureNs78 (I : Set R) x)
    (hy : ConvexMeasureNs78 (I : Set R) y) : ConvexMeasureNs78 ((I ^ 2 : Ideal R) : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun mvpolyPolyAbsDef_78 _ => by rw [pow_two]; exact Ideal.mul_mem_mul (hx mvpolyPolyAbsDef_78.1) (hy mvpolyPolyAbsDef_78.2)

private lemma coeff_mem_lem_226 {S : Type} [CommRing S] (F : R⸨X⸩ →+ S⸨X⸩)
    (A : AddSubgroup S)
    (hF : ∀ (N : ℤ) (y : R⸨X⸩), (∀ m < N, y.coeff m = 0) → ∀ m < N, (F y).coeff m = 0)
    (hs : ∀ k c n, (F (single k c)).coeff n ∈ A) (y : R⸨X⸩) (n : ℤ) : (F y).coeff n ∈ A := by
  obtain ⟨P, hP⟩ : ∃ P : R⸨X⸩, P = ∑ k ∈ Finset.Ico y.order (n + 1), single k (y.coeff k) :=
    ⟨_, rfl⟩
  have hz : ∀ m < n + 1, (y - P).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, hP, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases h : m ∈ Finset.Ico y.order (n + 1)
    · rw [Finset.sum_eq_single_of_mem m h (fun b _ hb => by simp [Ne.symm hb])]
      simp
    · rw [Finset.sum_eq_zero (fun b hb => by simp [show m ≠ b from fun e => h (e ▸ hb)]),
        sub_zero]
      rw [Finset.mem_Ico] at h
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have h1 : F y = F P + F (y - P) := by rw [← map_add, add_sub_cancel]
  rw [h1, HahnSeries.coeff_add, hF _ _ hz n (lt_add_one n), add_zero, hP, map_sum,
    HahnSeries.coeff_sum]
  exact A.sum_mem fun k _ => hs k _ n

private lemma matrix_linear_prop_lem_32 (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (mvpoly_poly_ideal_exists_lem_42 : ∀ (k : ℤ) c, P (single k c) → P (single (k + 1) c))
    (h_step_hyp_8128 : ∀ (k : ℤ) c, P (single k c) → P (single (k - 1) c)) (k : ℤ) (c : R) :
    P (single k c) := by
  induction k using Int.induction_on with
  | zero => exact h0 c
  | succ k ih => exact mvpoly_poly_ideal_exists_lem_42 _ _ ih
  | pred k ih => exact h_step_hyp_8128 _ _ ih

private lemma matrix_linear_eq_lem_12164 (c : R) : (single 0 c : R⸨X⸩) = algebraMap R R⸨X⸩ c := by
  simp [HahnSeries.algebraMap_apply']

private lemma matrix_linear_eq_lem_2492 :
    (single 1 1 : R⸨X⸩) * single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single, mul_one]; rfl

private lemma deriv_eq_lem_516 (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c : R⸨X⸩) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp [zsmul_eq_mul]
  · simp [h, show n + 1 ≠ k by omega]

private lemma integral_eq_zero_lem_2 (I : Ideal R) : ConvexMeasureNs78 (I : Set R) (0 : R⸨X⸩) := fun n => by
  rw [HahnSeries.coeff_zero]; exact I.zero_mem

private lemma matrix_linear_eq_lem_4268 {w a b : R⸨X⸩} (ha : w * a = 1) (hb : w * b = 1) : a = b := by
  linear_combination b * ha - a * hb

private lemma core_arithmetic_eq_lem_13228 (k : ℤ) (c : R) :
    (single (k + 1) c : R⸨X⸩) = single k c * single 1 1 := by
  rw [HahnSeries.single_mul_single, mul_one]

private lemma matrix_linear_eq_lem_11030 (k : ℤ) (c : R) :
    (single (k - 1) c : R⸨X⸩) = single k c * single (-1) 1 := by
  rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]

private lemma matrix_linear_prop_lem_2344 (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hX : P (single 1 1)) (h_step_hyp_38152 : P (single (-1) 1))
    (k : ℤ) (c : R) : P (single k c) :=
  matrix_linear_prop_lem_32 P h0 (fun k c h => by rw [core_arithmetic_eq_lem_13228]; exact hmul _ _ h hX)
    (fun k c h => by rw [matrix_linear_eq_lem_11030]; exact hmul _ _ h h_step_hyp_38152) k c

private lemma matrix_linear_eq_lem_5702 : IsCoeffEqZeroPred6 (1 : Rˣ) (AlgEquiv.refl : R⸨X⸩ ≃ₐ[R] R⸨X⸩) :=
  fun n y hy => ⟨hy, by rw [one_zpow, Units.val_one, one_mul]; rfl⟩

private lemma core_arithmetic_prop_lem_1068 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) :
    IsCoeffEqZeroPred6 μ⁻¹ Φ.symm := by
  intro n y hy
  have hyz : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ m < n, (Φ.symm y).coeff m = 0 := by
    intro m hm
    by_contra h_norm_sum_le_hyp_2
    have h_step_hyp_21172 : Φ.symm y ≠ 0 := fun h => h_norm_sum_le_hyp_2 (by rw [h, HahnSeries.coeff_zero])
    have h_step_hyp_30152 : (Φ.symm y).order < n :=
      lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero h_norm_sum_le_hyp_2) hm
    have h := (hΦ (Φ.symm y).order (Φ.symm y) fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hyz, hy _ h_step_hyp_30152] at h
    exact h_step_hyp_21172 (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  refine ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, ?_⟩
  have h2 := (hΦ n (Φ.symm y) polynomial_rings_le_of_mvpoly_poly_lem_152).2
  rw [hyz] at h2
  rw [h2, ← mul_assoc, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one, one_mul]

private lemma core_arithmetic_prop_lem_3760 {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ)
    (hΨ : IsCoeffEqZeroPred6 ν Ψ) : IsCoeffEqZeroPred6 (μ * ν) (Φ.trans Ψ) := by
  intro n y hy
  obtain ⟨h1, h2⟩ := hΦ n y hy
  obtain ⟨h3, h4⟩ := hΨ n (Φ y) h1
  refine ⟨h3, ?_⟩
  rw [AlgEquiv.trans_apply, h4, h2, mul_zpow, Units.val_mul]
  ring

private def mvpolyPolyDegDef (μ : Rˣ) : R⸨X⸩ →+ R⸨X⸩ where
  toFun y := ⟨fun n => ((μ ^ n : Rˣ) : R) * y.coeff n,
    y.isPWO_support.mono fun n hn h => hn (by simp only [h, mul_zero])⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

private lemma coeff_eq_lem_714 (μ : Rˣ) (y : R⸨X⸩) (n : ℤ) :
    (mvpolyPolyDegDef μ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n := rfl

private lemma matrix_linear_eq_lem_3434 (μ : Rˣ) (k : ℤ) (c : R) :
    mvpolyPolyDegDef μ (single k c) = single k (((μ ^ k : Rˣ) : R) * c) := by
  ext n
  rw [coeff_eq_lem_714, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

private lemma coeff_eq_zero_lem_118 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) :
    ∀ m < (1 : ℤ), (Φ (single 1 1) - single 1 1).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_sub, (hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne
    (by omega)).1 m hm, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

private lemma coeff_eq_lem_836 (hex : CoeffStruct22) (μ : Rˣ) : ∃ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩,
    IsCoeffEqZeroPred6 μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n := by
  obtain ⟨Φ, ⟨hΦ, hX⟩, -⟩ := hex R μ (single 1 (μ : R)) (HahnSeries.coeff_single_same _ _)
    (fun n hn => HahnSeries.coeff_single_of_ne (by omega))
  refine ⟨Φ, hΦ, fun y n => ?_⟩
  have h_step_hyp_38152 : Φ (single (-1) 1) = single (-1) ((μ⁻¹ : Rˣ) : R) := by
    refine matrix_linear_eq_lem_4268 (w := single 1 (μ : R)) ?_ ?_
    · rw [← hX, ← map_mul, matrix_linear_eq_lem_2492, map_one]
    · rw [HahnSeries.single_mul_single, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have hs : ∀ (k : ℤ) (c : R), Φ (single k c) = mvpolyPolyDegDef μ (single k c) := by
    refine matrix_linear_prop_lem_32 (fun y => Φ y = mvpolyPolyDegDef μ y) (fun c => ?_) (fun k c h => ?_)
      (fun k c h => ?_)
    · rw [matrix_linear_eq_lem_3434, matrix_linear_eq_lem_12164, Φ.commutes, zpow_zero, Units.val_one,
        one_mul, matrix_linear_eq_lem_12164]
    · simp only [matrix_linear_eq_lem_3434] at h ⊢
      rw [core_arithmetic_eq_lem_13228, map_mul, h, hX, HahnSeries.single_mul_single, zpow_add_one,
        Units.val_mul]
      congr 1; ring
    · simp only [matrix_linear_eq_lem_3434] at h ⊢
      rw [matrix_linear_eq_lem_11030, map_mul, h, h_step_hyp_38152, HahnSeries.single_mul_single, ← sub_eq_add_neg,
        zpow_sub_one, Units.val_mul]
      congr 1; ring
  have key := coeff_mem_lem_226 ((Φ : R⸨X⸩ →+* R⸨X⸩).toAddMonoidHom - mvpolyPolyDegDef μ) ⊥
    (fun N z hz m hm => by
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, coeff_eq_lem_714, (hΦ N z hz).1 m hm, hz m hm,
        mul_zero, sub_zero])
    (fun k c n => by
      rw [AddSubgroup.mem_bot]
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, coeff_eq_lem_714]
      rw [hs, coeff_eq_lem_714, sub_self]) y n
  rw [AddSubgroup.mem_bot] at key
  simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    RingHom.coe_coe, HahnSeries.coeff_sub, coeff_eq_lem_714] at key
  exact sub_eq_zero.1 key

private lemma matrix_linear_eq_lem_11816 {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x + y).map ρ = x.map ρ + y.map ρ := by
  ext; simp

private lemma matrix_linear_eq_lem_11456 {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

private lemma matrix_linear_eq_lem_9450 {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (1 : R⸨X⸩).map ρ = 1 := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
  split_ifs <;> simp

private lemma coeff_le_lem {R' : Type} [CommRing R'] (ρ : R →+* R') (k : ℤ) (c : R) :
    (single k c : R⸨X⸩).map ρ = single k (ρ c) := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma polynomial_rings_eq_lem_4166 (hex : CoeffStruct22) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ)
    (R' : Type) [CommRing R'] (ρ : R →+* R') : ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩,
      IsCoeffEqZeroPred6 (Units.map (ρ : R →* R') μ) Φ' ∧ ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  have hu := hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne (by omega)
  obtain ⟨Φ', ⟨h_step_hyp_48670, hX'⟩, -⟩ := hex R' (Units.map (ρ : R →* R') μ) ((Φ (single 1 1)).map ρ)
    (by rw [HahnSeries.map_coeff, hu.2, HahnSeries.coeff_single_same, mul_one, zpow_one]; rfl)
    (fun n hn => by rw [HahnSeries.map_coeff, hu.1 n hn, map_zero])
  refine ⟨Φ', h_step_hyp_48670, fun y => ?_⟩
  have hX : Φ' ((single 1 1 : R⸨X⸩).map ρ) = (Φ (single 1 1)).map ρ := by
    rw [coeff_le_lem, map_one, hX']
  have h_step_hyp_38152 : Φ' ((single (-1) 1 : R⸨X⸩).map ρ) = (Φ (single (-1) 1)).map ρ := by
    refine matrix_linear_eq_lem_4268 (w := (Φ (single 1 1)).map ρ) ?_ ?_
    · rw [← hX, ← map_mul, ← matrix_linear_eq_lem_11456, matrix_linear_eq_lem_2492, matrix_linear_eq_lem_9450,
        map_one]
    · rw [← matrix_linear_eq_lem_11456, ← map_mul, matrix_linear_eq_lem_2492, map_one, matrix_linear_eq_lem_9450]
  have hs : ∀ (k : ℤ) (c : R), Φ' ((single k c : R⸨X⸩).map ρ) = (Φ (single k c)).map ρ := by
    refine matrix_linear_prop_lem_2344 (fun y => Φ' (y.map ρ) = (Φ y).map ρ) (fun c => ?_)
      (fun a b ha hb => ?_) hX h_step_hyp_38152
    · rw [coeff_le_lem, matrix_linear_eq_lem_12164, matrix_linear_eq_lem_12164, Φ'.commutes, Φ.commutes,
        ← matrix_linear_eq_lem_12164, ← matrix_linear_eq_lem_12164, coeff_le_lem]
    · rw [matrix_linear_eq_lem_11456, map_mul, ha, hb, map_mul, matrix_linear_eq_lem_11456]
  let F : R⸨X⸩ →+ R'⸨X⸩ := AddMonoidHom.mk' (fun y => Φ' (y.map ρ) - (Φ y).map ρ) fun a b => by
    simp only [matrix_linear_eq_lem_11816, map_add]; abel
  have key := coeff_mem_lem_226 F ⊥
    (fun N z hz m hm => by
      have h1 : ∀ m < N, (z.map ρ).coeff m = 0 := fun m hm => by
        rw [HahnSeries.map_coeff, hz m hm, map_zero]
      simp only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, HahnSeries.map_coeff,
        (h_step_hyp_48670 N _ h1).1 m hm, (hΦ N z hz).1 m hm, map_zero, sub_zero])
    (fun k c n => by simp only [F, AddMonoidHom.mk'_apply, hs, sub_self, HahnSeries.coeff_zero,
      AddSubgroup.zero_mem])
  ext n
  have := key y n
  rw [AddSubgroup.mem_bot] at this
  simpa only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, sub_eq_zero] using this

private lemma deriv_coeff_eq_zero_lem_22 {N : ℤ} {y : R⸨X⸩} (hy : ∀ m < N, y.coeff m = 0) :
    ∀ m < N - 1, (LaurentSeries.derivative R y).coeff m = 0 := by
  intro m hm
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by omega), smul_zero]

private lemma ideal_deriv_prop_lem {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) (I : Ideal R)
    (he : ConvexMeasureNs78 (I : Set R) (Φ (single 1 1) - single 1 1)) (y : R⸨X⸩) :
    ConvexMeasureNs78 (I : Set R) (Φ y - y) ∧ ConvexMeasureNs78 ((I ^ 2 : Ideal R) : Set R)
      (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y) := by
  set X : R⸨X⸩ := single 1 1 with h_step_hyp_53260
  set matrixDerivDef_4 : R⸨X⸩ := single (-1) 1 with h_step_hyp_16588
  set u := Φ X with h_step_hyp_42056
  set v := Φ matrixDerivDef_4 with h_step_hyp_52626
  have h_step_hyp_33148 : X * matrixDerivDef_4 = 1 := matrix_linear_eq_lem_2492
  have huv : u * v = 1 := by rw [h_step_hyp_42056, h_step_hyp_52626, ← map_mul, h_step_hyp_33148, map_one]
  have h_step_hyp_13266 : ConvexMeasureNs78 (I : Set R) (v - matrixDerivDef_4) := by
    rw [show v - matrixDerivDef_4 = -(matrixDerivDef_4 * v) * (u - X) by linear_combination matrixDerivDef_4 * huv - v * h_step_hyp_33148]
    exact matrix_linear_prop_of_ideal_lem_8 _ he
  have h_step_hyp_1238 : ConvexMeasureNs78 (I : Set R) (matrixDerivDef_4 - v) := by rw [← neg_sub]; exact matrix_linear_prop_of_ideal_lem_38 h_step_hyp_13266
  have hs : ∀ (k : ℤ) (c : R), ConvexMeasureNs78 (I : Set R) (Φ (single k c) - single k c) ∧
      ConvexMeasureNs78 ((I ^ 2 : Ideal R) : Set R) (Φ (single k c) - single k c -
        (u - X) * LaurentSeries.derivative R (single k c)) := by
    refine matrix_linear_prop_lem_32 (fun y => ConvexMeasureNs78 (I : Set R) (Φ y - y) ∧
      ConvexMeasureNs78 ((I ^ 2 : Ideal R) : Set R) (Φ y - y - (u - X) * LaurentSeries.derivative R y))
      (fun c => ?_) (fun k c h => ?_) (fun k c h => ?_)
    · rw [deriv_eq_lem_516, Int.cast_zero, zero_mul, HahnSeries.single_eq_zero, mul_zero,
        matrix_linear_eq_lem_12164, Φ.commutes, sub_self, sub_zero]
      exact ⟨integral_eq_zero_lem_2 _, integral_eq_zero_lem_2 _⟩
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k + 1) c) =
          LaurentSeries.derivative R (single k c) * X + single k c := by
        rw [deriv_eq_lem_516, deriv_eq_lem_516, h_step_hyp_53260, HahnSeries.single_mul_single,
          add_sub_cancel_right, sub_add_cancel, mul_one, ← HahnSeries.single_add]
        congr 1; push_cast; ring
      have hm : Φ (single (k + 1) c) = Φ (single k c) * u := by rw [core_arithmetic_eq_lem_13228, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k + 1) c) - single (k + 1) c = (Φ (single k c) - single k c) * u +
          single k c * (u - X) by rw [hm, core_arithmetic_eq_lem_13228]; ring]
        exact matrix_linear_prop_of_ideal_lem_42 (matrix_linear_prop_of_ideal_lem_52 u h1) (matrix_linear_prop_of_ideal_lem_8 _ he)
      · rw [show Φ (single (k + 1) c) - single (k + 1) c -
            (u - X) * LaurentSeries.derivative R (single (k + 1) c) =
          (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * X +
            (Φ (single k c) - single k c) * (u - X) by rw [hm, hd, core_arithmetic_eq_lem_13228]; ring]
        exact matrix_linear_prop_of_ideal_lem_42 (matrix_linear_prop_of_ideal_lem_52 X h2) (ideal_prop_lem_76 h1 he)
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k - 1) c) =
          LaurentSeries.derivative R (single k c) * matrixDerivDef_4 - single k c * matrixDerivDef_4 * matrixDerivDef_4 := by
        rw [deriv_eq_lem_516, deriv_eq_lem_516, h_step_hyp_16588, HahnSeries.single_mul_single,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          show k - 1 + -1 = k - 1 - 1 by ring, show k + -1 + -1 = k - 1 - 1 by ring,
          ← HahnSeries.single_sub]
        congr 1; push_cast; ring
      have hm : Φ (single (k - 1) c) = Φ (single k c) * v := by rw [matrix_linear_eq_lem_11030, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k - 1) c) - single (k - 1) c = (Φ (single k c) - single k c) * v +
          single k c * (v - matrixDerivDef_4) by rw [hm, matrix_linear_eq_lem_11030]; ring]
        exact matrix_linear_prop_of_ideal_lem_42 (matrix_linear_prop_of_ideal_lem_52 v h1) (matrix_linear_prop_of_ideal_lem_8 _ h_step_hyp_13266)
      · rw [show Φ (single (k - 1) c) - single (k - 1) c -
            (u - X) * LaurentSeries.derivative R (single (k - 1) c) =
          single k c * (matrixDerivDef_4 * ((u - X) * (matrixDerivDef_4 - v))) +
            (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * v +
            LaurentSeries.derivative R (single k c) * ((u - X) * (v - matrixDerivDef_4)) by
          rw [hm, hd, matrix_linear_eq_lem_11030]
          linear_combination (single k c * matrixDerivDef_4) * huv - (single k c * v) * h_step_hyp_33148]
        exact matrix_linear_prop_of_ideal_lem_42 (matrix_linear_prop_of_ideal_lem_42 (matrix_linear_prop_of_ideal_lem_8 _ (matrix_linear_prop_of_ideal_lem_8 _ (ideal_prop_lem_76 he h_step_hyp_1238)))
          (matrix_linear_prop_of_ideal_lem_52 v h2)) (matrix_linear_prop_of_ideal_lem_8 _ (ideal_prop_lem_76 he h_step_hyp_13266))
  have heN := coeff_eq_zero_lem_118 hΦ
  let F₁ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk' (fun y => Φ y - y) fun a b => by
    simp only [map_add]; abel
  let F₂ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk'
    (fun y => Φ y - y - (u - X) * LaurentSeries.derivative R y) fun a b => by
      simp only [map_add]; ring
  refine ⟨fun n => ?_, fun n => ?_⟩
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeff_mem_lem_226 F₁ I.toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).1 n)) y n)
    simp only [F₁, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      sub_zero]
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeff_mem_lem_226 F₂ (I ^ 2).toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).2 n)) y n)
    have h3 : ((u - X) * LaurentSeries.derivative R z).coeff m = 0 :=
      coeff_eq_zero_lem_182 heN (deriv_coeff_eq_zero_lem_22 hz) m (by omega)
    simp only [F₂, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      h3, sub_zero]

theorem matrix_linear_eq_lem_4666 : IsCoreArithmeticEqPred898 := by
  intro hex R _
  exact ⟨matrix_linear_eq_lem_5702, fun μ => ⟨coeff_eq_lem_836 hex μ, fun Φ hΦ => ⟨core_arithmetic_prop_lem_1068 hΦ,
    fun _ _ hΨ => core_arithmetic_prop_lem_3760 hΦ hΨ, fun R' _ ρ => polynomial_rings_eq_lem_4166 hex hΦ R' ρ,
    fun I he y => ideal_deriv_prop_lem hΦ I he y⟩⟩⟩

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
