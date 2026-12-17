import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
open HahnSeries (single)

variable {R : Type} [CommRing R]

private lemma coeff_eq_zero_of_laurent_lem_11 {x y : R⸨X⸩} {p q : ℤ} (hx : ∀ m < p, x.coeff m = 0)
    (hy : ∀ m < q, y.coeff m = 0) : ∀ m < p + q, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : aux_sym_9412.1 < p
  · rw [hx _ h, zero_mul]
  · rw [hy aux_sym_9412.2 (by omega), mul_zero]

private lemma aux_lem_23324 {I : Ideal R} {x y : R⸨X⸩} (hx : AuxNs381 (I : Set R) x)
    (hy : AuxNs381 (I : Set R) y) : AuxNs381 (I : Set R) (x + y) := fun n => by
  rw [HahnSeries.coeff_add]; exact I.add_mem (hx n) (hy n)

private lemma of_laurent_ideal_lem_3 {I : Ideal R} {x : R⸨X⸩} (hx : AuxNs381 (I : Set R) x) :
    AuxNs381 (I : Set R) (-x) := fun n => by
  rw [HahnSeries.coeff_neg]; exact I.neg_mem (hx n)

private lemma of_laurent_ideal_lem {I : Ideal R} (x : R⸨X⸩) {y : R⸨X⸩} (hy : AuxNs381 (I : Set R) y) :
    AuxNs381 (I : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact I.sum_mem fun aux_sym_9412 _ => I.mul_mem_left _ (hy aux_sym_9412.2)

private lemma of_laurent_ideal_lem_4 {I : Ideal R} {x : R⸨X⸩} (y : R⸨X⸩) (hx : AuxNs381 (I : Set R) x) :
    AuxNs381 (I : Set R) (x * y) := by
  rw [mul_comm]; exact of_laurent_ideal_lem y hx

private lemma ideal_of_laurent_lem {I : Ideal R} {x y : R⸨X⸩} (hx : AuxNs381 (I : Set R) x)
    (hy : AuxNs381 (I : Set R) y) : AuxNs381 ((I ^ 2 : Ideal R) : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun aux_sym_9412 _ => by rw [pow_two]; exact Ideal.mul_mem_mul (hx aux_sym_9412.1) (hy aux_sym_9412.2)

private lemma coeff_mem_of_laurent_lem {S : Type} [CommRing S] (F : R⸨X⸩ →+ S⸨X⸩)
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

private lemma of_laurent_lem_2 (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (aux_sym_10764 : ∀ (k : ℤ) c, P (single k c) → P (single (k + 1) c))
    (h_step_7145 : ∀ (k : ℤ) c, P (single k c) → P (single (k - 1) c)) (k : ℤ) (c : R) :
    P (single k c) := by
  induction k using Int.induction_on with
  | zero => exact h0 c
  | succ k ih => exact aux_sym_10764 _ _ ih
  | pred k ih => exact h_step_7145 _ _ ih

private lemma laurent_alg_hom_eq_lem_36 (c : R) : (single 0 c : R⸨X⸩) = algebraMap R R⸨X⸩ c := by
  simp [HahnSeries.algebraMap_apply']

private lemma laurent_eq_lem_7 :
    (single 1 1 : R⸨X⸩) * single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single, mul_one]; rfl

private lemma laurent_eq_lem_12 (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c : R⸨X⸩) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp [zsmul_eq_mul]
  · simp [h, show n + 1 ≠ k by omega]

private lemma aux_lem_2976 (I : Ideal R) : AuxNs381 (I : Set R) (0 : R⸨X⸩) := fun n => by
  rw [HahnSeries.coeff_zero]; exact I.zero_mem

private lemma aux_eq_lem_5084 {w a b : R⸨X⸩} (ha : w * a = 1) (hb : w * b = 1) : a = b := by
  linear_combination b * ha - a * hb

private lemma laurent_eq_lem_10 (k : ℤ) (c : R) :
    (single (k + 1) c : R⸨X⸩) = single k c * single 1 1 := by
  rw [HahnSeries.single_mul_single, mul_one]

private lemma laurent_eq_lem_16 (k : ℤ) (c : R) :
    (single (k - 1) c : R⸨X⸩) = single k c * single (-1) 1 := by
  rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]

private lemma of_laurent_lem_37 (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hX : P (single 1 1)) (h_step_33693 : P (single (-1) 1))
    (k : ℤ) (c : R) : P (single k c) :=
  of_laurent_lem_2 P h0 (fun k c h => by rw [laurent_eq_lem_10]; exact hmul _ _ h hX)
    (fun k c h => by rw [laurent_eq_lem_16]; exact hmul _ _ h h_step_33693) k c

private lemma laurent_alg_hom_lem_3 : auxDef_8378 (1 : Rˣ) (AlgEquiv.refl : R⸨X⸩ ≃ₐ[R] R⸨X⸩) :=
  fun n y hy => ⟨hy, by rw [one_zpow, Units.val_one, one_mul]; rfl⟩

private lemma of_laurent_alg_hom_lem_4 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 μ Φ) :
    auxDef_8378 μ⁻¹ Φ.symm := by
  intro n y hy
  have hyz : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
  have aux_sym_8976 : ∀ m < n, (Φ.symm y).coeff m = 0 := by
    intro m hm
    by_contra h_step_9658
    have h_step_18726 : Φ.symm y ≠ 0 := fun h => h_step_9658 (by rw [h, HahnSeries.coeff_zero])
    have h_step_26621 : (Φ.symm y).order < n :=
      lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero h_step_9658) hm
    have h := (hΦ (Φ.symm y).order (Φ.symm y) fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hyz, hy _ h_step_26621] at h
    exact h_step_18726 (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  refine ⟨aux_sym_8976, ?_⟩
  have h2 := (hΦ n (Φ.symm y) aux_sym_8976).2
  rw [hyz] at h2
  rw [h2, ← mul_assoc, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one, one_mul]

private lemma of_laurent_alg_hom_lem_23 {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 μ Φ)
    (hΨ : auxDef_8378 ν Ψ) : auxDef_8378 (μ * ν) (Φ.trans Ψ) := by
  intro n y hy
  obtain ⟨h1, h2⟩ := hΦ n y hy
  obtain ⟨h3, h4⟩ := hΨ n (Φ y) h1
  refine ⟨h3, ?_⟩
  rw [AlgEquiv.trans_apply, h4, h2, mul_zpow, Units.val_mul]
  ring

private def aux_decl_337 (μ : Rˣ) : R⸨X⸩ →+ R⸨X⸩ where
  toFun y := ⟨fun n => ((μ ^ n : Rˣ) : R) * y.coeff n,
    y.isPWO_support.mono fun n hn h => hn (by simp only [h, mul_zero])⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

private lemma coeff_eq_of_laurent_lem_10 (μ : Rˣ) (y : R⸨X⸩) (n : ℤ) :
    (aux_decl_337 μ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n := rfl

private lemma aux_eq_lem_4115 (μ : Rˣ) (k : ℤ) (c : R) :
    aux_decl_337 μ (single k c) = single k (((μ ^ k : Rˣ) : R) * c) := by
  ext n
  rw [coeff_eq_of_laurent_lem_10, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

private lemma coeff_eq_zero_of_laurent_alg_hom_lem_4 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 μ Φ) :
    ∀ m < (1 : ℤ), (Φ (single 1 1) - single 1 1).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_sub, (hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne
    (by omega)).1 m hm, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

private lemma laurent_alg_hom_eq_lem_33 (hex : laurentCoeffDef_3) (μ : Rˣ) : ∃ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩,
    auxDef_8378 μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n := by
  obtain ⟨Φ, ⟨hΦ, hX⟩, -⟩ := hex R μ (single 1 (μ : R)) (HahnSeries.coeff_single_same _ _)
    (fun n hn => HahnSeries.coeff_single_of_ne (by omega))
  refine ⟨Φ, hΦ, fun y n => ?_⟩
  have h_step_33693 : Φ (single (-1) 1) = single (-1) ((μ⁻¹ : Rˣ) : R) := by
    refine aux_eq_lem_5084 (w := single 1 (μ : R)) ?_ ?_
    · rw [← hX, ← map_mul, laurent_eq_lem_7, map_one]
    · rw [HahnSeries.single_mul_single, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have hs : ∀ (k : ℤ) (c : R), Φ (single k c) = aux_decl_337 μ (single k c) := by
    refine of_laurent_lem_2 (fun y => Φ y = aux_decl_337 μ y) (fun c => ?_) (fun k c h => ?_)
      (fun k c h => ?_)
    · rw [aux_eq_lem_4115, laurent_alg_hom_eq_lem_36, Φ.commutes, zpow_zero, Units.val_one,
        one_mul, laurent_alg_hom_eq_lem_36]
    · simp only [aux_eq_lem_4115] at h ⊢
      rw [laurent_eq_lem_10, map_mul, h, hX, HahnSeries.single_mul_single, zpow_add_one,
        Units.val_mul]
      congr 1; ring
    · simp only [aux_eq_lem_4115] at h ⊢
      rw [laurent_eq_lem_16, map_mul, h, h_step_33693, HahnSeries.single_mul_single, ← sub_eq_add_neg,
        zpow_sub_one, Units.val_mul]
      congr 1; ring
  have key := coeff_mem_of_laurent_lem ((Φ : R⸨X⸩ →+* R⸨X⸩).toAddMonoidHom - aux_decl_337 μ) ⊥
    (fun N z hz m hm => by
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, coeff_eq_of_laurent_lem_10, (hΦ N z hz).1 m hm, hz m hm,
        mul_zero, sub_zero])
    (fun k c n => by
      rw [AddSubgroup.mem_bot]
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, coeff_eq_of_laurent_lem_10]
      rw [hs, coeff_eq_of_laurent_lem_10, sub_self]) y n
  rw [AddSubgroup.mem_bot] at key
  simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    RingHom.coe_coe, HahnSeries.coeff_sub, coeff_eq_of_laurent_lem_10] at key
  exact sub_eq_zero.1 key

private lemma eq_of_laurent_ring_hom_lem_21 {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x + y).map ρ = x.map ρ + y.map ρ := by
  ext; simp

private lemma eq_of_laurent_ring_hom_lem_20 {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

private lemma laurent_eq_of_ring_hom_lem_5 {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (1 : R⸨X⸩).map ρ = 1 := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
  split_ifs <;> simp

private lemma eq_of_ring_hom_lem_7 {R' : Type} [CommRing R'] (ρ : R →+* R') (k : ℤ) (c : R) :
    (single k c : R⸨X⸩).map ρ = single k (ρ c) := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma laurent_alg_hom_eq_of_ring_hom_lem_3 (hex : laurentCoeffDef_3) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 μ Φ)
    (R' : Type) [CommRing R'] (ρ : R →+* R') : ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩,
      auxDef_8378 (Units.map (ρ : R →* R') μ) Φ' ∧ ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  have hu := hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne (by omega)
  obtain ⟨Φ', ⟨h_step_43071, hX'⟩, -⟩ := hex R' (Units.map (ρ : R →* R') μ) ((Φ (single 1 1)).map ρ)
    (by rw [HahnSeries.map_coeff, hu.2, HahnSeries.coeff_single_same, mul_one, zpow_one]; rfl)
    (fun n hn => by rw [HahnSeries.map_coeff, hu.1 n hn, map_zero])
  refine ⟨Φ', h_step_43071, fun y => ?_⟩
  have hX : Φ' ((single 1 1 : R⸨X⸩).map ρ) = (Φ (single 1 1)).map ρ := by
    rw [eq_of_ring_hom_lem_7, map_one, hX']
  have h_step_33693 : Φ' ((single (-1) 1 : R⸨X⸩).map ρ) = (Φ (single (-1) 1)).map ρ := by
    refine aux_eq_lem_5084 (w := (Φ (single 1 1)).map ρ) ?_ ?_
    · rw [← hX, ← map_mul, ← eq_of_laurent_ring_hom_lem_20, laurent_eq_lem_7, laurent_eq_of_ring_hom_lem_5,
        map_one]
    · rw [← eq_of_laurent_ring_hom_lem_20, ← map_mul, laurent_eq_lem_7, map_one, laurent_eq_of_ring_hom_lem_5]
  have hs : ∀ (k : ℤ) (c : R), Φ' ((single k c : R⸨X⸩).map ρ) = (Φ (single k c)).map ρ := by
    refine of_laurent_lem_37 (fun y => Φ' (y.map ρ) = (Φ y).map ρ) (fun c => ?_)
      (fun a b ha hb => ?_) hX h_step_33693
    · rw [eq_of_ring_hom_lem_7, laurent_alg_hom_eq_lem_36, laurent_alg_hom_eq_lem_36, Φ'.commutes, Φ.commutes,
        ← laurent_alg_hom_eq_lem_36, ← laurent_alg_hom_eq_lem_36, eq_of_ring_hom_lem_7]
    · rw [eq_of_laurent_ring_hom_lem_20, map_mul, ha, hb, map_mul, eq_of_laurent_ring_hom_lem_20]
  let F : R⸨X⸩ →+ R'⸨X⸩ := AddMonoidHom.mk' (fun y => Φ' (y.map ρ) - (Φ y).map ρ) fun a b => by
    simp only [eq_of_laurent_ring_hom_lem_21, map_add]; abel
  have key := coeff_mem_of_laurent_lem F ⊥
    (fun N z hz m hm => by
      have h1 : ∀ m < N, (z.map ρ).coeff m = 0 := fun m hm => by
        rw [HahnSeries.map_coeff, hz m hm, map_zero]
      simp only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, HahnSeries.map_coeff,
        (h_step_43071 N _ h1).1 m hm, (hΦ N z hz).1 m hm, map_zero, sub_zero])
    (fun k c n => by simp only [F, AddMonoidHom.mk'_apply, hs, sub_self, HahnSeries.coeff_zero,
      AddSubgroup.zero_mem])
  ext n
  have := key y n
  rw [AddSubgroup.mem_bot] at this
  simpa only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, sub_eq_zero] using this

private lemma coeff_eq_zero_lem_60 {N : ℤ} {y : R⸨X⸩} (hy : ∀ m < N, y.coeff m = 0) :
    ∀ m < N - 1, (LaurentSeries.derivative R y).coeff m = 0 := by
  intro m hm
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by omega), smul_zero]

private lemma laurent_ideal_of_alg_hom_lem {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 μ Φ) (I : Ideal R)
    (he : AuxNs381 (I : Set R) (Φ (single 1 1) - single 1 1)) (y : R⸨X⸩) :
    AuxNs381 (I : Set R) (Φ y - y) ∧ AuxNs381 ((I ^ 2 : Ideal R) : Set R)
      (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y) := by
  set X : R⸨X⸩ := single 1 1 with h_step_47152
  set aux_sym_6141 : R⸨X⸩ := single (-1) 1 with h_step_14605
  set u := Φ X with h_step_37092
  set v := Φ aux_sym_6141 with h_step_46596
  have h_step_29209 : X * aux_sym_6141 = 1 := laurent_eq_lem_7
  have huv : u * v = 1 := by rw [h_step_37092, h_step_46596, ← map_mul, h_step_29209, map_one]
  have h_step_11701 : AuxNs381 (I : Set R) (v - aux_sym_6141) := by
    rw [show v - aux_sym_6141 = -(aux_sym_6141 * v) * (u - X) by linear_combination aux_sym_6141 * huv - v * h_step_29209]
    exact of_laurent_ideal_lem _ he
  have h_step_1059 : AuxNs381 (I : Set R) (aux_sym_6141 - v) := by rw [← neg_sub]; exact of_laurent_ideal_lem_3 h_step_11701
  have hs : ∀ (k : ℤ) (c : R), AuxNs381 (I : Set R) (Φ (single k c) - single k c) ∧
      AuxNs381 ((I ^ 2 : Ideal R) : Set R) (Φ (single k c) - single k c -
        (u - X) * LaurentSeries.derivative R (single k c)) := by
    refine of_laurent_lem_2 (fun y => AuxNs381 (I : Set R) (Φ y - y) ∧
      AuxNs381 ((I ^ 2 : Ideal R) : Set R) (Φ y - y - (u - X) * LaurentSeries.derivative R y))
      (fun c => ?_) (fun k c h => ?_) (fun k c h => ?_)
    · rw [laurent_eq_lem_12, Int.cast_zero, zero_mul, HahnSeries.single_eq_zero, mul_zero,
        laurent_alg_hom_eq_lem_36, Φ.commutes, sub_self, sub_zero]
      exact ⟨aux_lem_2976 _, aux_lem_2976 _⟩
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k + 1) c) =
          LaurentSeries.derivative R (single k c) * X + single k c := by
        rw [laurent_eq_lem_12, laurent_eq_lem_12, h_step_47152, HahnSeries.single_mul_single,
          add_sub_cancel_right, sub_add_cancel, mul_one, ← HahnSeries.single_add]
        congr 1; push_cast; ring
      have hm : Φ (single (k + 1) c) = Φ (single k c) * u := by rw [laurent_eq_lem_10, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k + 1) c) - single (k + 1) c = (Φ (single k c) - single k c) * u +
          single k c * (u - X) by rw [hm, laurent_eq_lem_10]; ring]
        exact aux_lem_23324 (of_laurent_ideal_lem_4 u h1) (of_laurent_ideal_lem _ he)
      · rw [show Φ (single (k + 1) c) - single (k + 1) c -
            (u - X) * LaurentSeries.derivative R (single (k + 1) c) =
          (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * X +
            (Φ (single k c) - single k c) * (u - X) by rw [hm, hd, laurent_eq_lem_10]; ring]
        exact aux_lem_23324 (of_laurent_ideal_lem_4 X h2) (ideal_of_laurent_lem h1 he)
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k - 1) c) =
          LaurentSeries.derivative R (single k c) * aux_sym_6141 - single k c * aux_sym_6141 * aux_sym_6141 := by
        rw [laurent_eq_lem_12, laurent_eq_lem_12, h_step_14605, HahnSeries.single_mul_single,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          show k - 1 + -1 = k - 1 - 1 by ring, show k + -1 + -1 = k - 1 - 1 by ring,
          ← HahnSeries.single_sub]
        congr 1; push_cast; ring
      have hm : Φ (single (k - 1) c) = Φ (single k c) * v := by rw [laurent_eq_lem_16, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k - 1) c) - single (k - 1) c = (Φ (single k c) - single k c) * v +
          single k c * (v - aux_sym_6141) by rw [hm, laurent_eq_lem_16]; ring]
        exact aux_lem_23324 (of_laurent_ideal_lem_4 v h1) (of_laurent_ideal_lem _ h_step_11701)
      · rw [show Φ (single (k - 1) c) - single (k - 1) c -
            (u - X) * LaurentSeries.derivative R (single (k - 1) c) =
          single k c * (aux_sym_6141 * ((u - X) * (aux_sym_6141 - v))) +
            (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * v +
            LaurentSeries.derivative R (single k c) * ((u - X) * (v - aux_sym_6141)) by
          rw [hm, hd, laurent_eq_lem_16]
          linear_combination (single k c * aux_sym_6141) * huv - (single k c * v) * h_step_29209]
        exact aux_lem_23324 (aux_lem_23324 (of_laurent_ideal_lem _ (of_laurent_ideal_lem _ (ideal_of_laurent_lem he h_step_1059)))
          (of_laurent_ideal_lem_4 v h2)) (of_laurent_ideal_lem _ (ideal_of_laurent_lem he h_step_11701))
  have heN := coeff_eq_zero_of_laurent_alg_hom_lem_4 hΦ
  let F₁ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk' (fun y => Φ y - y) fun a b => by
    simp only [map_add]; abel
  let F₂ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk'
    (fun y => Φ y - y - (u - X) * LaurentSeries.derivative R y) fun a b => by
      simp only [map_add]; ring
  refine ⟨fun n => ?_, fun n => ?_⟩
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeff_mem_of_laurent_lem F₁ I.toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).1 n)) y n)
    simp only [F₁, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      sub_zero]
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeff_mem_of_laurent_lem F₂ (I ^ 2).toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).2 n)) y n)
    have h3 : ((u - X) * LaurentSeries.derivative R z).coeff m = 0 :=
      coeff_eq_zero_of_laurent_lem_11 heN (coeff_eq_zero_lem_60 hz) m (by omega)
    simp only [F₂, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      h3, sub_zero]

theorem aux_lem_11144 : auxDef_4209 := by
  intro hex R _
  exact ⟨laurent_alg_hom_lem_3, fun μ => ⟨laurent_alg_hom_eq_lem_33 hex μ, fun Φ hΦ => ⟨of_laurent_alg_hom_lem_4 hΦ,
    fun _ _ hΨ => of_laurent_alg_hom_lem_23 hΦ hΨ, fun R' _ ρ => laurent_alg_hom_eq_of_ring_hom_lem_3 hex hΦ R' ρ,
    fun I he y => laurent_ideal_of_alg_hom_lem hΦ I he y⟩⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
