import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

variable {R : Type} [CommRing R]

private def IsCoeffEqZeroPred (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) : Prop :=
  ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
    (∀ m < n, (f y).coeff m = 0) ∧ (f y).coeff n = (μ ^ n : Rˣ) * y.coeff n

private theorem coeff_eq_lem_958 {n : ℤ} {y : R⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    y = single n 1 * HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => y.coeff (n + k)) := by
  ext m
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · exact hy m (by omega)
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (by omega)]
    congr 1
    omega

private def coeffCoeffAbsDef (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) (k : ℤ) : ℕ → R⸨X⸩
  | 0 => 0
  | i + 1 => coeffCoeffAbsDef μ f z k i + single (k + i)
      ((((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (coeffCoeffAbsDef μ f z k i)).coeff (k + i))

private theorem coeff_eq_zero_lem_292 (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    (hm : m < k) (i : ℕ) : (coeffCoeffAbsDef μ f z k i).coeff m = 0 := by
  induction i with
  | zero => simp [coeffCoeffAbsDef]
  | succ i ih =>
    rw [coeffCoeffAbsDef, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem coeff_eq_lem_810 (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    {i j : ℕ} (hij : i ≤ j) (hm : m < k + i) :
    (coeffCoeffAbsDef μ f z k j).coeff m = (coeffCoeffAbsDef μ f z k i).coeff m := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [coeffCoeffAbsDef, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem coeff_eq_zero_lem_18 {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : IsCoeffEqZeroPred μ f)
    {z : R⸨X⸩} {k : ℤ} (hz : ∀ m < k, z.coeff m = 0) (i : ℕ) :
    ∀ m < k + i, (z - f (coeffCoeffAbsDef μ f z k i)).coeff m = 0 := by
  induction i with
  | zero =>
    intro m hm
    simpa [coeffCoeffAbsDef] using hz m (by simpa using hm)
  | succ i ih =>
    intro m hm
    set c : R := (((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (coeffCoeffAbsDef μ f z k i)).coeff (k + i)
    have hs := hf (k + i) (single (k + i) c) fun m hm => by
      exact HahnSeries.coeff_single_of_ne (by omega)
    have hsplit : z - f (coeffCoeffAbsDef μ f z k (i + 1)) =
        (z - f (coeffCoeffAbsDef μ f z k i)) - f (single (k + i) c) := by
      rw [coeffCoeffAbsDef, map_add]
      abel
    rw [hsplit, HahnSeries.coeff_sub]
    rcases lt_or_eq_of_le (show m ≤ k + i by push_cast at hm; omega) with h | h
    · rw [ih m h, hs.1 m h, sub_zero]
    · subst h
      rw [hs.2, HahnSeries.coeff_single_same, ← mul_assoc, Units.mul_inv, one_mul, sub_self]

private theorem bij_prop_lem_16 {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : IsCoeffEqZeroPred μ f) :
    Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).2 fun y hy => ?_, fun z => ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    have h := (hf y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hy, HahnSeries.coeff_zero] at h
    exact coeff_ne_zero_of_val_lem (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  · set k := z.order
    have hz : ∀ m < k, z.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    set y : R⸨X⸩ := single k 1 * HahnSeries.ofPowerSeries ℤ R
      (PowerSeries.mk fun i => (coeffCoeffAbsDef μ f z k (i + 1)).coeff (k + i))
    have hy : ∀ (i : ℕ), ∀ m < k + i, (y - coeffCoeffAbsDef μ f z k i).coeff m = 0 := by
      intro i m hm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
      split_ifs with h
      · rw [coeff_eq_zero_lem_292 μ f z (by omega), sub_zero]
      · rw [PowerSeries.coeff_mk]
        have ht' : ((m - k).natAbs : ℤ) = m - k := Int.natAbs_of_nonneg (by omega)
        have ht : k + ((m - k).natAbs : ℤ) = m := by omega
        rw [ht]
        rcases le_total ((m - k).natAbs + 1) i with h' | h'
        · rw [coeff_eq_lem_810 μ f z h' (by rw [Nat.cast_add, ht']; omega), sub_self]
        · rw [coeff_eq_lem_810 μ f z h' hm, sub_self]
    refine ⟨y, ?_⟩
    ext m
    have hmi : m < k + (((m - k).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
    have e1 := coeff_eq_zero_lem_18 f hf hz _ m hmi
    have e2 := (hf _ _ (hy _)).1 m hmi
    rw [map_sub, HahnSeries.coeff_sub] at e2
    rw [HahnSeries.coeff_sub] at e1
    linear_combination e2 - e1

private theorem core_arithmetic_eq_lem_24078 {Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩}
    (h : Φ (single 1 1) = Ψ (single 1 1)) (n : ℤ) (c : R) : Φ (single n c) = Ψ (single n c) := by
  have e : single (-1 : ℤ) (1 : R) * single 1 1 = 1 := by simp [HahnSeries.single_mul_single]
  have a : Φ (single (-1) 1) * Φ (single 1 1) = 1 := by rw [← map_mul, e, map_one Φ]
  have b : Ψ (single (-1) 1) * Ψ (single 1 1) = 1 := by rw [← map_mul, e, map_one Ψ]
  have hinv : Φ (single (-1) 1) = Ψ (single (-1) 1) :=
    calc Φ (single (-1) 1) = Φ (single (-1) 1) * (Ψ (single (-1) 1) * Ψ (single 1 1)) := by
          rw [b, mul_one]
      _ = (Φ (single (-1) 1) * Φ (single 1 1)) * Ψ (single (-1) 1) := by
          rw [h, mul_comm (Ψ (single (-1) 1)), mul_assoc]
      _ = Ψ (single (-1) 1) := by rw [a, one_mul]
  have matrix_linear_le_lem_796 : ∀ n : ℤ, Φ (single n 1) = Ψ (single n 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hk : single ((k : ℤ) + 1) (1 : R) = single (k : ℤ) 1 * single 1 1 := by
        simp [HahnSeries.single_mul_single]
      rw [hk, map_mul, map_mul, ih, h]
    | pred k ih =>
      have hk : single (-(k : ℤ) - 1) (1 : R) = single (-(k : ℤ)) 1 * single (-1) 1 := by
        rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]
      rw [hk, map_mul, map_mul, ih, hinv]
  have hc : single n c = algebraMap R R⸨X⸩ c * single n 1 := by
    rw [matrix_linear_le_lem_1900, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hc, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, matrix_linear_le_lem_796]

private theorem core_arithmetic_eq_lem_25268 {μ : Rˣ} (Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hΦ : IsCoeffEqZeroPred μ Φ) (hΨ : IsCoeffEqZeroPred μ Ψ) (h : Φ (single 1 1) = Ψ (single 1 1)) :
    Φ = Ψ := by
  refine AlgHom.ext fun y => ?_
  ext m
  set p : R⸨X⸩ := ∑ j ∈ Finset.Ico y.order (m + 1), single j (y.coeff j) with h_step_hyp_13888
  have hp : Φ p = Ψ p := by
    simp only [h_step_hyp_13888, map_sum]
    exact Finset.sum_congr rfl fun j _ => core_arithmetic_eq_lem_24078 h j _
  have hr : ∀ i < m + 1, (y - p).coeff i = 0 := by
    intro i hi
    rw [HahnSeries.coeff_sub, h_step_hyp_13888, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases hki : y.order ≤ i
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.2 ⟨hki, hi⟩)
        (fun j _ hj => by simp [Ne.symm hj])]
      simp
    · rw [Finset.sum_eq_zero (fun j hj => by
        have := (Finset.mem_Ico.1 hj).1
        simp [show i ≠ j by omega]), sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hsplit : y = p + (y - p) := by abel
  rw [hsplit, map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, hp,
    (hΦ _ _ hr).1 m (by omega), (hΨ _ _ hr).1 m (by omega)]

private def coreArithmeticDef_2024 : (R⸨X⸩)ˣ :=
  ⟨single 1 1, single (-1) 1, by simp [HahnSeries.single_mul_single],
    by simp [HahnSeries.single_mul_single]⟩

private theorem coeff_abs_lt_lem_2 (n : ℤ) : ((coreArithmeticDef_2024 ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) = single n 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    simp [coreArithmeticDef_2024, HahnSeries.single_mul_single]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    simp [coreArithmeticDef_2024, HahnSeries.single_mul_single, sub_eq_add_neg]

private theorem coeff_lt_lem_20 (n m : ℤ) (w : PowerSeries R) :
    (single n 1 * HahnSeries.ofPowerSeries ℤ R w).coeff m =
      if m < n then 0 else PowerSeries.coeff (m - n).natAbs w := by
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  simp only [sub_neg]

private theorem core_arithmetic_eq_of_coeff_lem_2 (μ : Rˣ) (u : R⸨X⸩) (h1 : u.coeff 1 = μ)
    (h0 : ∀ n < 1, u.coeff n = 0) :
    ∃ Φ : R⸨X⸩ →ₐ[R] R⸨X⸩, IsCoeffEqZeroPred μ Φ ∧ Φ (single 1 1) = u := by
  set v : PowerSeries R := PowerSeries.mk fun k => u.coeff (1 + k) with core_arithmetic_eq_lem_15176
  have hu : u = single 1 1 * HahnSeries.ofPowerSeries ℤ R v := coeff_eq_lem_958 h0
  have abs_sum_le_lem_246 : PowerSeries.constantCoeff v = μ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, core_arithmetic_eq_lem_15176, PowerSeries.coeff_mk]
    simpa using h1
  have hvu : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.2 (abs_sum_le_lem_246 ▸ μ.isUnit)
  set a : PowerSeries R := PowerSeries.X * v with h_step_hyp_44200
  have ha0 : PowerSeries.constantCoeff a = 0 := by simp [h_step_hyp_44200]
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  let g : PowerSeries R →+* R⸨X⸩ := (HahnSeries.ofPowerSeries ℤ R).comp
    (PowerSeries.substAlgHom (R := R) (S := R) ha : PowerSeries R →ₐ[R] PowerSeries R).toRingHom
  have hg : ∀ f, g f = HahnSeries.ofPowerSeries ℤ R (PowerSeries.subst a f) := fun f => by
    simp [g, PowerSeries.coe_substAlgHom]
  have h_le_hyp_11190 : g PowerSeries.X = u := by
    rw [hg, PowerSeries.subst_X ha, h_step_hyp_44200, map_mul, HahnSeries.ofPowerSeries_X, ← hu]
  have hunit : IsUnit u := by
    rw [hu]
    exact coreArithmeticDef_2024.isUnit.mul (hvu.map _)
  have hgu : ∀ y : Submonoid.powers (PowerSeries.X : PowerSeries R), IsUnit (g y) := by
    rintro ⟨_, k, rfl⟩
    simpa [map_pow, h_le_hyp_11190] using hunit.pow k
  let h_step_hyp_7118 : R⸨X⸩ →+* R⸨X⸩ := IsLocalization.lift (M := Submonoid.powers PowerSeries.X) hgu
  have h_eq_hyp_8904 : ∀ f, h_step_hyp_7118 (HahnSeries.ofPowerSeries ℤ R f) = g f := fun f =>
    IsLocalization.lift_eq (M := Submonoid.powers PowerSeries.X) (S := R⸨X⸩) hgu f
  let Φ : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
    { h_step_hyp_7118 with
      commutes' := fun r => by
        have hC : algebraMap R R⸨X⸩ r = HahnSeries.ofPowerSeries ℤ R (PowerSeries.C r) := by
          rw [matrix_linear_le_lem_1900, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
        change h_step_hyp_7118 (algebraMap R R⸨X⸩ r) = algebraMap R R⸨X⸩ r
        rw [hC, h_eq_hyp_8904, hg, PowerSeries.subst_C]
        rfl }
  have hΦ : ∀ f, Φ (HahnSeries.ofPowerSeries ℤ R f) = g f := h_eq_hyp_8904
  have h_step_hyp_51318 : Φ (single 1 1) = u := by rw [← HahnSeries.ofPowerSeries_X, hΦ, h_le_hyp_11190]
  set V : (PowerSeries R)ˣ := hvu.unit
  have h_step_hyp_666 : Units.map (Φ : R⸨X⸩ →* R⸨X⸩) coreArithmeticDef_2024 =
      coreArithmeticDef_2024 * Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* R⸨X⸩) V := by
    ext
    simp [coreArithmeticDef_2024, V, h_step_hyp_51318, ← hu]
  have h_step_hyp_56906 : ∀ n : ℤ, Φ (single n 1) =
      single n 1 * HahnSeries.ofPowerSeries ℤ R ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) := by
    intro n
    have := congrArg Units.val (congrArg (· ^ n) h_step_hyp_666)
    simp only [← map_zpow, mul_zpow, Units.val_mul, Units.coe_map, coeff_abs_lt_lem_2] at this
    simpa using this
  have hV : ∀ n : ℤ, PowerSeries.constantCoeff ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) =
      ((μ ^ n : Rˣ) : R) := by
    intro n
    have mvpoly_poly_coeff_eq_lem_106 : Units.map ((PowerSeries.constantCoeff (R := R) : PowerSeries R →+* R) : PowerSeries R →* R) V = μ := by
      ext
      simp [V, abs_sum_le_lem_246]
    have := congrArg Units.val (congrArg (· ^ n) mvpoly_poly_coeff_eq_lem_106)
    simpa [← map_zpow] using this
  refine ⟨Φ, fun n y hy => ?_, h_step_hyp_51318⟩
  set f : PowerSeries R := PowerSeries.mk fun k => y.coeff (n + k)
  have hy' : y = single n 1 * HahnSeries.ofPowerSeries ℤ R f := coeff_eq_lem_958 hy
  have h_step_hyp_26326 : Φ y = single n 1 * HahnSeries.ofPowerSeries ℤ R
      (((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.subst a f) := by
    rw [hy', map_mul, h_step_hyp_56906, hΦ, hg, map_mul, mul_assoc]
  have hc : PowerSeries.constantCoeff (PowerSeries.subst a f) = y.coeff n := by
    have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha0 f
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [show PowerSeries.constantCoeff (PowerSeries.subst a f) =
      MvPowerSeries.constantCoeff (PowerSeries.subst a f) from rfl, this,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [h_step_hyp_26326, coeff_lt_lem_20]
    simp [hm]
  · rw [h_step_hyp_26326, coeff_lt_lem_20]
    simp only [lt_self_iff_false, ↓reduceIte, sub_self, Int.natAbs_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hV, hc]

theorem core_arithmetic_eq_lem_19634 : CoeffStruct22 := by
  intro R _ μ u h1 h0
  obtain ⟨Φ, hΦ, hX⟩ := core_arithmetic_eq_of_coeff_lem_2 μ u h1 h0
  have hb := bij_prop_lem_16 Φ.toRingHom.toAddMonoidHom hΦ
  refine ⟨AlgEquiv.ofBijective Φ hb, ⟨hΦ, hX⟩, ?_⟩
  rintro Ψ ⟨hΨ, h_step_hyp_36062⟩
  have := core_arithmetic_eq_lem_25268 (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) Φ hΨ hΦ (by simpa [hX] using h_step_hyp_36062)
  refine AlgEquiv.ext fun y => ?_
  simpa using congrArg (fun F : R⸨X⸩ →ₐ[R] R⸨X⸩ => F y) this

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
