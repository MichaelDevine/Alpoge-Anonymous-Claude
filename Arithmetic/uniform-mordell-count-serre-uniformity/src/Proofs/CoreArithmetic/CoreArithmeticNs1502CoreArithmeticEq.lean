module
public import Proofs.AbelianHeights.CorollariesDiscrPrimeCoeff

@[expose] public section

namespace Corollaries.CoreArithmeticNs1502

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open Corollaries
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

lemma core_arithmetic_eq_of_matrix_prime_lem_20 {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a b : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : matrixZmodDef_28 ρ a (matrixZmodDef_28 ρ b φ) = matrixZmodDef_28 ρ (a * b) φ := by
  funext x
  simp only [matrixZmodDef_28, map_mul, Matrix.mul_apply]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

lemma core_arithmetic_eq_of_matrix_prime_lem_24 {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (d : ℂ) (x : Fin 3 → ZMod p) :
    matrixZmodDef_28 ρ a (fun y => φ y * d) x = matrixZmodDef_28 ρ a φ x * d := by
  simp only [matrixZmodDef_28, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma core_arithmetic_dvd_lem_110 (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) (N : ℕ) :
    (f ^ N) ∣[(N : ℤ) * k] γ = (f ∣[k] γ) ^ N := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (_ ^ (-k)), ← _root_.zpow_mul]
  congr 2
  ring

lemma abs_eq_lem_934 (N : ℕ) (F : ℍ → ℂ) (hF : AnalyticAt ℂ (cuspFunction N F) 0) :
    ∀ n : ℕ, AnalyticAt ℂ (cuspFunction N (F ^ (n + 1))) 0 ∧
      qExpansion N (F ^ (n + 1)) = qExpansion N F ^ (n + 1)
  | 0 => by simpa using hF
  | n + 1 => by
    obtain ⟨h1, h2⟩ := abs_eq_lem_934 N F hF n
    refine ⟨?_, ?_⟩
    · rw [pow_succ, cuspFunction_mul h1.continuousAt hF.continuousAt]
      exact h1.mul hF
    · rw [pow_succ, qExpansion_mul h1 hF, h2, ← pow_succ]

lemma core_arithmetic_prop_lem_78 {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f + g)) 0 := by
  rw [cuspFunction_add hf.continuousAt hg.continuousAt]
  exact hf.add hg

lemma core_arithmetic_prop_lem_1462 {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f * g)) 0 := by
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

lemma core_arithmetic_prop_lem_2312 {N : ℝ} {f : ℍ → ℂ} (a : ℂ)
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) : AnalyticAt ℂ (cuspFunction N (a • f)) 0 := by
  rw [cuspFunction_smul hf.continuousAt]
  exact analyticAt_const.smul hf

lemma core_arithmetic_eq_lem_19262 (c : ℕ → ℂ) (r : ℕ) (hc : ∀ m < r, c m = 0) :
    PowerSeries.mk c = PowerSeries.X ^ r * PowerSeries.mk fun m => c (m + r) := by
  ext i
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs with h
  · simp [Nat.sub_add_cancel h]
  · exact hc i (by omega)

lemma coeff_eq_zero_lem_312 (c : ℕ → ℂ) (r N : ℕ) (hc : ∀ m < r, c m = 0) :
    (PowerSeries.mk c ^ N).coeff (N * r) = c r ^ N ∧
      ∀ i < N * r, (PowerSeries.mk c ^ N).coeff i = 0 := by
  rw [core_arithmetic_eq_lem_19262 c r hc, mul_pow, ← pow_mul]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [mul_comm r N, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    simp
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by rw [Nat.mul_comm]; exact not_le.mpr hi)]

lemma witt_mem_lem (R : Subring ℂ) (P : PowerSeries ℂ) :
    P ∈ (PowerSeries.map R.subtype).range ↔ ∀ m, P.coeff m ∈ R := by
  constructor
  · rintro ⟨Q, rfl⟩ m
    rw [PowerSeries.coeff_map]
    exact Subtype.property _
  · intro hP
    refine ⟨PowerSeries.mk fun m => (⟨P.coeff m, hP m⟩ : R), ?_⟩
    ext m
    simp

def abelianHeightsDef_438 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) :
    Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (core_arithmetic_eq_lem_15176 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma core_arithmetic_eq_lem_18770 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) {z : L}
    {M : ℕ} (hM : M ≠ 0) (hz : z ^ M = 1) : v z = 1 := by
  have h := congrArg v hz
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (v.nonneg z) hM).mp h

lemma core_arithmetic_eq_lem_2208 {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {a b : L} (h : v b < v a) : v (a - b) = v a := by
  apply le_antisymm
  · calc v (a - b) = v (a + -b) := by rw [sub_eq_add_neg]
      _ ≤ max (v a) (v (-b)) := core_arithmetic_eq_lem_15176 _ _
      _ = v a := by rw [map_neg_eq_map]; exact max_eq_left h.le
  · by_contra hlt
    push Not at hlt
    have := core_arithmetic_eq_lem_15176 (a - b) b
    rw [sub_add_cancel] at this
    exact absurd this (not_le.mpr (max_lt hlt h))

lemma core_arithmetic_eq_zero_of_matrix_prime_lem {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (u w : Fin 2 → ZMod p) (c : ZMod p) (hc : c ≠ 0)
    (hu : u ≠ 0) (hw : w ≠ 0) (h_mem_hyp_1978 : u ᵥ* M = c • u) (h_mem_hyp_3364 : w ᵥ* M = -c • w) :
    ¬ (u 0 = 0 ∧ w 0 = 0) ∧ (M 1 0 = 0 → u 0 = 0 ∨ w 0 = 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h_step_hyp_60864 : c + c ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hc
  have hu0 := congrFun h_mem_hyp_1978 0
  have hu1 := congrFun h_mem_hyp_1978 1
  have hw0 := congrFun h_mem_hyp_3364 0
  have hw1 := congrFun h_mem_hyp_3364 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hu0 hu1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hw0 hw1
  refine ⟨fun ⟨ha, hb⟩ => ?_, fun h_step_hyp_48100 => ?_⟩
  · have h_lt_hyp_1928 : u 1 ≠ 0 := fun h => hu (funext fun i => by fin_cases i <;> simp [ha, h])
    have h_step_hyp_7718 : w 1 ≠ 0 := fun h => hw (funext fun i => by fin_cases i <;> simp [hb, h])
    rw [ha, zero_mul, zero_add] at hu1
    rw [hb, zero_mul, zero_add] at hw1
    have e1 := mul_left_cancel₀ h_lt_hyp_1928 (hu1.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ h_step_hyp_7718 (hw1.trans (mul_comm _ _))
    exact h_step_hyp_60864 (by linear_combination e2 - e1)
  · by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    rw [h_step_hyp_48100, mul_zero, add_zero] at hu0 hw0
    have e1 := mul_left_cancel₀ coeff_ne_zero_of_val_lem.1 (hu0.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ coeff_ne_zero_of_val_lem.2 (hw0.trans (mul_comm _ _))
    exact h_step_hyp_60864 (by linear_combination e2 - e1)

lemma coeff_eq_lem_570 (V : PowerSeries ℤ) (E : PowerSeries ℂ) :
    (PowerSeries.map (Int.castRingHom ℂ) V * E).coeff 0 = (V.coeff 0 : ℂ) * E.coeff 0 := by
  simp [PowerSeries.coeff_mul]

lemma core_arithmetic_dvd_lem_116 (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  apply Nat.dvd_of_mod_eq_zero
  have h := Nat.mod_lt d (by norm_num : 12 > 0)
  interval_cases hd : d % 12 <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hd]

lemma zmod_eq_zero_lem_32 (m : ℕ) : 12 ∣ 5 * σ 3 m + 7 * σ 5 m := by
  simp only [ArithmeticFunction.sigma_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ => core_arithmetic_dvd_lem_116 d

noncomputable def coreArithmeticDef_2362 (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (σ k m : ℤ)

noncomputable def coreArithmeticDef_1978 : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (((5 * σ 3 m + 7 * σ 5 m) / 12 : ℕ) : ℤ)

lemma core_arithmetic_eq_lem_13112 :
    12 * coreArithmeticDef_1978 = 5 * coreArithmeticDef_2362 3 + 7 * coreArithmeticDef_2362 5 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [coreArithmeticDef_1978, coreArithmeticDef_2362]
  · simp only [coreArithmeticDef_1978, coreArithmeticDef_2362, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_mk, map_add, hm, ite_false]
    have := Nat.mul_div_cancel' (zmod_eq_zero_lem_32 m)
    exact_mod_cast this

lemma core_arithmetic_eq_lem_1926 : qExpansion 1 ModularForm.E₄ =
    PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * coreArithmeticDef_2362 3) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [coreArithmeticDef_2362, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [coreArithmeticDef_2362, hm, map_ofNat, show bernoulli 4 = -1 / 30 by decide +kernel]
    norm_num

lemma core_arithmetic_eq_lem_16406 : qExpansion 1 ModularForm.E₆ =
    PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * coreArithmeticDef_2362 5) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [coreArithmeticDef_2362, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [coreArithmeticDef_2362, hm, map_ofNat, show bernoulli 6 = 1 / 42 by decide +kernel]
    norm_num

noncomputable def zetaLseriesDef_2 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
    ModularForm.mcast (by decide) (ModularForm.E₆.pow 2)

lemma discr_eq_lem_2 : qExpansion 1 ModularForm.discriminant =
    (1728 : ℂ)⁻¹ • (qExpansion 1 ModularForm.E₄ ^ 3 - qExpansion 1 ModularForm.E₆ ^ 2) := by
  have h_eq_hyp_9734 : (ModularForm.discriminant : ℍ → ℂ) = ⇑((1728 : ℂ)⁻¹ • zetaLseriesDef_2) := by
    funext τ
    simp only [zetaLseriesDef_2, FunLike.coe_smul, _root_.sub_apply, Pi.smul_apply,
      ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply, smul_eq_mul,
      ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [h_eq_hyp_9734, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [zetaLseriesDef_2, FunLike.coe_sub, ModularForm.coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

lemma discr_eq_lem_58 : ∃ D : PowerSeries ℤ,
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X * D) ∧
        PowerSeries.constantCoeff D = 1 := by
  set MatrixLinearNs2454 := coreArithmeticDef_2362 3
  set MatrixLinearNs1934 := coreArithmeticDef_2362 5
  set D : PowerSeries ℤ := coreArithmeticDef_1978 + 100 * MatrixLinearNs2454 ^ 2 + 8000 * MatrixLinearNs2454 ^ 3 - 147 * MatrixLinearNs1934 ^ 2
  have hD : (1 + 240 * MatrixLinearNs2454) ^ 3 - (1 - 504 * MatrixLinearNs1934) ^ 2 = 1728 * D := by
    simp only [D]
    linear_combination (-144) * core_arithmetic_eq_lem_13112
  have hq : qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) D := by
    rw [discr_eq_lem_2, core_arithmetic_eq_lem_1926, core_arithmetic_eq_lem_16406, ← map_pow, ← map_pow,
      ← map_sub, hD, map_mul, map_ofNat]
    ext m
    simp
  have h0 : PowerSeries.constantCoeff D = 0 := by
    have h := CuspFormClass.qExpansion_coeff_zero (F := CuspForm 𝒮ℒ 12) (f := CuspForm.discriminant)
      one_pos one_mem_strictPeriods_SL
    rw [CuspForm.coe_discriminant, hq, PowerSeries.coeff_map] at h
    simpa using h
  obtain ⟨D1, hD1⟩ := PowerSeries.X_dvd_iff.mpr h0
  refine ⟨D1, by rw [hq, hD1], ?_⟩
  have h1 := ModularForm.discriminant_qExpansion_coeff_one
  rw [hq, hD1, PowerSeries.coeff_map, PowerSeries.coeff_succ_X_mul] at h1
  simpa using h1

lemma core_arithmetic_eq_lem_11390 : ∃ A : PowerSeries ℤ,
    qExpansion 1 ModularForm.E₄ = PowerSeries.map (Int.castRingHom ℂ) A ∧
      PowerSeries.constantCoeff A = 1 := by
  refine ⟨_, core_arithmetic_eq_lem_1926, ?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [coreArithmeticDef_2362, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]

noncomputable def coreArithmeticDef_2926 (r j : ℕ) :
    ModularForm 𝒮ℒ ((r : ℤ) * 12 + (j : ℤ) * 4) :=
  ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow r).mul (ModularForm.E₄.pow j)

lemma discr_eq_lem_62 (r j : ℕ) (τ : ℍ) : coreArithmeticDef_2926 r j τ =
    ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j := by
  simp [coreArithmeticDef_2926, ModularForm.coe_pow]

lemma core_arithmetic_eq_lem_11860 (r j : ℕ) : ∃ U : PowerSeries ℤ,
    qExpansion 1 (coreArithmeticDef_2926 r j) =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U) ∧
      PowerSeries.constantCoeff U = 1 := by
  obtain ⟨D, hD, hD1⟩ := discr_eq_lem_58
  obtain ⟨A, hA, hA1⟩ := core_arithmetic_eq_lem_11390
  refine ⟨D ^ r * A ^ j, ?_, by simp [hD1, hA1]⟩
  rw [coreArithmeticDef_2926, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [show qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
    qExpansion 1 ModularForm.discriminant from rfl, hD, hA]
  simp only [map_mul, map_pow]
  ring

lemma core_arithmetic_eq_lem_4618 (p : ℕ) (hp : 1 ≤ p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = Function.Periodic.qParam 1 τ := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  push_cast
  field_simp

lemma coeff_dvd_lem_8 (formHeight : IsHasSumExistsPred) (p : ℕ) (hp : 1 ≤ p) {k : ℤ}
    (f : ModularForm 𝒮ℒ k) : ∃ g : ModularForm (Gamma p) k, ⇑g = ⇑f ∧ ∀ γ : SL(2, ℤ),
      AnalyticAt ℂ (cuspFunction p (⇑g ∣[k] γ)) 0 ∧ qExpansion p (⇑g ∣[k] γ) =
        PowerSeries.mk fun m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0 := by
  refine formHeight p k (fun _ => ⇑f)
    (fun _ m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0) hp ?_ ?_ ?_
  · intro _ τ
    have h1 := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ
    have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    rw [← hinj.hasSum_iff]
    · convert h1 using 1
      funext m
      simp only [Function.comp, Nat.dvd_mul_right, ite_true,
        Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      rw [pow_mul, core_arithmetic_eq_lem_4618 p hp]
    · intro m hm
      have : ¬ p ∣ m := by
        rintro ⟨d, rfl⟩
        exact hm ⟨d, rfl⟩
      simp [this]
  · intro _ δ
    exact SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ δ)
      (MonoidHom.mem_range.mpr ⟨δ, rfl⟩)
  · intro _ _
    rfl

lemma coeff_dvd_lem_20 (p r : ℕ) (hp : 1 ≤ p) (U : PowerSeries ℤ)
    (hU : PowerSeries.constantCoeff U = 1) : ∃ V : PowerSeries ℤ,
      (PowerSeries.mk fun m => if p ∣ m then
        (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U)).coeff (m / p) else 0) =
        PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) ∧
      PowerSeries.constantCoeff V = 1 := by
  refine ⟨PowerSeries.mk fun m => if p ∣ m then U.coeff (m / p) else 0, ?_, ?_⟩
  · ext m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_X_pow_mul']
    by_cases matrix_linear_eq_lem_7668 : p ∣ m
    · obtain ⟨u, rfl⟩ := matrix_linear_eq_lem_7668
      have hpu : p * u / p = u := Nat.mul_div_cancel_left _ (by omega)
      by_cases h_le_hyp_10134 : r ≤ u
      · have h1 : p * r ≤ p * u := Nat.mul_le_mul_left p h_le_hyp_10134
        have h2 : p * u - p * r = p * (u - r) := (Nat.mul_sub p u r).symm
        simp [hpu, h_le_hyp_10134, h1, h2, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      · have h1 : ¬ p * r ≤ p * u := fun h => h_le_hyp_10134 (Nat.le_of_mul_le_mul_left h (by omega))
        simp [hpu, h_le_hyp_10134, h1]
    · have hnd : ∀ h : p * r ≤ m, ¬ p ∣ m - p * r := fun h hd => matrix_linear_eq_lem_7668 (by
        have := Nat.dvd_add hd ⟨r, rfl⟩
        rwa [Nat.sub_add_cancel h] at this)
      by_cases h : p * r ≤ m
      · simp [matrix_linear_eq_lem_7668, h, hnd h]
      · simp [matrix_linear_eq_lem_7668, h]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [PowerSeries.coeff_mk, dvd_zero, ite_true, Nat.zero_div]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU]

lemma core_arithmetic_dvd_of_discr_lem (formHeight : IsHasSumExistsPred) (p r j : ℕ) (hp : 1 ≤ p) :
    ∃ (g : ModularForm (Gamma p) ((r : ℤ) * 12 + (j : ℤ) * 4)) (V : PowerSeries ℤ),
      (∀ τ, g τ = ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j) ∧
      PowerSeries.constantCoeff V = 1 ∧
      ∀ γ : SL(2, ℤ), AnalyticAt ℂ (cuspFunction p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ)) 0 ∧
        qExpansion p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ) =
          PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) := by
  obtain ⟨g, hg, hgq⟩ := coeff_dvd_lem_8 formHeight p hp (coreArithmeticDef_2926 r j)
  obtain ⟨U, hU, val_fld_4958⟩ := core_arithmetic_eq_lem_11860 r j
  obtain ⟨V, hV, hV1⟩ := coeff_dvd_lem_20 p r hp U val_fld_4958
  refine ⟨g, V, fun τ => by rw [hg, discr_eq_lem_62], hV1, fun γ => ⟨(hgq γ).1, ?_⟩⟩
  rw [(hgq γ).2, hU, hV]

end Corollaries.CoreArithmeticNs1502
