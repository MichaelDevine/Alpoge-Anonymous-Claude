module
public import Proofs.NumberField.NumberFieldMatrixRingHom8

@[expose] public section

namespace AuxNs3019.NumberFieldPowerSeriesNs

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open AuxNs3019
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

lemma eq_of_matrix_zmod_lem_83 {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a b : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : aux_sym_9481 ρ a (aux_sym_9481 ρ b φ) = aux_sym_9481 ρ (a * b) φ := by
  funext x
  simp only [aux_sym_9481, map_mul, Matrix.mul_apply]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

lemma eq_of_zmod_complex_lem_10 {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (d : ℂ) (x : Fin 3 → ZMod p) :
    aux_sym_9481 ρ a (fun y => φ y * d) x = aux_sym_9481 ρ a φ x * d := by
  simp only [aux_sym_9481, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma eq_of_complex_lem_722 (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) (N : ℕ) :
    (f ^ N) ∣[(N : ℤ) * k] γ = (f ∣[k] γ) ^ N := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (_ ^ (-k)), ← _root_.zpow_mul]
  congr 2
  ring

lemma complex_analytic_eq_lem_15 (N : ℕ) (F : ℍ → ℂ) (hF : AnalyticAt ℂ (cuspFunction N F) 0) :
    ∀ n : ℕ, AnalyticAt ℂ (cuspFunction N (F ^ (n + 1))) 0 ∧
      qExpansion N (F ^ (n + 1)) = qExpansion N F ^ (n + 1)
  | 0 => by simpa using hF
  | n + 1 => by
    obtain ⟨h1, h2⟩ := complex_analytic_eq_lem_15 N F hF n
    refine ⟨?_, ?_⟩
    · rw [pow_succ, cuspFunction_mul h1.continuousAt hF.continuousAt]
      exact h1.mul hF
    · rw [pow_succ, qExpansion_mul h1 hF, h2, ← pow_succ]

lemma complex_analytic_lem_3 {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f + g)) 0 := by
  rw [cuspFunction_add hf.continuousAt hg.continuousAt]
  exact hf.add hg

lemma complex_analytic_lem_52 {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f * g)) 0 := by
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

lemma complex_analytic_lem_85 {N : ℝ} {f : ℍ → ℂ} (a : ℂ)
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) : AnalyticAt ℂ (cuspFunction N (a • f)) 0 := by
  rw [cuspFunction_smul hf.continuousAt]
  exact analyticAt_const.smul hf

lemma power_series_eq_of_complex_lem_3 (c : ℕ → ℂ) (r : ℕ) (hc : ∀ m < r, c m = 0) :
    PowerSeries.mk c = PowerSeries.X ^ r * PowerSeries.mk fun m => c (m + r) := by
  ext i
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs with h
  · simp [Nat.sub_add_cancel h]
  · exact hc i (by omega)

lemma power_series_coeff_eq_zero_of_complex_lem_3 (c : ℕ → ℂ) (r N : ℕ) (hc : ∀ m < r, c m = 0) :
    (PowerSeries.mk c ^ N).coeff (N * r) = c r ^ N ∧
      ∀ i < N * r, (PowerSeries.mk c ^ N).coeff i = 0 := by
  rw [power_series_eq_of_complex_lem_3 c r hc, mul_pow, ← pow_mul]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [mul_comm r N, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    simp
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by rw [Nat.mul_comm]; exact not_le.mpr hi)]

lemma aux_iff_lem_36 (R : Subring ℂ) (P : PowerSeries ℂ) :
    P ∈ (PowerSeries.map R.subtype).range ↔ ∀ m, P.coeff m ∈ R := by
  constructor
  · rintro ⟨Q, rfl⟩ m
    rw [PowerSeries.coeff_map]
    exact Subtype.property _
  · intro hP
    refine ⟨PowerSeries.mk fun m => (⟨P.coeff m, hP m⟩ : R), ?_⟩
    ext m
    simp

def subringDef_21 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (aux_sym_6589 : IsNonarchimedean v) :
    Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (aux_sym_6589 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma aux_eq_lem_12118 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) {z : L}
    {M : ℕ} (hM : M ≠ 0) (hz : z ^ M = 1) : v z = 1 := by
  have h := congrArg v hz
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (v.nonneg z) hM).mp h

lemma aux_eq_lem_1552 {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (aux_sym_6589 : IsNonarchimedean v) {a b : L} (h : v b < v a) : v (a - b) = v a := by
  apply le_antisymm
  · calc v (a - b) = v (a + -b) := by rw [sub_eq_add_neg]
      _ ≤ max (v a) (v (-b)) := aux_sym_6589 _ _
      _ = v a := by rw [map_neg_eq_map]; exact max_eq_left h.le
  · by_contra hlt
    push Not at hlt
    have := aux_sym_6589 (a - b) b
    rw [sub_add_cancel] at this
    exact absurd this (not_le.mpr (max_lt hlt h))

lemma eq_zero_of_matrix_zmod_lem_8 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (u w : Fin 2 → ZMod p) (c : ZMod p) (hc : c ≠ 0)
    (hu : u ≠ 0) (hw : w ≠ 0) (h_step_25400 : u ᵥ* M = c • u) (h_step_43837 : w ᵥ* M = -c • w) :
    ¬ (u 0 = 0 ∧ w 0 = 0) ∧ (M 1 0 = 0 → u 0 = 0 ∨ w 0 = 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h_step_53852 : c + c ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hc
  have hu0 := congrFun h_step_25400 0
  have hu1 := congrFun h_step_25400 1
  have hw0 := congrFun h_step_43837 0
  have hw1 := congrFun h_step_43837 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hu0 hu1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hw0 hw1
  refine ⟨fun ⟨ha, hb⟩ => ?_, fun h_step_42554 => ?_⟩
  · have h_step_46587 : u 1 ≠ 0 := fun h => hu (funext fun i => by fin_cases i <;> simp [ha, h])
    have h_step_6783 : w 1 ≠ 0 := fun h => hw (funext fun i => by fin_cases i <;> simp [hb, h])
    rw [ha, zero_mul, zero_add] at hu1
    rw [hb, zero_mul, zero_add] at hw1
    have e1 := mul_left_cancel₀ h_step_46587 (hu1.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ h_step_6783 (hw1.trans (mul_comm _ _))
    exact h_step_53852 (by linear_combination e2 - e1)
  · by_contra aux_sym_8036
    push Not at aux_sym_8036
    rw [h_step_42554, mul_zero, add_zero] at hu0 hw0
    have e1 := mul_left_cancel₀ aux_sym_8036.1 (hu0.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ aux_sym_8036.2 (hw0.trans (mul_comm _ _))
    exact h_step_53852 (by linear_combination e2 - e1)

lemma power_series_complex_eq_lem_6 (V : PowerSeries ℤ) (E : PowerSeries ℂ) :
    (PowerSeries.map (Int.castRingHom ℂ) V * E).coeff 0 = (V.coeff 0 : ℂ) * E.coeff 0 := by
  simp [PowerSeries.coeff_mul]

lemma aux_lem_23714 (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  apply Nat.dvd_of_mod_eq_zero
  have h := Nat.mod_lt d (by norm_num : 12 > 0)
  interval_cases hd : d % 12 <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hd]

lemma aux_lem_12249 (m : ℕ) : 12 ∣ 5 * σ 3 m + 7 * σ 5 m := by
  simp only [ArithmeticFunction.sigma_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ => aux_lem_23714 d

noncomputable def powerSeriesDef_24 (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (σ k m : ℤ)

noncomputable def powerSeriesDef_19 : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (((5 * σ 3 m + 7 * σ 5 m) / 12 : ℕ) : ℤ)

lemma aux_eq_lem_8415 :
    12 * powerSeriesDef_19 = 5 * powerSeriesDef_24 3 + 7 * powerSeriesDef_24 5 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [powerSeriesDef_19, powerSeriesDef_24]
  · simp only [powerSeriesDef_19, powerSeriesDef_24, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_mk, map_add, hm, ite_false]
    have := Nat.mul_div_cancel' (aux_lem_12249 m)
    exact_mod_cast this

lemma power_series_complex_lem : qExpansion 1 ModularForm.E₄ =
    PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * powerSeriesDef_24 3) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [powerSeriesDef_24, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [powerSeriesDef_24, hm, map_ofNat, show bernoulli 4 = -1 / 30 by decide +kernel]
    norm_num

lemma power_series_complex_lem_6 : qExpansion 1 ModularForm.E₆ =
    PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * powerSeriesDef_24 5) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [powerSeriesDef_24, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [powerSeriesDef_24, hm, map_ofNat, show bernoulli 6 = 1 / 42 by decide +kernel]
    norm_num

noncomputable def aux_sym_4797 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
    ModularForm.mcast (by decide) (ModularForm.E₆.pow 2)

lemma complex_lem_15 : qExpansion 1 ModularForm.discriminant =
    (1728 : ℂ)⁻¹ • (qExpansion 1 ModularForm.E₄ ^ 3 - qExpansion 1 ModularForm.E₆ ^ 2) := by
  have h_step_55675 : (ModularForm.discriminant : ℍ → ℂ) = ⇑((1728 : ℂ)⁻¹ • aux_sym_4797) := by
    funext τ
    simp only [aux_sym_4797, FunLike.coe_smul, _root_.sub_apply, Pi.smul_apply,
      ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply, smul_eq_mul,
      ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [h_step_55675, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [aux_sym_4797, FunLike.coe_sub, ModularForm.coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

lemma power_series_complex_eq_lem_7 : ∃ D : PowerSeries ℤ,
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X * D) ∧
        PowerSeries.constantCoeff D = 1 := by
  set aux_sym_9301 := powerSeriesDef_24 3
  set aux_sym_7618 := powerSeriesDef_24 5
  set D : PowerSeries ℤ := powerSeriesDef_19 + 100 * aux_sym_9301 ^ 2 + 8000 * aux_sym_9301 ^ 3 - 147 * aux_sym_7618 ^ 2
  have hD : (1 + 240 * aux_sym_9301) ^ 3 - (1 - 504 * aux_sym_7618) ^ 2 = 1728 * D := by
    simp only [D]
    linear_combination (-144) * aux_eq_lem_8415
  have hq : qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) D := by
    rw [complex_lem_15, power_series_complex_lem, power_series_complex_lem_6, ← map_pow, ← map_pow,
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

lemma power_series_complex_eq_lem_4 : ∃ A : PowerSeries ℤ,
    qExpansion 1 ModularForm.E₄ = PowerSeries.map (Int.castRingHom ℂ) A ∧
      PowerSeries.constantCoeff A = 1 := by
  refine ⟨_, power_series_complex_lem, ?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [powerSeriesDef_24, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]

noncomputable def auxDef_14143 (r j : ℕ) :
    ModularForm 𝒮ℒ ((r : ℤ) * 12 + (j : ℤ) * 4) :=
  ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow r).mul (ModularForm.E₄.pow j)

lemma aux_lem_23639 (r j : ℕ) (τ : ℍ) : auxDef_14143 r j τ =
    ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j := by
  simp [auxDef_14143, ModularForm.coe_pow]

lemma power_series_complex_eq_lem_5 (r j : ℕ) : ∃ U : PowerSeries ℤ,
    qExpansion 1 (auxDef_14143 r j) =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U) ∧
      PowerSeries.constantCoeff U = 1 := by
  obtain ⟨D, hD, hD1⟩ := power_series_complex_eq_lem_7
  obtain ⟨A, hA, hA1⟩ := power_series_complex_eq_lem_4
  refine ⟨D ^ r * A ^ j, ?_, by simp [hD1, hA1]⟩
  rw [auxDef_14143, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [show qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
    qExpansion 1 ModularForm.discriminant from rfl, hD, hA]
  simp only [map_mul, map_pow]
  ring

lemma aux_eq_lem_3135 (p : ℕ) (hp : 1 ≤ p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = Function.Periodic.qParam 1 τ := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  push_cast
  field_simp

lemma power_series_complex_eq_lem_3 (aux_sym_9179 : powerSeriesComplexAnalyticDef) (p : ℕ) (hp : 1 ≤ p) {k : ℤ}
    (f : ModularForm 𝒮ℒ k) : ∃ g : ModularForm (Gamma p) k, ⇑g = ⇑f ∧ ∀ γ : SL(2, ℤ),
      AnalyticAt ℂ (cuspFunction p (⇑g ∣[k] γ)) 0 ∧ qExpansion p (⇑g ∣[k] γ) =
        PowerSeries.mk fun m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0 := by
  refine aux_sym_9179 p k (fun _ => ⇑f)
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
      rw [pow_mul, aux_eq_lem_3135 p hp]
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

lemma power_series_complex_eq_lem_12 (p r : ℕ) (hp : 1 ≤ p) (U : PowerSeries ℤ)
    (hU : PowerSeries.constantCoeff U = 1) : ∃ V : PowerSeries ℤ,
      (PowerSeries.mk fun m => if p ∣ m then
        (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U)).coeff (m / p) else 0) =
        PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) ∧
      PowerSeries.constantCoeff V = 1 := by
  refine ⟨PowerSeries.mk fun m => if p ∣ m then U.coeff (m / p) else 0, ?_, ?_⟩
  · ext m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_X_pow_mul']
    by_cases aux_sym_6094 : p ∣ m
    · obtain ⟨u, rfl⟩ := aux_sym_6094
      have hpu : p * u / p = u := Nat.mul_div_cancel_left _ (by omega)
      by_cases h_step_36076 : r ≤ u
      · have h1 : p * r ≤ p * u := Nat.mul_le_mul_left p h_step_36076
        have h2 : p * u - p * r = p * (u - r) := (Nat.mul_sub p u r).symm
        simp [hpu, h_step_36076, h1, h2, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      · have h1 : ¬ p * r ≤ p * u := fun h => h_step_36076 (Nat.le_of_mul_le_mul_left h (by omega))
        simp [hpu, h_step_36076, h1]
    · have hnd : ∀ h : p * r ≤ m, ¬ p ∣ m - p * r := fun h hd => aux_sym_6094 (by
        have := Nat.dvd_add hd ⟨r, rfl⟩
        rwa [Nat.sub_add_cancel h] at this)
      by_cases h : p * r ≤ m
      · simp [aux_sym_6094, h, hnd h]
      · simp [aux_sym_6094, h]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [PowerSeries.coeff_mk, dvd_zero, ite_true, Nat.zero_div]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU]

lemma power_series_complex_eq_lem_10 (aux_sym_9179 : powerSeriesComplexAnalyticDef) (p r j : ℕ) (hp : 1 ≤ p) :
    ∃ (g : ModularForm (Gamma p) ((r : ℤ) * 12 + (j : ℤ) * 4)) (V : PowerSeries ℤ),
      (∀ τ, g τ = ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j) ∧
      PowerSeries.constantCoeff V = 1 ∧
      ∀ γ : SL(2, ℤ), AnalyticAt ℂ (cuspFunction p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ)) 0 ∧
        qExpansion p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ) =
          PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) := by
  obtain ⟨g, hg, hgq⟩ := power_series_complex_eq_lem_3 aux_sym_9179 p hp (auxDef_14143 r j)
  obtain ⟨U, hU, aux_sym_8118⟩ := power_series_complex_eq_lem_5 r j
  obtain ⟨V, hV, hV1⟩ := power_series_complex_eq_lem_12 p r hp U aux_sym_8118
  refine ⟨g, V, fun τ => by rw [hg, aux_lem_23639], hV1, fun γ => ⟨(hgq γ).1, ?_⟩⟩
  rw [(hgq γ).2, hU, hV]

end AuxNs3019.NumberFieldPowerSeriesNs
