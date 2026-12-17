import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.Polynomial.PolyPowerSeriesLaurent

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing WithZero
open scoped Classical LaurentSeries
open AuxNs2369.AuxNs1846

namespace PowerSeriesLaurentNs4
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : aux_sym_360 K L} {u : L}

theorem aux_le_lem_94 {z : L} (h : x.1 z < 1) : x.1 z ≤ exp (-1) := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  · have := (x.aux_lem_281 z0).2 h
    rw [x.aux_eq_lem_12141 z0, exp_le_exp]
    omega

theorem aux_sym_356 (h : x.aux_sym_61 u = 1) : u ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at h

theorem aux_eq_lem_201 (h : x.aux_sym_61 u = 1) (n : ℤ) : x.1 (u ^ n) = exp (-n) := by
  rw [x.aux_eq_lem_12141 (zpow_ne_zero n (aux_sym_356 h)), x.aux_eq_lem_11419, h, mul_one]

theorem aux_lem_517 (h : x.aux_sym_61 u = 1) {z : L} (z0 : z ≠ 0) : x.1 (z / u ^ x.aux_sym_61 z) = 1 := by
  rw [map_div₀, aux_eq_lem_201 h, x.aux_eq_lem_12141 z0, div_self exp_ne_zero]

theorem laurent_eq_of_alg_hom_lem {J : L →ₐ[K] K⸨X⸩} (h : J u = HahnSeries.single 1 1) (n : ℤ) :
    J (u ^ n) = HahnSeries.single n 1 := by
  rw [map_zpow₀, h, ← RatFunc.single_zpow]

theorem aux_sym_6556 (h : x.aux_sym_61 u = 1) {J : L →ₐ[K] K⸨X⸩} (e : J u = HahnSeries.single 1 1)
    (r : ∀ z, x.1 z ≤ 1 → 0 ≤ (J z).order) : AuxNs562 x u J := ⟨e, fun z => by
  rcases eq_or_ne z 0 with rfl | z0
  · simp [aux_sym_360.aux_sym_61]
  have p0 := zpow_ne_zero (x.aux_sym_61 z) (aux_sym_356 h)
  have aux_sym_6643 : J (z / u ^ x.aux_sym_61 z) ≠ 0 := (map_ne_zero J).2 (div_ne_zero z0 p0)
  have h1 := r _ (aux_lem_517 h z0).le
  have h2 := r (z / u ^ x.aux_sym_61 z)⁻¹ (by rw [map_inv₀, aux_lem_517 h z0, inv_one])
  have h3 := eq_zero_of_laurent_lem_2 _ aux_sym_6643
  have h4 := HahnSeries.order_mul aux_sym_6643 ((map_ne_zero J).2 p0)
  rw [← map_mul, div_mul_cancel₀ _ p0, laurent_eq_of_alg_hom_lem e, HahnSeries.order_single one_ne_zero] at h4
  rw [map_inv₀] at h2
  omega⟩

theorem aux_exists_lem_385 [IsAlgClosed K] [aux_sym_6047 K L] (h : x.aux_sym_61 u = 1) : ∃ J, AuxNs562 x u J := by
  have u0 := aux_sym_356 h
  have hu : x.1 u = exp (-1) := by rw [x.aux_eq_lem_12141 u0, h]
  have hu1 : x.1 u < 1 := (x.aux_lem_281 u0).1 (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ValuationSubring L, ∀ z, z ∈ P ↔ x.1 z ≤ 1 := ⟨x.1.valuationSubring, fun _ => Iff.rfl⟩
  let ι : K →+* P := (algebraMap K L).codRestrict P fun a => (hP _).2 (alg_hom_le_lem_19 x a)
  let ϖ : P := ⟨u, (hP _).2 hu1.le⟩
  have h_step_47700 : ϖ ≠ 0 := fun e => u0 (congrArg Subtype.val e)
  have hϖ : ¬IsUnit ϖ := fun e => by
    have := (hP _).1 (aux_mem_lem_2486 e)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at this
    exact hu1.not_ge this
  have hd : ∀ z : P, ∃ c : K, ϖ ∣ z - ι c := fun z => by
    refine ⟨x.ev z, ⟨(z - algebraMap K L (x.ev z)) / u, (hP _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_div₀, hu]
      exact div_le_one_of_le₀ (aux_le_lem_94 (x.aux_lem_12156 ((hP _).1 z.2))) zero_le
    · exact (mul_div_cancel₀ _ u0).symm
  let aux_sym_1634 := J ι ϖ hd hϖ h_step_47700
  have h_step_14405 : aux_sym_1634 ϖ = PowerSeries.X := power_series_eq_lem_7 ι ϖ hd hϖ h_step_47700
  have h_step_21458 : ∀ c, aux_sym_1634 (ι c) = PowerSeries.C c := power_series_eq_lem_21 ι ϖ hd hϖ h_step_47700
  have hinj : Function.Injective aux_sym_1634 := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra aux_sym_8036
    have z0 : (z : L) ≠ 0 := fun e => aux_sym_8036 (Subtype.ext e)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((x.aux_lem_29087 z).2 ((hP _).1 z.2))
    have hw := aux_lem_517 h z0
    rw [hn, zpow_natCast] at hw
    have e : ϖ ^ n = z * ⟨(z / u ^ n)⁻¹, (hP _).2 (by rw [map_inv₀, hw, inv_one])⟩ := Subtype.ext (by
      change u ^ n = z * (z / u ^ n)⁻¹
      rw [inv_div, mul_div_cancel₀ _ z0])
    have := congrArg aux_sym_1634 e
    rw [map_mul, hz, zero_mul, map_pow, h_step_14405] at this
    exact pow_ne_zero n PowerSeries.X_ne_zero this
  let g : P →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp aux_sym_1634
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let aux_sym_10170 : L →+* K⸨X⸩ := IsFractionRing.lift hg
  have h_step_39101 : ∀ z : P, aux_sym_10170 (z : L) = g z := fun z => IsFractionRing.lift_algebraMap hg z
  refine ⟨{ aux_sym_10170 with commutes' := fun c => ?_ }, aux_sym_6556 h ?_ fun z hz => ?_⟩
  · change aux_sym_10170 ((ι c : P) : L) = _
    rw [h_step_39101, RingHom.comp_apply, h_step_21458, HahnSeries.ofPowerSeries_C, laurent_alg_hom_eq_lem_18]
  · change aux_sym_10170 (ϖ : L) = _
    rw [h_step_39101, RingHom.comp_apply, h_step_14405, HahnSeries.ofPowerSeries_X]
  · change 0 ≤ (aux_sym_10170 ((⟨z, (hP _).2 hz⟩ : P) : L)).order
    rw [h_step_39101, RingHom.comp_apply]
    exact aux_le_lem_9660 _

variable {J : L →ₐ[K] K⸨X⸩}

theorem aux_lem_198 (h : AuxNs562 x u J) : x.aux_sym_61 u = 1 := by rw [← h.2, h.1, HahnSeries.order_single one_ne_zero]

theorem aux_lem_351 (h : AuxNs562 x u J) (z : L) (n : ℤ) : x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0 := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  rw [← HahnSeries.le_order_iff_forall ((map_ne_zero J).2 z0), h.2, x.aux_eq_lem_12141 z0, exp_le_exp, neg_le]

theorem shift (h : AuxNs562 x u J) (z : L) (n l : ℤ) : (J (z * u ^ n)).coeff (l + n) = (J z).coeff l := by
  rw [map_mul, laurent_eq_of_alg_hom_lem h.1, HahnSeries.coeff_mul_single_add, mul_one]

theorem lead [IsAlgClosed K] [aux_sym_6047 K L] (h : AuxNs562 x u J) (z : L) (n : ℤ) (hz : x.1 z ≤ exp n) :
    (J z).coeff (-n) = x.ev (z * u ^ n) := by
  have h1 : x.1 (z * u ^ n) ≤ 1 := by
    rw [map_mul, aux_eq_lem_201 (aux_lem_198 h), exp_neg]
    exact mul_inv_le_one_of_le₀ hz zero_le
  have h2 := (aux_lem_351 h _ _).1 (aux_le_lem_94 (x.aux_lem_12156 h1)) 0 (by omega)
  rw [map_sub, J.commutes, laurent_alg_hom_eq_lem_18, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at h2
  rw [← h2, ← shift h z n, neg_add_cancel]

end PowerSeriesLaurentNs4

open PowerSeriesLaurentNs4 in
theorem aux_lem_14672 (_h : AuxStruct162) : AuxNs4949.auxDef_39 := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨aux_exists_lem_385, fun ⟨_, h⟩ => aux_lem_198 h⟩, fun _ h z => ⟨aux_lem_351 h z, lead h z, shift h z⟩⟩

end aux_sym_5167.AuxNs99.AuxNs4949
