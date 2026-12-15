import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.CoreArithmetic.SmoothCurveDigitsCombinatoricsGraphIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing WithZero
open scoped Classical LaurentSeries
open SmoothCurve.CoreArithmeticDigitsNs

namespace CoreArithmeticNs828
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : CoreArithmeticNs226 K L} {u : L}

theorem polynomial_rings_le_of_irred_val_lem {z : L} (h : x.1 z < 1) : x.1 z ≤ exp (-1) := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  · have := (x.val_lt_lem_2 z0).2 h
    rw [x.sum_eq_zero_lem_206 z0, exp_le_exp]
    omega

theorem matrix_linear_ne_zero_lem_18 (h : x.nat_deg_exists_lem u = 1) : u ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at h

theorem val_lt_lem_6 (h : x.nat_deg_exists_lem u = 1) (n : ℤ) : x.1 (u ^ n) = exp (-n) := by
  rw [x.sum_eq_zero_lem_206 (zpow_ne_zero n (matrix_linear_ne_zero_lem_18 h)), x.artin_galois_eq_zero_lem_668, h, mul_one]

theorem polynomial_rings_mem_lem_6 (h : x.nat_deg_exists_lem u = 1) {z : L} (z0 : z ≠ 0) : x.1 (z / u ^ x.nat_deg_exists_lem z) = 1 := by
  rw [map_div₀, val_lt_lem_6 h, x.sum_eq_zero_lem_206 z0, div_self exp_ne_zero]

theorem core_arithmetic_eq_lem_150 {J : L →ₐ[K] K⸨X⸩} (h : J u = HahnSeries.single 1 1) (n : ℤ) :
    J (u ^ n) = HahnSeries.single n 1 := by
  rw [map_zpow₀, h, ← RatFunc.single_zpow]

theorem core_arithmetic_prop_lem_2326 (h : x.nat_deg_exists_lem u = 1) {J : L →ₐ[K] K⸨X⸩} (e : J u = HahnSeries.single 1 1)
    (r : ∀ z, x.1 z ≤ 1 → 0 ≤ (J z).order) : ArtinGaloisNs134 x u J := ⟨e, fun z => by
  rcases eq_or_ne z 0 with rfl | z0
  · simp [CoreArithmeticNs226.nat_deg_exists_lem]
  have p0 := zpow_ne_zero (x.nat_deg_exists_lem z) (matrix_linear_ne_zero_lem_18 h)
  have polynomial_rings_lt_lem_158 : J (z / u ^ x.nat_deg_exists_lem z) ≠ 0 := (map_ne_zero J).2 (div_ne_zero z0 p0)
  have h1 := r _ (polynomial_rings_mem_lem_6 h z0).le
  have h2 := r (z / u ^ x.nat_deg_exists_lem z)⁻¹ (by rw [map_inv₀, polynomial_rings_mem_lem_6 h z0, inv_one])
  have h3 := core_arithmetic_eq_zero_lem_924 _ polynomial_rings_lt_lem_158
  have h4 := HahnSeries.order_mul polynomial_rings_lt_lem_158 ((map_ne_zero J).2 p0)
  rw [← map_mul, div_mul_cancel₀ _ p0, core_arithmetic_eq_lem_150 e, HahnSeries.order_single one_ne_zero] at h4
  rw [map_inv₀] at h2
  omega⟩

theorem core_arithmetic_exists_lem_938 [IsAlgClosed K] [CoreArithmeticNs2252 K L] (h : x.nat_deg_exists_lem u = 1) : ∃ J, ArtinGaloisNs134 x u J := by
  have u0 := matrix_linear_ne_zero_lem_18 h
  have hu : x.1 u = exp (-1) := by rw [x.sum_eq_zero_lem_206 u0, h]
  have hu1 : x.1 u < 1 := (x.val_lt_lem_2 u0).1 (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ValuationSubring L, ∀ z, z ∈ P ↔ x.1 z ≤ 1 := ⟨x.1.valuationSubring, fun _ => Iff.rfl⟩
  let ι : K →+* P := (algebraMap K L).codRestrict P fun a => (hP _).2 (abs_le_lem_1042 x a)
  let ϖ : P := ⟨u, (hP _).2 hu1.le⟩
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := fun e => u0 (congrArg Subtype.val e)
  have hϖ : ¬IsUnit ϖ := fun e => by
    have := (hP _).1 (artin_galois_mem_lem_1252 e)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at this
    exact hu1.not_ge this
  have hd : ∀ z : P, ∃ c : K, ϖ ∣ z - ι c := fun z => by
    refine ⟨x.ev z, ⟨(z - algebraMap K L (x.ev z)) / u, (hP _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_div₀, hu]
      exact div_le_one_of_le₀ (polynomial_rings_le_of_irred_val_lem (x.schemes_curves_le_lem_178 ((hP _).1 z.2))) zero_le
    · exact (mul_div_cancel₀ _ u0).symm
  let MatrixLinearNs476 := J ι ϖ hd hϖ h_ne_zero_hyp_1776
  have h_step_hyp_16354 : MatrixLinearNs476 ϖ = PowerSeries.X := poly_coeff_abs_lt_lem ι ϖ hd hϖ h_ne_zero_hyp_1776
  have h_mem_hyp_1720 : ∀ c, MatrixLinearNs476 (ι c) = PowerSeries.C c := poly_coeff_eq_lem_34 ι ϖ hd hϖ h_ne_zero_hyp_1776
  have hinj : Function.Injective MatrixLinearNs476 := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra coeff_ne_zero_of_val_lem
    have z0 : (z : L) ≠ 0 := fun e => coeff_ne_zero_of_val_lem (Subtype.ext e)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((x.val_eq_zero_lem_16 z).2 ((hP _).1 z.2))
    have hw := polynomial_rings_mem_lem_6 h z0
    rw [hn, zpow_natCast] at hw
    have e : ϖ ^ n = z * ⟨(z / u ^ n)⁻¹, (hP _).2 (by rw [map_inv₀, hw, inv_one])⟩ := Subtype.ext (by
      change u ^ n = z * (z / u ^ n)⁻¹
      rw [inv_div, mul_div_cancel₀ _ z0])
    have := congrArg MatrixLinearNs476 e
    rw [map_mul, hz, zero_mul, map_pow, h_step_hyp_16354] at this
    exact pow_ne_zero n PowerSeries.X_ne_zero this
  let g : P →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp MatrixLinearNs476
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let IsCardProdExistsPred12 : L →+* K⸨X⸩ := IsFractionRing.lift hg
  have h_le_hyp_10940 : ∀ z : P, IsCardProdExistsPred12 (z : L) = g z := fun z => IsFractionRing.lift_algebraMap hg z
  refine ⟨{ IsCardProdExistsPred12 with commutes' := fun c => ?_ }, core_arithmetic_prop_lem_2326 h ?_ fun z hz => ?_⟩
  · change IsCardProdExistsPred12 ((ι c : P) : L) = _
    rw [h_le_hyp_10940, RingHom.comp_apply, h_mem_hyp_1720, HahnSeries.ofPowerSeries_C, core_arithmetic_eq_lem_13650]
  · change IsCardProdExistsPred12 (ϖ : L) = _
    rw [h_le_hyp_10940, RingHom.comp_apply, h_step_hyp_16354, HahnSeries.ofPowerSeries_X]
  · change 0 ≤ (IsCardProdExistsPred12 ((⟨z, (hP _).2 hz⟩ : P) : L)).order
    rw [h_le_hyp_10940, RingHom.comp_apply]
    exact artin_galois_le_lem_3392 _

variable {J : L →ₐ[K] K⸨X⸩}

theorem card_eq_lem_2 (h : ArtinGaloisNs134 x u J) : x.nat_deg_exists_lem u = 1 := by rw [← h.2, h.1, HahnSeries.order_single one_ne_zero]

theorem val_le_lem_2 (h : ArtinGaloisNs134 x u J) (z : L) (n : ℤ) : x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0 := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  rw [← HahnSeries.le_order_iff_forall ((map_ne_zero J).2 z0), h.2, x.sum_eq_zero_lem_206 z0, exp_le_exp, neg_le]

theorem shift (h : ArtinGaloisNs134 x u J) (z : L) (n l : ℤ) : (J (z * u ^ n)).coeff (l + n) = (J z).coeff l := by
  rw [map_mul, core_arithmetic_eq_lem_150 h.1, HahnSeries.coeff_mul_single_add, mul_one]

theorem lead [IsAlgClosed K] [CoreArithmeticNs2252 K L] (h : ArtinGaloisNs134 x u J) (z : L) (n : ℤ) (hz : x.1 z ≤ exp n) :
    (J z).coeff (-n) = x.ev (z * u ^ n) := by
  have h1 : x.1 (z * u ^ n) ≤ 1 := by
    rw [map_mul, val_lt_lem_6 (card_eq_lem_2 h), exp_neg]
    exact mul_inv_le_one_of_le₀ hz zero_le
  have h2 := (val_le_lem_2 h _ _).1 (polynomial_rings_le_of_irred_val_lem (x.schemes_curves_le_lem_178 h1)) 0 (by omega)
  rw [map_sub, J.commutes, core_arithmetic_eq_lem_13650, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at h2
  rw [← h2, ← shift h z n, neg_add_cancel]

end CoreArithmeticNs828

open CoreArithmeticNs828 in
theorem core_arithmetic_eq_lem_11324 (_h : WittSubspaceStruct132) : MatrixLinearNs2012.IsCoeffIffPred := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨core_arithmetic_exists_lem_938, fun ⟨_, h⟩ => card_eq_lem_2 h⟩, fun _ h z => ⟨val_le_lem_2 h z, lead h z, shift h z⟩⟩

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
