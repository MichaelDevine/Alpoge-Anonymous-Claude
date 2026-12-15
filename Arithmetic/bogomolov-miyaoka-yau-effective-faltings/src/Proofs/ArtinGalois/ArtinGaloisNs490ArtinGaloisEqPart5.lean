import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ArtinGaloisNs3162

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]


lemma artin_galois_eq_lem_9850 (j : K →ₐ[κ] κ⸨X⸩) {z : K} (hz : z ≠ 0) : (j z⁻¹).order = -(j z).order := by
  have h1 : j z ≠ 0 := (map_ne_zero j).mpr hz
  have h2 : j z⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hz)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, HahnSeries.order_one] at this
  omega

def ring (j : K →ₐ[κ] κ⸨X⸩) : ValuationSubring K where
  carrier := {z | 0 ≤ (j z).order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rcases eq_or_ne (j a) 0 with h1 | h1
    · simp [h1]
    rcases eq_or_ne (j b) 0 with h2 | h2
    · simp [h2]
    rw [HahnSeries.order_mul h1 h2]; omega
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rcases eq_or_ne (j a + j b) 0 with h | h
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' z := by
    rcases eq_or_ne z 0 with rfl | hz
    · left; simp
    show 0 ≤ (j z).order ∨ 0 ≤ (j z⁻¹).order
    rw [artin_galois_eq_lem_9850 j hz]; omega

lemma schemes_curves_iff_lem_180 {j : K →ₐ[κ] κ⸨X⸩} {z : K} : z ∈ ring j ↔ 0 ≤ (j z).order := Iff.rfl

lemma artin_galois_eq_lem_5530 (c : κ) : algebraMap κ κ⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

lemma val_abs_iff_lem (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : algebraMap κ K c ∈ ring j := by
  rw [schemes_curves_iff_lem_180, AlgHom.commutes, artin_galois_eq_lem_5530]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [HahnSeries.order_C]

lemma val_iff_lem_364 (P : ValuationSubring K) {z : K} (hz : z ≠ 0) : P.valuation z < 1 ↔ z⁻¹ ∉ P := by
  rw [← P.valuation_le_one_iff, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz))]

lemma val_iff_lem_394 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (hz : z ≠ 0) :
    (ring j).valuation z < 1 ↔ 0 < (j z).order := by
  rw [val_iff_lem_364 _ hz, schemes_curves_iff_lem_180, artin_galois_eq_lem_9850 j hz]; omega

lemma artin_galois_ne_zero_of_val_lem {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z = 1) : (j z).order = 0 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have h1 : z ∈ ring j := (ring j).mem_of_valuation_le_one _ h.le
  have h2 : z⁻¹ ∈ ring j := (ring j).mem_of_valuation_le_one _ (by rw [map_inv₀, h, inv_one])
  rw [schemes_curves_iff_lem_180] at h1 h2; rw [artin_galois_eq_lem_9850 j hz] at h2; omega

lemma coeff_val_abs_eq_zero_lem {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z < 1) : (j z).coeff 0 = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  exact HahnSeries.coeff_eq_zero_of_lt_order ((val_iff_lem_394 hz).mp h)

lemma val_lt_lem_124 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsCoeffNeZeroPred4 j x y a b) :
    (ring j).valuation (x - algebraMap κ K a) < 1 := by
  have : j (x - algebraMap κ K a) = HahnSeries.single 1 1 := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  have hz : x - algebraMap κ K a ≠ 0 := by
    intro h; rw [h, map_zero] at this
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp this.symm)
  rw [val_iff_lem_394 hz, this, HahnSeries.order_single one_ne_zero]; norm_num

lemma val_lt_lem_76 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsCoeffNeZeroPred4 j x y a b) :
    (ring j).valuation (y - algebraMap κ K b) < 1 := by
  rcases eq_or_ne (y - algebraMap κ K b) 0 with h | hz
  · rw [h, map_zero]; exact zero_lt_one
  rw [val_iff_lem_394 hz]
  have hm : 0 ≤ (j (y - algebraMap κ K b)).order :=
    sub_mem (schemes_curves_iff_lem_180.mpr hj.2.1.ge) (val_abs_iff_lem j b)
  have hc : (j (y - algebraMap κ K b)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, artin_galois_eq_lem_5530, HahnSeries.coeff_sub, hj.2.2.1, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have coeff_ne_zero_of_val_lem : j (y - algebraMap κ K b) ≠ 0 := (map_ne_zero j).mpr hz
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso; apply coeff_ne_zero_of_val_lem; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc


section
variable {P : ValuationSubring K}

lemma polynomial_rings_le_of_poly_coeff_lem {z : K} (h : z ∈ P) : P.valuation z ≤ 1 := (P.valuation_le_one_iff _).mpr h

lemma nat_deg_val_le_lem_2 (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ} (hc : c ≠ 0) :
    P.valuation (algebraMap κ K c) = 1 := by
  apply le_antisymm (polynomial_rings_le_of_poly_coeff_lem (hκ c))
  have h := polynomial_rings_le_of_poly_coeff_lem (hκ c⁻¹)
  rw [map_inv₀, map_inv₀] at h
  have coeff_ne_zero_of_val_lem : P.valuation (algebraMap κ K c) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hc)
  exact (inv_le_one₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem)).mp h

lemma val_eq_lem_172 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {c : κ} (hc : c ≠ 0)
    (h : P.valuation (z - algebraMap κ K c) < 1) : P.valuation z = 1 := by
  rw [Valuation.map_eq_of_sub_lt _ (h.trans_eq (nat_deg_val_le_lem_2 hκ hc).symm), nat_deg_val_le_lem_2 hκ hc]

lemma val_lt_lem_64 {a A : K} (ha : P.valuation a < 1) (hA : A ∈ P) : P.valuation (a * A) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (polynomial_rings_le_of_poly_coeff_lem hA)) ha

lemma abs_mem_lem_392 {s : K} (h : s ^ 2 ∈ P) : s ∈ P := by
  rcases P.mem_or_inv_mem s with hs | hs
  · exact hs
  rcases eq_or_ne s 0 with rfl | h0
  · exact P.zero_mem
  have : s = s ^ 2 * s⁻¹ := by field_simp
  rw [this]; exact mul_mem h hs

lemma val_lt_lem_42 {s b : K} (h : P.valuation (s ^ 2 - b ^ 2) < 1) (hs : s ∈ P) (hb : b ∈ P) :
    P.valuation (s - b) < 1 ∨ P.valuation (s + b) < 1 := by
  rw [show s ^ 2 - b ^ 2 = (s - b) * (s + b) by ring, map_mul] at h
  by_contra hc
  simp only [not_or, not_lt] at hc
  have h1 : P.valuation (s - b) = 1 := le_antisymm (polynomial_rings_le_of_poly_coeff_lem (sub_mem hs hb)) hc.1
  have h2 : P.valuation (s + b) = 1 := le_antisymm (polynomial_rings_le_of_poly_coeff_lem (add_mem hs hb)) hc.2
  rw [h1, h2, one_mul] at h; exact lt_irrefl _ h

lemma artin_galois_mem_of_mvpoly_poly_lem_90 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} (hz : z ∈ P) (p : κ[X]) :
    aeval z p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hκ c) (pow_mem hz n)

lemma val_lt_lem_96 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {a : κ} (h_step_hyp_8818 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (p : κ[X]) :
    P.valuation (aeval z p - algebraMap κ K (p.eval a)) < 1 := by
  obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have h := congrArg (aeval z) hr
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [h]; exact val_lt_lem_64 hz (artin_galois_mem_of_mvpoly_poly_lem_90 hκ h_step_hyp_8818 r)

lemma val_lt_lem_52 (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} {p : κ[X]} (h_step_hyp_8818 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : s ^ 2 = aeval z p) (hb : b ^ 2 = p.eval a) :
    s ∈ P ∧ (P.valuation (s - algebraMap κ K b) < 1 ∨ P.valuation (s + algebraMap κ K b) < 1) := by
  have hsP : s ∈ P := abs_mem_lem_392 (hs ▸ artin_galois_mem_of_mvpoly_poly_lem_90 hκ h_step_hyp_8818 p)
  refine ⟨hsP, val_lt_lem_42 ?_ hsP (hκ b)⟩
  rw [← map_pow, hb, hs]; exact val_lt_lem_96 hκ h_step_hyp_8818 hz p

lemma val_lt_lem_14 (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} (h_step_hyp_8818 : z ∈ P) (hsP : s ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : P.valuation (s - algebraMap κ K b) < 1)
    (p q : κ[X]) :
    P.valuation (aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b)) < 1 := by
  have : aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b) =
      (aeval z p - algebraMap κ K (p.eval a)) + ((aeval z q - algebraMap κ K (q.eval a)) * s +
        (s - algebraMap κ K b) * algebraMap κ K (q.eval a)) := by
    simp only [map_add, map_mul]; ring
  rw [this]
  exact Valuation.map_add_lt _ (val_lt_lem_96 hκ h_step_hyp_8818 hz p)
    (Valuation.map_add_lt _ (val_lt_lem_64 (val_lt_lem_96 hκ h_step_hyp_8818 hz q) hsP) (val_lt_lem_64 hs (hκ _)))

end


def IsPrimeCardLePred (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) * X ^ 4 - C (18 * t ^ 2 - 12 * t + 2) * X ^ 3 +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X + C (6 * t ^ 2)

def artinGaloisDef_1300 (t : κ) : κ[X] := C (2 * t - 2) * X - C (2 * t)

def artinGaloisDef_232 (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) - C (18 * t ^ 2 - 12 * t + 2) * X +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X ^ 3 + C (6 * t ^ 2) * X ^ 4

def artinGaloisDef_906 (t : κ) : κ[X] := C (2 * t - 2) - C (2 * t) * X

abbrev abelian_heights_le_lem_14 (t : κ) (x y : K) : K := aeval x (IsPrimeCardLePred t) + aeval x (-artinGaloisDef_1300 t) * y

abbrev convex_measure_le_lem_46 (t : κ) (x y : K) : K := aeval x (IsPrimeCardLePred t) + aeval x (artinGaloisDef_1300 t) * y

lemma artin_galois_eq_lem_4976 (t : κ) (x : K) : aeval x (mvpolyPolyAbsDef t) = (4 * x ^ 2 - 4 * x + 3) *
    (algebraMap κ K t * (x - 1) ^ 2 + x * (x + 2)) *
      (algebraMap κ K t * ((x - 1) * (x - 3)) + x ^ 2) := by
  simp only [mvpolyPolyAbsDef, map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, map_one]

lemma artin_galois_eq_lem_7310 (t : κ) : mvpolyPolyAbsDef t = C (4 * t ^ 2 + 8 * t + 4) * X ^ 6 +
    C (-28 * t ^ 2 - 24 * t + 4) * X ^ 5 + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 +
    C (-106 * t ^ 2 + 28 * t + 6) * X ^ 3 + C (88 * t ^ 2 - 36 * t) * X ^ 2 +
    C (-42 * t ^ 2 + 18 * t) * X + C (9 * t ^ 2) := by
  simp only [mvpolyPolyAbsDef, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring

lemma coeff_eq_lem_604 (t : κ) : (mvpolyPolyAbsDef t).coeff 6 = 4 * (t + 1) ^ 2 := by
  rw [artin_galois_eq_lem_7310]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num; ring

lemma schemes_curves_eq_lem_2768 (t : κ) (x y : K) :
    SchemesCurvesNs32 (algebraMap κ K t) x y = abelian_heights_le_lem_14 t x y / ((algebraMap κ K t - 3) ^ 2 * x ^ 4) := by
  simp only [SchemesCurvesNs32, abelian_heights_le_lem_14, IsPrimeCardLePred, artinGaloisDef_1300, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  ring

lemma det_sum_eq_of_poly_finrank_lem (t : κ) (x y : K) (hy : y ^ 2 = aeval x (mvpolyPolyAbsDef t)) :
    abelian_heights_le_lem_14 t x y * convex_measure_le_lem_46 t x y = (algebraMap κ K t - 3) ^ 2 * (3 * algebraMap κ K t - 1) ^ 2 * x ^ 4 *
      (x - 1) ^ 4 := by
  rw [artin_galois_eq_lem_4976] at hy
  simp only [abelian_heights_le_lem_14, convex_measure_le_lem_46, IsPrimeCardLePred, artinGaloisDef_1300, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  linear_combination (-((2 * algebraMap κ K t - 2) * x - 2 * algebraMap κ K t) ^ 2) * hy

lemma artin_galois_eq_lem_90 (t : κ) (x y : K) (hx : x ≠ 0) (ht : algebraMap κ K t - 3 ≠ 0) :
    SchemesCurvesNs32 (algebraMap κ K t) x y * (algebraMap κ K t - 3) ^ 2 =
      aeval x⁻¹ (artinGaloisDef_232 t) + aeval x⁻¹ (-artinGaloisDef_906 t) * (y / x ^ 3) := by
  rw [schemes_curves_eq_lem_2768]
  simp only [abelian_heights_le_lem_14, IsPrimeCardLePred, artinGaloisDef_1300, artinGaloisDef_232, artinGaloisDef_906, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  field_simp
  try ring

lemma artin_galois_ne_zero_lem_440 (core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) : (12 : κ) ≠ 0 := by
  have : (12 : κ) = 2 * 6 := by norm_num
  rw [this]; exact mul_ne_zero h2 core_arithmetic_eq_lem_23628

lemma abelian_heights_eq_lem_14 (t : κ) : (IsPrimeCardLePred t).eval 0 + (-artinGaloisDef_1300 t).eval 0 * (3 * t) = 12 * t ^ 2 := by
  simp [IsPrimeCardLePred, artinGaloisDef_1300]; ring
lemma e2 (t : κ) : (IsPrimeCardLePred t).eval 0 + (artinGaloisDef_1300 t).eval 0 * -(3 * t) = 12 * t ^ 2 := by
  simp [IsPrimeCardLePred, artinGaloisDef_1300]; ring
lemma matrix_linear_eq_lem_9940 (t : κ) : (IsPrimeCardLePred t).eval 1 + (-artinGaloisDef_1300 t).eval 1 * 3 = 12 := by
  simp [IsPrimeCardLePred, artinGaloisDef_1300]; ring
lemma matrix_linear_eq_lem_662 (t : κ) : (IsPrimeCardLePred t).eval 1 + (artinGaloisDef_1300 t).eval 1 * -3 = 12 := by
  simp [IsPrimeCardLePred, artinGaloisDef_1300]; ring
lemma matrix_linear_eq_lem_8308 (t : κ) : (artinGaloisDef_232 t).eval 0 + (-artinGaloisDef_906 t).eval 0 * (2 * (t + 1)) = (t - 3) ^ 2 := by
  simp [artinGaloisDef_232, artinGaloisDef_906]; ring
lemma core_arithmetic_eq_lem_18972 (t : κ) : (artinGaloisDef_232 t).eval 0 + (-artinGaloisDef_906 t).eval 0 * -(2 * (t + 1)) = (3 * t - 1) ^ 2 := by
  simp [artinGaloisDef_232, artinGaloisDef_906]; ring


lemma artin_galois_ne_zero_lem_4 (j : K →ₐ[κ] κ⸨X⸩) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (j (a * b)).order = (j a).order + (j b).order := by
  rw [map_mul]; exact HahnSeries.order_mul ((map_ne_zero j).mpr ha) ((map_ne_zero j).mpr hb)

lemma artin_galois_eq_lem_18 (j : K →ₐ[κ] κ⸨X⸩) (a : K) (n : ℕ) : (j (a ^ n)).order = n • (j a).order := by
  rw [map_pow, HahnSeries.order_pow]

lemma artin_galois_ne_zero_lem_566 (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : (j (algebraMap κ K c)).order = 0 := by
  rw [AlgHom.commutes, artin_galois_eq_lem_5530, HahnSeries.order_C]

lemma artin_galois_eq_lem_1506 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsCoeffNeZeroPred4 j x y a b) :
    (j (x - algebraMap κ K a)).order = 1 := by
  rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]

lemma val_lt_of_coeff_lem {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h0 : 0 ≤ (j z).order) (hc : (j z).coeff 0 = 0) :
    (ring j).valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero]; exact zero_lt_one
  rw [val_iff_lem_394 hz]
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; apply (map_ne_zero j).mpr hz; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc

lemma artin_galois_mem_lem_472 (j : K →ₐ[κ] κ⸨X⸩) (V : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ V)
    (hV : ∀ z ∈ V, 0 ≤ (j z).order) {z : K} (hz : 0 ≤ (j z).order) : z ∈ V := by
  by_contra hzV
  have h_step_hyp_21172 : z ≠ 0 := fun h => hzV (h ▸ V.zero_mem)
  have hw : z⁻¹ ∈ V := (V.mem_or_inv_mem z).resolve_left hzV
  have hw1 : V.valuation z⁻¹ < 1 := by rw [val_iff_lem_364 V (inv_ne_zero h_step_hyp_21172), inv_inv]; exact hzV
  have h_step_hyp_30152 : (j z⁻¹).order = 0 := by
    have := hV _ hw; rw [artin_galois_eq_lem_9850 j h_step_hyp_21172] at this ⊢; omega
  have hc0 : (j z⁻¹).coeff 0 ≠ 0 := by
    rw [← h_step_hyp_30152]; exact fun h =>
      ((map_ne_zero j).mpr (inv_ne_zero h_step_hyp_21172)) (HahnSeries.coeff_order_eq_zero.mp h)
  set c := (j z⁻¹).coeff 0 with hc
  have he1 : V.valuation (z⁻¹ - algebraMap κ K c) = 1 :=
    val_eq_lem_172 hκ (neg_ne_zero.mpr hc0) (by rwa [map_neg, sub_neg_eq_add, sub_add_cancel])
  have he0 : z⁻¹ - algebraMap κ K c ≠ 0 := by
    intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  have hinv : (z⁻¹ - algebraMap κ K c)⁻¹ ∈ V :=
    V.mem_of_valuation_le_one _ (by rw [map_inv₀, he1, inv_one])
  have h1 := hV _ hinv
  rw [artin_galois_eq_lem_9850 j he0] at h1
  have hm : 0 ≤ (j (z⁻¹ - algebraMap κ K c)).order :=
    sub_mem (show z⁻¹ ∈ ring j from h_step_hyp_30152.ge) (val_abs_iff_lem j c)
  have hcc : (j (z⁻¹ - algebraMap κ K c)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, artin_galois_eq_lem_5530, HahnSeries.coeff_sub, ← hc, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have h2 := (val_iff_lem_394 he0).mp (val_lt_of_coeff_lem hm hcc)
  omega


lemma artin_galois_eq_lem_9988 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (mvpolyPolyAbsDef t))
    (hT : algebraMap κ K t - 3 ≠ 0) (hx : x ≠ 0) (hc : convex_measure_le_lem_46 t x y ≠ 0) :
    SchemesCurvesNs32 (algebraMap κ K t) x y = (3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4 / convex_measure_le_lem_46 t x y := by
  rw [schemes_curves_eq_lem_2768, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 4 hx)) hc]
  linear_combination det_sum_eq_of_poly_finrank_lem t x y hy

lemma IsTensorLiouvilleLtPred (t : κ) (x y : K) (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
    (core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) (matrix_linear_exists_lem_1318 : t ≠ 0) (polynomial_rings_eq_lem_2624 : 3 * t - 1 ≠ 0)
    (polynomial_rings_le_lem_24 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hy : y ^ 2 = aeval x (mvpolyPolyAbsDef t))
    (hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (mvpolyPolyAbsDef t)))
    (hi : P.valuation (x - algebraMap κ K 1) < 1 → P.valuation (y - algebraMap κ K (-3)) < 1 →
      False)
    (hj : P.valuation (x - algebraMap κ K 0) < 1 → P.valuation (y - algebraMap κ K (3 * t)) < 1 →
      False) :
    SchemesCurvesNs32 (algebraMap κ K t) x y ∈ P ∧ (SchemesCurvesNs32 (algebraMap κ K t) x y)⁻¹ ∈ P := by
  have eT : algebraMap κ K t - 3 = algebraMap κ K (t - 3) := by rw [map_sub, map_ofNat]
  have h_eq_hyp_9426 : 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) := by
    rw [map_sub, map_mul, map_ofNat, map_one]
  have hT : algebraMap κ K t - 3 ≠ 0 := by rw [eT]; exact (_root_.map_ne_zero _).mpr polynomial_rings_le_lem_24
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by rw [h_eq_hyp_9426]; exact (_root_.map_ne_zero _).mpr polynomial_rings_eq_lem_2624
  have h_mem_hyp_2272 : P.valuation (algebraMap κ K t - 3) = 1 := by rw [eT]; exact nat_deg_val_le_lem_2 hκ polynomial_rings_le_lem_24
  have h_val_hyp_134 : P.valuation (3 * algebraMap κ K t - 1) = 1 := by rw [h_eq_hyp_9426]; exact nat_deg_val_le_lem_2 hκ polynomial_rings_eq_lem_2624
  have hN := det_sum_eq_of_poly_finrank_lem t x y hy
  have mvpoly_poly_tot_deg_le_lem_206 : abelian_heights_le_lem_14 t x y * convex_measure_le_lem_46 t x y ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  have hcon : convex_measure_le_lem_46 t x y ≠ 0 := right_ne_zero_of_mul mvpoly_poly_tot_deg_le_lem_206
  have hc1 := artin_galois_eq_lem_9988 t x y hy hT hx0 hcon
  have norm_le_lem_26 : (SchemesCurvesNs32 (algebraMap κ K t) x y)⁻¹ =
      (algebraMap κ K t - 3) ^ 2 * x ^ 4 / abelian_heights_le_lem_14 t x y := by rw [schemes_curves_eq_lem_2768, inv_div]
  have hc3 : (SchemesCurvesNs32 (algebraMap κ K t) x y)⁻¹ =
      convex_measure_le_lem_46 t x y / ((3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4) := by rw [hc1, inv_div]
  have h_step_hyp_15638 : algebraMap κ K t ∈ P := hκ t
  by_cases hxP : x ∈ P
  · have h_step_hyp_56252 : y ∈ P := abs_mem_lem_392 (hy ▸ artin_galois_mem_of_mvpoly_poly_lem_90 hκ hxP _)
    have mvpolyPolyMatrixDef_78 : abelian_heights_le_lem_14 t x y ∈ P := add_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hκ hxP _) (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hκ hxP _) h_step_hyp_56252)
    have h_mem_hyp_3110 : convex_measure_le_lem_46 t x y ∈ P := add_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hκ hxP _) (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hκ hxP _) h_step_hyp_56252)
    have h_mem_hyp_4150 : x - 1 ∈ P := sub_mem hxP P.one_mem
    constructor
    · rcases (polynomial_rings_le_of_poly_coeff_lem hxP).lt_or_eq with hlt | heq
      · have h_ne_zero_hyp_2016 : P.valuation (x - algebraMap κ K 0) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := val_lt_lem_52 hκ hxP h_ne_zero_hyp_2016 hy (b := 3 * t) (by simp [mvpolyPolyAbsDef]; ring)
        rcases hb with hb | hb
        · exact (hj h_ne_zero_hyp_2016 hb).elim
        · have hb' : P.valuation (y - algebraMap κ K (-(3 * t))) <   1 := by
            rwa [map_neg, sub_neg_eq_add]
          have := val_lt_lem_14 hκ hxP h_step_hyp_56252 h_ne_zero_hyp_2016 hb' (IsPrimeCardLePred t) (artinGaloisDef_1300 t)
          rw [e2] at this
          have core_arithmetic_eq_lem_15176 := val_eq_lem_172 hκ (mul_ne_zero (artin_galois_ne_zero_lem_440 core_arithmetic_eq_lem_23628 h2) (pow_ne_zero 2 matrix_linear_exists_lem_1318)) this
          rw [hc1]; apply P.mem_of_valuation_le_one; rw [map_div₀,   core_arithmetic_eq_lem_15176, div_one]
          exact polynomial_rings_le_of_poly_coeff_lem (mul_mem (pow_mem (sub_mem (mul_mem (ofNat_mem P 3) h_step_hyp_15638) P.one_mem) 2)
            (pow_mem h_mem_hyp_4150 4))
      · rw [schemes_curves_eq_lem_2768]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, h_mem_hyp_2272, heq]; simpa using polynomial_rings_le_of_poly_coeff_lem mvpolyPolyMatrixDef_78
    · rcases (polynomial_rings_le_of_poly_coeff_lem h_mem_hyp_4150).lt_or_eq with hlt | heq
      · have h_step_hyp_8388 : P.valuation (x - algebraMap κ K 1) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := val_lt_lem_52 hκ hxP h_step_hyp_8388 hy (b := 3) (by simp [mvpolyPolyAbsDef]; norm_num)
        rcases hb with hb | hb
        · have := val_lt_lem_14 hκ hxP h_step_hyp_56252 h_step_hyp_8388 hb (IsPrimeCardLePred t) (-artinGaloisDef_1300 t)
          rw [matrix_linear_eq_lem_9940] at this
          have core_arithmetic_eq_lem_15176 := val_eq_lem_172 hκ (artin_galois_ne_zero_lem_440 core_arithmetic_eq_lem_23628 h2) this
          rw [norm_le_lem_26]; apply P.mem_of_valuation_le_one; rw [map_div₀, core_arithmetic_eq_lem_15176, div_one]
          exact polynomial_rings_le_of_poly_coeff_lem (mul_mem (pow_mem (sub_mem h_step_hyp_15638 (ofNat_mem P 3)) 2) (pow_mem hxP 4))
        · exact (hi h_step_hyp_8388 (by rwa [map_neg, sub_neg_eq_add])).elim
      · rw [hc3]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, h_val_hyp_134, heq]; simpa using polynomial_rings_le_of_poly_coeff_lem h_mem_hyp_3110
  · have hu : x⁻¹ ∈ P := (P.mem_or_inv_mem x).resolve_left hxP
    have hu1 : P.valuation (x⁻¹ - algebraMap κ K 0) < 1 := by
      rw [map_zero, sub_zero, val_iff_lem_364 P (inv_ne_zero hx0), inv_inv]; exact hxP
    have polynomial_rings_eq_lem_496 : (2 * (t + 1)) ^ 2 = (reflect 6 (mvpolyPolyAbsDef t)).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), coeff_eq_lem_604]; ring
    obtain ⟨hwP, hb⟩ := val_lt_lem_52 hκ hu hu1 hw polynomial_rings_eq_lem_496
    have hinf := artin_galois_eq_lem_90 t x y hx0 hT
    have key : P.valuation (SchemesCurvesNs32 (algebraMap κ K t) x y) = 1 := by
      have matrix_linear_eq_lem_4296 : P.valuation ((algebraMap κ K t - 3) ^ 2) = 1 := by rw [map_pow, h_mem_hyp_2272, one_pow]
      rcases hb with hb | hb
      · have := val_lt_lem_14 hκ hu hwP hu1 hb (artinGaloisDef_232 t) (-artinGaloisDef_906 t)
        rw [matrix_linear_eq_lem_8308, ← hinf] at this
        have h := val_eq_lem_172 hκ (pow_ne_zero 2 polynomial_rings_le_lem_24) this
        rwa [map_mul, matrix_linear_eq_lem_4296, mul_one] at h
      · have hb' : P.valuation (y / x ^ 3 - algebraMap κ K (-(2 * (t + 1)))) < 1 := by
          rwa [map_neg, sub_neg_eq_add]
        have := val_lt_lem_14 hκ hu hwP hu1 hb' (artinGaloisDef_232 t) (-artinGaloisDef_906 t)
        rw [core_arithmetic_eq_lem_18972, ← hinf] at this
        have h := val_eq_lem_172 hκ (pow_ne_zero 2 polynomial_rings_eq_lem_2624) this
        rwa [map_mul, matrix_linear_eq_lem_4296, mul_one] at h
    exact ⟨P.mem_of_valuation_le_one _ key.le,
      P.mem_of_valuation_le_one _ (by rw [map_inv₀, key, inv_one])⟩


lemma matrix_linear_mem_lem_1556 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsCoeffNeZeroPred4 j x y a b) : x ∈ ring j := by
  have : x = (x - algebraMap κ K a) + algebraMap κ K a := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (val_lt_lem_124 hj).le) (val_abs_iff_lem j a)

lemma artin_galois_mem_lem_666 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsCoeffNeZeroPred4 j x y a b) : y ∈ ring j := by
  have : y = (y - algebraMap κ K b) + algebraMap κ K b := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (val_lt_lem_76 hj).le) (val_abs_iff_lem j b)

lemma polynomial_rings_ne_lem_10 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (mvpolyPolyAbsDef t)) (polynomial_rings_eq_lem_2624 : 3 * t - 1 ≠ 0)
    (polynomial_rings_le_lem_24 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) : abelian_heights_le_lem_14 t x y ≠ 0 ∧ convex_measure_le_lem_46 t x y ≠ 0 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr polynomial_rings_le_lem_24
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by
    rw [show 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) by
      rw [map_sub, map_mul, map_ofNat, map_one]]
    exact (_root_.map_ne_zero _).mpr polynomial_rings_eq_lem_2624
  have mvpoly_poly_tot_deg_le_lem_206 : abelian_heights_le_lem_14 t x y * convex_measure_le_lem_46 t x y ≠ 0 := by
    rw [det_sum_eq_of_poly_finrank_lem t x y hy]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  exact ⟨left_ne_zero_of_mul mvpoly_poly_tot_deg_le_lem_206, right_ne_zero_of_mul mvpoly_poly_tot_deg_le_lem_206⟩

lemma artin_galois_eq_lem_2000 (t : κ) (x y : K) (i : K →ₐ[κ] κ⸨X⸩) (hi : IsCoeffNeZeroPred4 i x y 1 (-3)) (core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (polynomial_rings_eq_lem_2624 : 3 * t - 1 ≠ 0) (polynomial_rings_le_lem_24 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0)
    (hy : y ^ 2 = aeval x (mvpolyPolyAbsDef t)) : (i (SchemesCurvesNs32 (algebraMap κ K t) x y)).order = 4 := by
  have hcon := (polynomial_rings_ne_lem_10 t x y hy polynomial_rings_eq_lem_2624 polynomial_rings_le_lem_24 hx0 hx1).2
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr polynomial_rings_le_lem_24
  have := val_lt_lem_14 (val_abs_iff_lem i) (matrix_linear_mem_lem_1556 hi) (artin_galois_mem_lem_666 hi) (val_lt_lem_124 hi) (val_lt_lem_76 hi) (IsPrimeCardLePred t) (artinGaloisDef_1300 t)
  rw [matrix_linear_eq_lem_662] at this
  have core_arithmetic_eq_lem_15176 := artin_galois_ne_zero_of_val_lem (val_eq_lem_172 (val_abs_iff_lem i) (artin_galois_ne_zero_lem_440 core_arithmetic_eq_lem_23628 h2) this)
  have hc : SchemesCurvesNs32 (algebraMap κ K t) x y =
      algebraMap κ K ((3 * t - 1) ^ 2) * (x - algebraMap κ K 1) ^ 4 * (convex_measure_le_lem_46 t x y)⁻¹ := by
    rw [artin_galois_eq_lem_9988 t x y hy hT hx0 hcon]
    simp only [map_pow, map_sub, map_mul, map_ofNat, map_one]
    ring
  have h_step_hyp_8388 : x - algebraMap κ K 1 ≠ 0 := by rwa [map_one]
  rw [hc, artin_galois_ne_zero_lem_4 i (mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 polynomial_rings_eq_lem_2624))
    (pow_ne_zero 4 h_step_hyp_8388)) (inv_ne_zero hcon), artin_galois_ne_zero_lem_4 i ((_root_.map_ne_zero _).mpr
    (pow_ne_zero 2 polynomial_rings_eq_lem_2624)) (pow_ne_zero 4 h_step_hyp_8388), artin_galois_eq_lem_9850 i hcon, artin_galois_eq_lem_18, artin_galois_ne_zero_lem_566, artin_galois_eq_lem_1506 hi, core_arithmetic_eq_lem_15176]
  norm_num

lemma artin_galois_eq_lem_1404 (t : κ) (x y : K) (j : K →ₐ[κ] κ⸨X⸩) (hj : IsCoeffNeZeroPred4 j x y 0 (3 * t)) (core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (matrix_linear_exists_lem_1318 : t ≠ 0) (polynomial_rings_le_lem_24 : t - 3 ≠ 0) (hx0 : x ≠ 0) :
    (j (SchemesCurvesNs32 (algebraMap κ K t) x y)).order = -4 := by
  have := val_lt_lem_14 (val_abs_iff_lem j) (matrix_linear_mem_lem_1556 hj) (artin_galois_mem_lem_666 hj) (val_lt_lem_124 hj) (val_lt_lem_76 hj) (IsPrimeCardLePred t) (-artinGaloisDef_1300 t)
  rw [abelian_heights_eq_lem_14] at this
  have h_eq_hyp_9068 : (ring j).valuation (abelian_heights_le_lem_14 t x y) = 1 :=
    val_eq_lem_172 (val_abs_iff_lem j) (mul_ne_zero (artin_galois_ne_zero_lem_440 core_arithmetic_eq_lem_23628 h2) (pow_ne_zero 2 matrix_linear_exists_lem_1318)) this
  have hnum : abelian_heights_le_lem_14 t x y ≠ 0 := fun h => by rw [h, map_zero] at h_eq_hyp_9068; exact zero_ne_one h_eq_hyp_9068
  have core_arithmetic_eq_lem_15176 := artin_galois_ne_zero_of_val_lem h_eq_hyp_9068
  have hc0 : algebraMap κ K ((t - 3) ^ 2) ≠ 0 := (_root_.map_ne_zero _).mpr (pow_ne_zero 2 polynomial_rings_le_lem_24)
  have hx' : x - algebraMap κ K 0 ≠ 0 := by rwa [map_zero, sub_zero]
  have hD : algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4 ≠ 0 :=
    mul_ne_zero hc0 (pow_ne_zero 4 hx')
  have hc : SchemesCurvesNs32 (algebraMap κ K t) x y =
      abelian_heights_le_lem_14 t x y * (algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4)⁻¹ := by
    rw [schemes_curves_eq_lem_2768, div_eq_mul_inv]
    simp only [map_pow, map_sub, map_ofNat, map_zero, sub_zero]
  rw [hc, artin_galois_ne_zero_lem_4 j hnum (inv_ne_zero hD), artin_galois_eq_lem_9850 j hD, artin_galois_ne_zero_lem_4 j hc0 (pow_ne_zero 4 hx'),
    artin_galois_ne_zero_lem_566, artin_galois_eq_lem_18, artin_galois_eq_lem_1506 hj, core_arithmetic_eq_lem_15176]
  norm_num


lemma coeff_eq_zero_lem_192 (t : κ) (x y : K) (q : K →ₐ[κ] κ⸨X⸩) (hq : IsCoeffNeZeroPred4 q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (polynomial_rings_le_lem_24 : t - 3 ≠ 0) (hx0 : x ≠ 0) : (q (SchemesCurvesNs32 (algebraMap κ K t) x y)).order = 0 ∧
      (q (SchemesCurvesNs32 (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr polynomial_rings_le_lem_24
  have hinf := artin_galois_eq_lem_90 t x y hx0 hT
  have := val_lt_lem_14 (val_abs_iff_lem q) (matrix_linear_mem_lem_1556 hq) (artin_galois_mem_lem_666 hq) (val_lt_lem_124 hq) (val_lt_lem_76 hq) (artinGaloisDef_232 t) (-artinGaloisDef_906 t)
  rw [matrix_linear_eq_lem_8308, ← hinf] at this
  have h1 : (ring q).valuation (SchemesCurvesNs32 (algebraMap κ K t) x y - algebraMap κ K 1) < 1 := by
    have e : SchemesCurvesNs32 (algebraMap κ K t) x y - algebraMap κ K 1 = (SchemesCurvesNs32 (algebraMap κ K t) x y *
        (algebraMap κ K t - 3) ^ 2 - algebraMap κ K ((t - 3) ^ 2)) *
          algebraMap κ K ((t - 3) ^ 2)⁻¹ := by
      rw [map_inv₀]; simp only [map_pow, map_sub, map_ofNat, map_one]; field_simp
    rw [e]; exact val_lt_lem_64 this (val_abs_iff_lem q _)
  have core_arithmetic_eq_lem_15176 := val_eq_lem_172 (val_abs_iff_lem q) one_ne_zero h1
  refine ⟨artin_galois_ne_zero_of_val_lem core_arithmetic_eq_lem_15176, ?_⟩
  have := coeff_val_abs_eq_zero_lem h1
  rw [map_sub, AlgHom.commutes, artin_galois_eq_lem_5530, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at this
  exact this

lemma artin_galois_eq_lem_4482 (x g : K)
    (hg : ∀ V : ValuationSubring K, (∀ a, algebraMap κ K a ∈ V) → x ∈ V → g ∈ V) :
    IsIntegral (Algebra.adjoin κ {x}) g := by
  have hmem :
      g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ K) ∪ {x})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hg V (fun a => hV (Or.inl ⟨a, rfl⟩)) (hV (Or.inr rfl))
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

lemma artin_galois_eq_of_nat_deg_lem_10 {x : K} (hx : x ≠ 0) (f : κ[X]) {N : ℕ} (hf : f.natDegree ≤ N) :
    aeval x⁻¹ (reflect N f) = aeval x f * x⁻¹ ^ N := by
  let _ := invertibleOfNonzero hx
  have := eval₂_reflect_mul_pow (algebraMap κ K) x N f hf
  rw [invOf_eq_inv] at this
  simp only [aeval_def]
  rw [← this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

lemma convex_measure_iff_lem_170 (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ}
    (h : P.valuation (algebraMap κ K c) < 1) : c = 0 := by
  by_contra hc; rw [nat_deg_val_le_lem_2 hκ hc] at h; exact lt_irrefl _ h

lemma coeff_eq_zero_of_nat_deg_lem_10 (x y h : K) (Q : K →ₐ[κ] κ⸨X⸩) (b : κ) (hQ : IsCoeffNeZeroPred4 Q x⁻¹ (y / x ^ 3) 0 b)
    (hx0 : x ≠ 0) (discrLogAbsDef_8 : h ∈ ring Q) (p qq : κ[X]) (hpq : h * x ^ 2 = aeval x p + aeval x qq * y)
    (k : ℕ) (hp : p.natDegree ≤ k + 3) (hq : qq.natDegree ≤ k) :
    p.coeff (k + 3) + qq.coeff k * b = 0 := by
  have hκ := val_abs_iff_lem Q
  have e : h * x⁻¹ ^ (k + 1) =
      aeval x⁻¹ (reflect (k + 3) p) + aeval x⁻¹ (reflect k qq) * (y / x ^ 3) := by
    rw [artin_galois_eq_of_nat_deg_lem_10 hx0 p hp, artin_galois_eq_of_nat_deg_lem_10 hx0 qq hq, div_eq_mul_inv, ← inv_pow]
    have h_step_hyp_61118 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination x⁻¹ ^ (k + 3) * hpq - h * x⁻¹ ^ (k + 1) * (1 + x * x⁻¹) * h_step_hyp_61118
  have h1 : (ring Q).valuation (h * x⁻¹ ^ (k + 1)) < 1 := by
    rw [show h * x⁻¹ ^ (k + 1) = (x⁻¹ - algebraMap κ K 0) * (x⁻¹ ^ k * h) by
      rw [map_zero, sub_zero]; ring]
    exact val_lt_lem_64 (val_lt_lem_124 hQ) (mul_mem (pow_mem (matrix_linear_mem_lem_1556 hQ) k) discrLogAbsDef_8)
  have h2 := val_lt_lem_14 hκ (matrix_linear_mem_lem_1556 hQ) (artin_galois_mem_lem_666 hQ) (val_lt_lem_124 hQ) (val_lt_lem_76 hQ) (reflect (k + 3) p) (reflect k qq)
  rw [← e] at h2
  have h3 := Valuation.map_sub_lt _ h1 h2
  rw [sub_sub_cancel] at h3
  have h4 := convex_measure_iff_lem_170 _ hκ h3
  simpa [← coeff_zero_eq_eval_zero, coeff_reflect] using h4


lemma abelian_heights_eq_lem_3072 (t : κ) (x y : K) (j j' q q' : K →ₐ[κ] κ⸨X⸩) (hj : IsCoeffNeZeroPred4 j x y 0 (3 * t))
    (hj' : IsCoeffNeZeroPred4 j' x y 0 (-(3 * t))) (hq : IsCoeffNeZeroPred4 q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (hq' : IsCoeffNeZeroPred4 q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1)))) (core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0)
    (matrix_linear_exists_lem_1318 : t ≠ 0) (core_arithmetic_eq_lem_1284 : t + 1 ≠ 0) (hx0 : x ≠ 0)
    (hnorm : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f →
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    (h : K) (hoff : IsArtinGaloisExistsPred56 j h) : (j h).order ≠ -1 ∧ (j h).order ≠ -2 := by
  suffices H : -2 ≤ (j h).order → (j h).order < 0 → False by
    constructor <;> intro e <;> exact H (by omega) (by omega)
  intro hlo hhi
  have h_step_hyp_34420 : (j x).order = 1 := by simpa using artin_galois_eq_lem_1506 hj
  have h_eq_hyp_2784 : (j x⁻¹).order = -1 := by rw [artin_galois_eq_lem_9850 j hx0, h_step_hyp_34420]
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; simp at hhi
  have hint : IsIntegral (Algebra.adjoin κ {x}) (h * x ^ 2) := by
    apply artin_galois_eq_lem_4482
    intro V h_step_hyp_13486 hxV
    by_cases hex : ∃ z ∈ V, (j z).order < 0
    · exact mul_mem (hoff V h_step_hyp_13486 hex) (pow_mem hxV 2)
    · simp only [not_exists, not_and, not_lt] at hex
      apply artin_galois_mem_lem_472 j V h_step_hyp_13486 hex
      rw [artin_galois_ne_zero_lem_4 j infPlaceFinPlaceDiscrDef (pow_ne_zero 2 hx0), artin_galois_eq_lem_18, h_step_hyp_34420]; simp; omega
  obtain ⟨p, qq, hpq⟩ := hnorm _ hint
  have h_step_hyp_25802 : ∀ Q : K →ₐ[κ] κ⸨X⸩, ∀ b, IsCoeffNeZeroPred4 Q x⁻¹ (y / x ^ 3) 0 b → h ∈ ring Q := fun Q b hQ =>
    hoff (ring Q) (val_abs_iff_lem Q) ⟨x⁻¹, matrix_linear_mem_lem_1556 hQ, by rw [h_eq_hyp_2784]; norm_num⟩
  set k := max (p.natDegree - 3) qq.natDegree with hk
  have hp : p.natDegree ≤ k + 3 := by omega
  have norm_le_lem_540 : qq.natDegree ≤ k := le_max_right _ _
  have c1 := coeff_eq_zero_of_nat_deg_lem_10 x y h q _ hq hx0 (h_step_hyp_25802 q _ hq) p qq hpq k hp norm_le_lem_540
  have c2 := coeff_eq_zero_of_nat_deg_lem_10 x y h q' _ hq' hx0 (h_step_hyp_25802 q' _ hq') p qq hpq k hp norm_le_lem_540
  have h_step_hyp_58130 : qq.coeff k = 0 := by
    have : qq.coeff k * (2 * (2 * (t + 1))) = 0 := by linear_combination c1 - c2
    rcases mul_eq_zero.mp this with e | e
    · exact e
    · exact absurd e (mul_ne_zero h2 (mul_ne_zero h2 core_arithmetic_eq_lem_1284))
  have hpk : p.coeff (k + 3) = 0 := by rw [h_step_hyp_58130, zero_mul, add_zero] at c1; exact c1
  have h_step_hyp_62604 : qq = 0 := by
    by_contra polynomial_rings_eq_lem_1442
    rcases le_or_gt (p.natDegree - 3) qq.natDegree with hle | hlt
    · have : k = qq.natDegree := max_eq_right hle
      rw [this] at h_step_hyp_58130; exact polynomial_rings_eq_lem_1442 (leadingCoeff_eq_zero.mp h_step_hyp_58130)
    · have prop_fld_1940 : k + 3 = p.natDegree := by have := max_eq_left hlt.le; omega
      rw [prop_fld_1940] at hpk
      have hp0 := leadingCoeff_eq_zero.mp hpk
      rw [hp0, natDegree_zero] at hlt; omega
  have hp2 : p.natDegree ≤ 2 := by
    by_contra hgt
    have prop_fld_1940 : k + 3 = p.natDegree := by rw [h_step_hyp_62604, natDegree_zero] at hk; omega
    rw [prop_fld_1940] at hpk
    have hp0 := leadingCoeff_eq_zero.mp hpk
    rw [hp0, natDegree_zero] at hgt; omega
  rw [h_step_hyp_62604, map_zero, zero_mul, add_zero] at hpq
  have hpe : aeval x p = algebraMap κ K (p.coeff 0) +
      x * (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2)) := by
    conv_lhs => rw [as_sum_range' p 3 (by omega)]
    simp [Finset.sum_range_succ, aeval_monomial]; ring
  have hpq' := hpq.trans hpe
  have hyv : (ring j').valuation (y - algebraMap κ K (3 * t)) = 1 := by
    apply val_eq_lem_172 (val_abs_iff_lem j') (c := -(6 * t)) (neg_ne_zero.mpr (mul_ne_zero core_arithmetic_eq_lem_23628 matrix_linear_exists_lem_1318))
    have := val_lt_lem_76 hj'
    convert this using 2
    simp only [map_neg, map_mul, map_ofNat]; ring
  have h_ne_zero_hyp_1830 : y - algebraMap κ K (3 * t) ≠ 0 := fun e => by
    rw [e, map_zero] at hyv; exact zero_ne_one hyv
  have hjm : h ∈ ring j' := hoff (ring j') (val_abs_iff_lem j') ⟨(y - algebraMap κ K (3 * t))⁻¹,
    (ring j').mem_of_valuation_le_one _ (by rw [map_inv₀, hyv, inv_one]),
    by rw [artin_galois_eq_lem_9850 j h_ne_zero_hyp_1830]; have := (val_iff_lem_394 h_ne_zero_hyp_1830).mp (val_lt_lem_76 hj); omega⟩
  have hxs : (ring j').valuation (x - algebraMap κ K 0) < 1 := val_lt_lem_124 hj'
  have hxP := matrix_linear_mem_lem_1556 hj'
  have hκ := val_abs_iff_lem j'
  have hxz : x - algebraMap κ K 0 = x := by rw [map_zero, sub_zero]
  have hc0 : p.coeff 0 = 0 := by
    apply convex_measure_iff_lem_170 (ring j') hκ
    have e : algebraMap κ K (p.coeff 0) = (x - algebraMap κ K 0) *
        (x * h - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) := by
      rw [hxz]; linear_combination -hpq'
    rw [e]
    exact val_lt_lem_64 hxs (sub_mem (mul_mem hxP hjm) (add_mem (hκ _) (mul_mem hxP (hκ _))))
  rw [hc0, map_zero, zero_add] at hpq'
  have hc1 : p.coeff 1 = 0 := by
    apply convex_measure_iff_lem_170 (ring j') hκ
    have h' : x * (h * x - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) = 0 := by
      linear_combination hpq'
    have h'' := (mul_eq_zero.mp h').resolve_left hx0
    have e : algebraMap κ K (p.coeff 1) =
        (x - algebraMap κ K 0) * (h - algebraMap κ K (p.coeff 2)) := by
      rw [hxz]; linear_combination -h''
    rw [e]; exact val_lt_lem_64 hxs (sub_mem hjm (hκ _))
  rw [hc1, map_zero, zero_add] at hpq'
  have h_step_hyp_17194 : h = algebraMap κ K (p.coeff 2) := by
    have : x ^ 2 * (h - algebraMap κ K (p.coeff 2)) = 0 := by linear_combination hpq'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0))
  rw [h_step_hyp_17194, artin_galois_ne_zero_lem_566] at hhi; exact lt_irrefl _ hhi


theorem ideal_exists_of_prime_lem (val_fld_3536 : CoreArithmeticStruct334) (pop : ValStruct30) (t : κ) (x y : K)
    (ht : 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0) (hH : WittSubspaceNs232 (mvpolyPolyAbsDef t) x y) :
    (∃ i j : K →ₐ[κ] κ⸨X⸩, IsWittSubspaceExistsPred84 i j 4 (SchemesCurvesNs32 (algebraMap κ K t) x y) ∧
      ∀ h, IsArtinGaloisExistsPred56 j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧
      ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧ (q (SchemesCurvesNs32 (algebraMap κ K t) x y)).order = 0 ∧
        (q (SchemesCurvesNs32 (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0 := left_ne_zero_of_mul ht
  have hc := right_ne_zero_of_mul ht
  have polynomial_rings_le_lem_24 : t - 3 ≠ 0 := right_ne_zero_of_mul hc
  have hc' := left_ne_zero_of_mul hc
  have polynomial_rings_eq_lem_2624 : 3 * t - 1 ≠ 0 := right_ne_zero_of_mul hc'
  have prop_fld_290 := left_ne_zero_of_mul hc'
  have core_arithmetic_eq_lem_1284 : t + 1 ≠ 0 := right_ne_zero_of_mul prop_fld_290
  have matrix_linear_exists_lem_1318 : t ≠ 0 := left_ne_zero_of_mul prop_fld_290
  have h2 : (2 : κ) ≠ 0 := by
    intro e; apply core_arithmetic_eq_lem_23628; rw [show (6 : κ) = 2 * 3 by norm_num, e, zero_mul]
  have h3 : (3 : κ) ≠ 0 := by
    intro e; apply core_arithmetic_eq_lem_23628; rw [show (6 : κ) = 2 * 3 by norm_num, e, mul_zero]
  have good := (val_fld_3536.val_fld_2098 κ t core_arithmetic_eq_lem_23628).1 hc
  have hsep := good.2.1
  have h_step_hyp_53686 : 0 < (mvpolyPolyAbsDef t).natDegree := by rw [good.2.2.1]; norm_num
  have mvpolyPolyIdealDef_138 := val_fld_3536.val_fld_1300 κ K (mvpolyPolyAbsDef t) x y h2 hsep h_step_hyp_53686 hH
  have rev := val_fld_3536.reverse κ K 2 (mvpolyPolyAbsDef t) good
  have h_lt_hyp_1960 := rev.2.2 x y hH
  have h_eq_hyp_1622 := val_fld_3536.val_fld_1300 κ K _ _ _ h2 rev.1 rev.2.1 h_lt_hyp_1960
  have matrix_linear_prop_lem_2132 := val_fld_3536.normal κ K (mvpolyPolyAbsDef t) x y h2 hsep h_step_hyp_53686 hH
  have hx0 : x ≠ 0 := by rintro rfl; exact hH.1 isAlgebraic_zero
  have hx1 : x - 1 ≠ 0 := by
    intro e; apply hH.1; rw [sub_eq_zero.mp e]; exact isAlgebraic_one
  have hy := hH.2.1
  have hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (mvpolyPolyAbsDef t)) := h_lt_hyp_1960.2.1
  have polynomial_rings_eq_lem_496 : ∀ s : κ, s ^ 2 = (2 * (t + 1)) ^ 2 →
      s ^ 2 = (reflect (2 * 2 + 2) (mvpolyPolyAbsDef t)).eval 0 := by
    intro s hs
    show _ = (reflect 6 (mvpolyPolyAbsDef t)).eval 0
    rw [hs, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), coeff_eq_lem_604]; ring
  obtain ⟨i, hi⟩ := mvpolyPolyIdealDef_138 1 (-3) (neg_ne_zero.mpr h3) (by simp [mvpolyPolyAbsDef]; norm_num)
  obtain ⟨j, hj⟩ := mvpolyPolyIdealDef_138 0 (3 * t) (mul_ne_zero h3 matrix_linear_exists_lem_1318) (by simp [mvpolyPolyAbsDef]; ring)
  obtain ⟨j', hj'⟩ :=
    mvpolyPolyIdealDef_138 0 (-(3 * t)) (neg_ne_zero.mpr (mul_ne_zero h3 matrix_linear_exists_lem_1318)) (by simp [mvpolyPolyAbsDef]; ring)
  obtain ⟨q, hq⟩ := h_eq_hyp_1622 0 (2 * (t + 1)) (mul_ne_zero h2 core_arithmetic_eq_lem_1284) (polynomial_rings_eq_lem_496 _ rfl)
  obtain ⟨q', hq'⟩ :=
    h_eq_hyp_1622 0 (-(2 * (t + 1))) (neg_ne_zero.mpr (mul_ne_zero h2 core_arithmetic_eq_lem_1284)) (polynomial_rings_eq_lem_496 _ (by ring))
  have hq3 : IsCoeffNeZeroPred4 q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)) := hq
  have h_step_hyp_39558 : IsCoeffNeZeroPred4 q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1))) := hq'
  have contDetSumDef := pop κ K (mvpolyPolyAbsDef t) x y h2 hsep h_step_hyp_53686 hH
  have hoff := fun (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
      (hPi : ∃ z ∈ P, (i z).order < 0) (h_step_hyp_54458 : ∃ z ∈ P, (j z).order < 0) =>
    IsTensorLiouvilleLtPred t x y P hκ core_arithmetic_eq_lem_23628 h2 matrix_linear_exists_lem_1318 polynomial_rings_eq_lem_2624 polynomial_rings_le_lem_24 hx0 hx1 hy hw
      (fun h1 h_eq_hyp_8490 => by
        obtain ⟨z, hz, hlt⟩ := hPi
        exact absurd (contDetSumDef i 1 (-3) hi P hκ h1 h_eq_hyp_8490 z hz) (not_le.mpr hlt))
      (fun h1 h_eq_hyp_8490 => by
        obtain ⟨z, hz, hlt⟩ := h_step_hyp_54458
        exact absurd (contDetSumDef j 0 (3 * t) hj P hκ h1 h_eq_hyp_8490 z hz) (not_le.mpr hlt))
  refine ⟨⟨i, j, ⟨⟨_, artin_galois_eq_lem_1506 hi⟩, ⟨_, artin_galois_eq_lem_1506 hj⟩, by norm_num, ?_, ?_,
    fun P hκ hPi h_step_hyp_54458 => (hoff P hκ hPi h_step_hyp_54458).1, fun P hκ hPi h_step_hyp_54458 => (hoff P hκ hPi h_step_hyp_54458).2⟩,
    fun h hh => abelian_heights_eq_lem_3072 t x y j j' q q' hj hj' hq3 h_step_hyp_39558 core_arithmetic_eq_lem_23628 h2 matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 hx0
      (fun f hf => (matrix_linear_prop_lem_2132.2.2 f).2.mp hf) h hh⟩, q, ⟨_, artin_galois_eq_lem_1506 hq⟩,
    (coeff_eq_zero_lem_192 t x y q hq3 polynomial_rings_le_lem_24 hx0).1, (coeff_eq_zero_lem_192 t x y q hq3 polynomial_rings_le_lem_24 hx0).2⟩
  · rw [artin_galois_eq_lem_2000 t x y i hi core_arithmetic_eq_lem_23628 h2 polynomial_rings_eq_lem_2624 polynomial_rings_le_lem_24 hx0 hx1 hy]; norm_num
  · rw [artin_galois_eq_lem_1404 t x y j hj core_arithmetic_eq_lem_23628 h2 matrix_linear_exists_lem_1318 polynomial_rings_le_lem_24 hx0]; norm_num

end ArtinGaloisNs3162

theorem artin_galois_eq_lem_2572 : IsWittSubspaceEqPred544 := by
  intro val_fld_3536 pop κ K _ _ _ t x y ht hH
  exact ArtinGaloisNs3162.ideal_exists_of_prime_lem val_fld_3536 pop t x y ht hH

end Arithmetic2.MilnorWood.ArtinGaloisNs490
