import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs6823

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]


lemma aux_eq_lem_15486 (j : K →ₐ[κ] κ⸨X⸩) {z : K} (hz : z ≠ 0) : (j z⁻¹).order = -(j z).order := by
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
    rw [aux_eq_lem_15486 j hz]; omega

lemma aux_lem_23645 {j : K →ₐ[κ] κ⸨X⸩} {z : K} : z ∈ ring j ↔ 0 ≤ (j z).order := Iff.rfl

lemma aux_lem_17685 (c : κ) : algebraMap κ κ⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

lemma alg_hom_mem_of_laurent_lem (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : algebraMap κ K c ∈ ring j := by
  rw [aux_lem_23645, AlgHom.commutes, aux_lem_17685]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [HahnSeries.order_C]

lemma aux_iff_lem_1526 (P : ValuationSubring K) {z : K} (hz : z ≠ 0) : P.valuation z < 1 ↔ z⁻¹ ∉ P := by
  rw [← P.valuation_le_one_iff, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz))]

lemma iff_of_laurent_alg_hom_lem_9 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (hz : z ≠ 0) :
    (ring j).valuation z < 1 ↔ 0 < (j z).order := by
  rw [aux_iff_lem_1526 _ hz, aux_lem_23645, aux_eq_lem_15486 j hz]; omega

lemma aux_lem_3158 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z = 1) : (j z).order = 0 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have h1 : z ∈ ring j := (ring j).mem_of_valuation_le_one _ h.le
  have h2 : z⁻¹ ∈ ring j := (ring j).mem_of_valuation_le_one _ (by rw [map_inv₀, h, inv_one])
  rw [aux_lem_23645] at h1 h2; rw [aux_eq_lem_15486 j hz] at h2; omega

lemma coeff_eq_zero_of_laurent_alg_hom_lem {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z < 1) : (j z).coeff 0 = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  exact HahnSeries.coeff_eq_zero_of_lt_order ((iff_of_laurent_alg_hom_lem_9 hz).mp h)

lemma alg_hom_lt_of_laurent_lem_2 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : auxDef_1945 j x y a b) :
    (ring j).valuation (x - algebraMap κ K a) < 1 := by
  have : j (x - algebraMap κ K a) = HahnSeries.single 1 1 := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  have hz : x - algebraMap κ K a ≠ 0 := by
    intro h; rw [h, map_zero] at this
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp this.symm)
  rw [iff_of_laurent_alg_hom_lem_9 hz, this, HahnSeries.order_single one_ne_zero]; norm_num

lemma alg_hom_lt_of_laurent_lem {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : auxDef_1945 j x y a b) :
    (ring j).valuation (y - algebraMap κ K b) < 1 := by
  rcases eq_or_ne (y - algebraMap κ K b) 0 with h | hz
  · rw [h, map_zero]; exact zero_lt_one
  rw [iff_of_laurent_alg_hom_lem_9 hz]
  have hm : 0 ≤ (j (y - algebraMap κ K b)).order :=
    sub_mem (aux_lem_23645.mpr hj.2.1.ge) (alg_hom_mem_of_laurent_lem j b)
  have hc : (j (y - algebraMap κ K b)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, aux_lem_17685, HahnSeries.coeff_sub, hj.2.2.1, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have aux_sym_8036 : j (y - algebraMap κ K b) ≠ 0 := (map_ne_zero j).mpr hz
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso; apply aux_sym_8036; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc


section
variable {P : ValuationSubring K}

lemma aux_sym_2040 {z : K} (h : z ∈ P) : P.valuation z ≤ 1 := (P.valuation_le_one_iff _).mpr h

lemma alg_hom_lem_109 (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ} (hc : c ≠ 0) :
    P.valuation (algebraMap κ K c) = 1 := by
  apply le_antisymm (aux_sym_2040 (hκ c))
  have h := aux_sym_2040 (hκ c⁻¹)
  rw [map_inv₀, map_inv₀] at h
  have aux_sym_8036 : P.valuation (algebraMap κ K c) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hc)
  exact (inv_le_one₀ (zero_lt_iff.mpr aux_sym_8036)).mp h

lemma aux_eq_lem_5464 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {c : κ} (hc : c ≠ 0)
    (h : P.valuation (z - algebraMap κ K c) < 1) : P.valuation z = 1 := by
  rw [Valuation.map_eq_of_sub_lt _ (h.trans_eq (alg_hom_lem_109 hκ hc).symm), alg_hom_lem_109 hκ hc]

lemma aux_lt_lem_287 {a A : K} (ha : P.valuation a < 1) (hA : A ∈ P) : P.valuation (a * A) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (aux_sym_2040 hA)) ha

lemma aux_mem_lem_2512 {s : K} (h : s ^ 2 ∈ P) : s ∈ P := by
  rcases P.mem_or_inv_mem s with hs | hs
  · exact hs
  rcases eq_or_ne s 0 with rfl | h0
  · exact P.zero_mem
  have : s = s ^ 2 * s⁻¹ := by field_simp
  rw [this]; exact mul_mem h hs

lemma aux_lt_lem_208 {s b : K} (h : P.valuation (s ^ 2 - b ^ 2) < 1) (hs : s ∈ P) (hb : b ∈ P) :
    P.valuation (s - b) < 1 ∨ P.valuation (s + b) < 1 := by
  rw [show s ^ 2 - b ^ 2 = (s - b) * (s + b) by ring, map_mul] at h
  by_contra hc
  simp only [not_or, not_lt] at hc
  have h1 : P.valuation (s - b) = 1 := le_antisymm (aux_sym_2040 (sub_mem hs hb)) hc.1
  have h2 : P.valuation (s + b) = 1 := le_antisymm (aux_sym_2040 (add_mem hs hb)) hc.2
  rw [h1, h2, one_mul] at h; exact lt_irrefl _ h

lemma aux_sym_8037 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} (hz : z ∈ P) (p : κ[X]) :
    aeval z p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hκ c) (pow_mem hz n)

lemma alg_hom_aeval_lt_lem (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {a : κ} (h_step_7754 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (p : κ[X]) :
    P.valuation (aeval z p - algebraMap κ K (p.eval a)) < 1 := by
  obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have h := congrArg (aeval z) hr
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [h]; exact aux_lt_lem_287 hz (aux_sym_8037 hκ h_step_7754 r)

lemma alg_hom_lt_of_aeval_eval_lem (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} {p : κ[X]} (h_step_7754 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : s ^ 2 = aeval z p) (hb : b ^ 2 = p.eval a) :
    s ∈ P ∧ (P.valuation (s - algebraMap κ K b) < 1 ∨ P.valuation (s + algebraMap κ K b) < 1) := by
  have hsP : s ∈ P := aux_mem_lem_2512 (hs ▸ aux_sym_8037 hκ h_step_7754 p)
  refine ⟨hsP, aux_lt_lem_208 ?_ hsP (hκ b)⟩
  rw [← map_pow, hb, hs]; exact alg_hom_aeval_lt_lem hκ h_step_7754 hz p

lemma aux_lem_1315 (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} (h_step_7754 : z ∈ P) (hsP : s ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : P.valuation (s - algebraMap κ K b) < 1)
    (p q : κ[X]) :
    P.valuation (aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b)) < 1 := by
  have : aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b) =
      (aeval z p - algebraMap κ K (p.eval a)) + ((aeval z q - algebraMap κ K (q.eval a)) * s +
        (s - algebraMap κ K b) * algebraMap κ K (q.eval a)) := by
    simp only [map_add, map_mul]; ring
  rw [this]
  exact Valuation.map_add_lt _ (alg_hom_aeval_lt_lem hκ h_step_7754 hz p)
    (Valuation.map_add_lt _ (aux_lt_lem_287 (alg_hom_aeval_lt_lem hκ h_step_7754 hz q) hsP) (aux_lt_lem_287 hs (hκ _)))

end


def aux_sym_8061 (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) * X ^ 4 - C (18 * t ^ 2 - 12 * t + 2) * X ^ 3 +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X + C (6 * t ^ 2)

def aux_sym_8911 (t : κ) : κ[X] := C (2 * t - 2) * X - C (2 * t)

def aux_sym_1400 (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) - C (18 * t ^ 2 - 12 * t + 2) * X +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X ^ 3 + C (6 * t ^ 2) * X ^ 4

def aux_sym_6043 (t : κ) : κ[X] := C (2 * t - 2) - C (2 * t) * X

abbrev aux_sym_373 (t : κ) (x y : K) : K := aeval x (aux_sym_8061 t) + aeval x (-aux_sym_8911 t) * y

abbrev aux_sym_281 (t : κ) (x y : K) : K := aeval x (aux_sym_8061 t) + aeval x (aux_sym_8911 t) * y

lemma alg_hom_aeval_eq_lem_10 (t : κ) (x : K) : aeval x (aux_sym_104 t) = (4 * x ^ 2 - 4 * x + 3) *
    (algebraMap κ K t * (x - 1) ^ 2 + x * (x + 2)) *
      (algebraMap κ K t * ((x - 1) * (x - 3)) + x ^ 2) := by
  simp only [aux_sym_104, map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, map_one]

lemma aux_eq_lem_11661 (t : κ) : aux_sym_104 t = C (4 * t ^ 2 + 8 * t + 4) * X ^ 6 +
    C (-28 * t ^ 2 - 24 * t + 4) * X ^ 5 + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 +
    C (-106 * t ^ 2 + 28 * t + 6) * X ^ 3 + C (88 * t ^ 2 - 36 * t) * X ^ 2 +
    C (-42 * t ^ 2 + 18 * t) * X + C (9 * t ^ 2) := by
  simp only [aux_sym_104, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring

lemma coeff_eq_lem_117 (t : κ) : (aux_sym_104 t).coeff 6 = 4 * (t + 1) ^ 2 := by
  rw [aux_eq_lem_11661]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num; ring

lemma aux_sym_7629 (t : κ) (x y : K) :
    AuxNs334 (algebraMap κ K t) x y = aux_sym_373 t x y / ((algebraMap κ K t - 3) ^ 2 * x ^ 4) := by
  simp only [AuxNs334, aux_sym_373, aux_sym_8061, aux_sym_8911, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  ring

lemma aux_lem_503 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (aux_sym_104 t)) :
    aux_sym_373 t x y * aux_sym_281 t x y = (algebraMap κ K t - 3) ^ 2 * (3 * algebraMap κ K t - 1) ^ 2 * x ^ 4 *
      (x - 1) ^ 4 := by
  rw [alg_hom_aeval_eq_lem_10] at hy
  simp only [aux_sym_373, aux_sym_281, aux_sym_8061, aux_sym_8911, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  linear_combination (-((2 * algebraMap κ K t - 2) * x - 2 * algebraMap κ K t) ^ 2) * hy

lemma aux_lem_444 (t : κ) (x y : K) (hx : x ≠ 0) (ht : algebraMap κ K t - 3 ≠ 0) :
    AuxNs334 (algebraMap κ K t) x y * (algebraMap κ K t - 3) ^ 2 =
      aeval x⁻¹ (aux_sym_1400 t) + aeval x⁻¹ (-aux_sym_6043 t) * (y / x ^ 3) := by
  rw [aux_sym_7629]
  simp only [aux_sym_373, aux_sym_8061, aux_sym_8911, aux_sym_1400, aux_sym_6043, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  field_simp
  try ring

lemma aux_ne_zero_lem_593 (aux_sym_10106 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) : (12 : κ) ≠ 0 := by
  have : (12 : κ) = 2 * 6 := by norm_num
  rw [this]; exact mul_ne_zero h2 aux_sym_10106

lemma aux_decl_150 (t : κ) : (aux_sym_8061 t).eval 0 + (-aux_sym_8911 t).eval 0 * (3 * t) = 12 * t ^ 2 := by
  simp [aux_sym_8061, aux_sym_8911]; ring
lemma e2 (t : κ) : (aux_sym_8061 t).eval 0 + (aux_sym_8911 t).eval 0 * -(3 * t) = 12 * t ^ 2 := by
  simp [aux_sym_8061, aux_sym_8911]; ring
lemma aux_sym_7858 (t : κ) : (aux_sym_8061 t).eval 1 + (-aux_sym_8911 t).eval 1 * 3 = 12 := by
  simp [aux_sym_8061, aux_sym_8911]; ring
lemma aux_sym_755 (t : κ) : (aux_sym_8061 t).eval 1 + (aux_sym_8911 t).eval 1 * -3 = 12 := by
  simp [aux_sym_8061, aux_sym_8911]; ring
lemma aux_sym_6595 (t : κ) : (aux_sym_1400 t).eval 0 + (-aux_sym_6043 t).eval 0 * (2 * (t + 1)) = (t - 3) ^ 2 := by
  simp [aux_sym_1400, aux_sym_6043]; ring
lemma aux_sym_8197 (t : κ) : (aux_sym_1400 t).eval 0 + (-aux_sym_6043 t).eval 0 * -(2 * (t + 1)) = (3 * t - 1) ^ 2 := by
  simp [aux_sym_1400, aux_sym_6043]; ring


lemma aux_lem_136 (j : K →ₐ[κ] κ⸨X⸩) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (j (a * b)).order = (j a).order + (j b).order := by
  rw [map_mul]; exact HahnSeries.order_mul ((map_ne_zero j).mpr ha) ((map_ne_zero j).mpr hb)

lemma aux_lem_108 (j : K →ₐ[κ] κ⸨X⸩) (a : K) (n : ℕ) : (j (a ^ n)).order = n • (j a).order := by
  rw [map_pow, HahnSeries.order_pow]

lemma alg_hom_eq_zero_lem_20 (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : (j (algebraMap κ K c)).order = 0 := by
  rw [AlgHom.commutes, aux_lem_17685, HahnSeries.order_C]

lemma alg_hom_eq_of_laurent_lem_2 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : auxDef_1945 j x y a b) :
    (j (x - algebraMap κ K a)).order = 1 := by
  rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]

lemma lt_of_laurent_alg_hom_lem {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h0 : 0 ≤ (j z).order) (hc : (j z).coeff 0 = 0) :
    (ring j).valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero]; exact zero_lt_one
  rw [iff_of_laurent_alg_hom_lem_9 hz]
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; apply (map_ne_zero j).mpr hz; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc

lemma mem_of_laurent_alg_hom_lem_3 (j : K →ₐ[κ] κ⸨X⸩) (V : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ V)
    (hV : ∀ z ∈ V, 0 ≤ (j z).order) {z : K} (hz : 0 ≤ (j z).order) : z ∈ V := by
  by_contra hzV
  have h_step_18726 : z ≠ 0 := fun h => hzV (h ▸ V.zero_mem)
  have hw : z⁻¹ ∈ V := (V.mem_or_inv_mem z).resolve_left hzV
  have hw1 : V.valuation z⁻¹ < 1 := by rw [aux_iff_lem_1526 V (inv_ne_zero h_step_18726), inv_inv]; exact hzV
  have h_step_26621 : (j z⁻¹).order = 0 := by
    have := hV _ hw; rw [aux_eq_lem_15486 j h_step_18726] at this ⊢; omega
  have hc0 : (j z⁻¹).coeff 0 ≠ 0 := by
    rw [← h_step_26621]; exact fun h =>
      ((map_ne_zero j).mpr (inv_ne_zero h_step_18726)) (HahnSeries.coeff_order_eq_zero.mp h)
  set c := (j z⁻¹).coeff 0 with hc
  have he1 : V.valuation (z⁻¹ - algebraMap κ K c) = 1 :=
    aux_eq_lem_5464 hκ (neg_ne_zero.mpr hc0) (by rwa [map_neg, sub_neg_eq_add, sub_add_cancel])
  have he0 : z⁻¹ - algebraMap κ K c ≠ 0 := by
    intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  have hinv : (z⁻¹ - algebraMap κ K c)⁻¹ ∈ V :=
    V.mem_of_valuation_le_one _ (by rw [map_inv₀, he1, inv_one])
  have h1 := hV _ hinv
  rw [aux_eq_lem_15486 j he0] at h1
  have hm : 0 ≤ (j (z⁻¹ - algebraMap κ K c)).order :=
    sub_mem (show z⁻¹ ∈ ring j from h_step_26621.ge) (alg_hom_mem_of_laurent_lem j c)
  have hcc : (j (z⁻¹ - algebraMap κ K c)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, aux_lem_17685, HahnSeries.coeff_sub, ← hc, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have h2 := (iff_of_laurent_alg_hom_lem_9 he0).mp (lt_of_laurent_alg_hom_lem hm hcc)
  omega


lemma alg_hom_eq_of_aeval_lem_3 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (aux_sym_104 t))
    (hT : algebraMap κ K t - 3 ≠ 0) (hx : x ≠ 0) (hc : aux_sym_281 t x y ≠ 0) :
    AuxNs334 (algebraMap κ K t) x y = (3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4 / aux_sym_281 t x y := by
  rw [aux_sym_7629, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 4 hx)) hc]
  linear_combination aux_lem_503 t x y hy

lemma aux_sym_90 (t : κ) (x y : K) (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
    (aux_sym_10106 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) (aux_sym_9449 : t ≠ 0) (aux_sym_4050 : 3 * t - 1 ≠ 0)
    (aux_sym_393 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hy : y ^ 2 = aeval x (aux_sym_104 t))
    (hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (aux_sym_104 t)))
    (hi : P.valuation (x - algebraMap κ K 1) < 1 → P.valuation (y - algebraMap κ K (-3)) < 1 →
      False)
    (hj : P.valuation (x - algebraMap κ K 0) < 1 → P.valuation (y - algebraMap κ K (3 * t)) < 1 →
      False) :
    AuxNs334 (algebraMap κ K t) x y ∈ P ∧ (AuxNs334 (algebraMap κ K t) x y)⁻¹ ∈ P := by
  have eT : algebraMap κ K t - 3 = algebraMap κ K (t - 3) := by rw [map_sub, map_ofNat]
  have h_step_53801 : 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) := by
    rw [map_sub, map_mul, map_ofNat, map_one]
  have hT : algebraMap κ K t - 3 ≠ 0 := by rw [eT]; exact (_root_.map_ne_zero _).mpr aux_sym_393
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by rw [h_step_53801]; exact (_root_.map_ne_zero _).mpr aux_sym_4050
  have h_step_29664 : P.valuation (algebraMap κ K t - 3) = 1 := by rw [eT]; exact alg_hom_lem_109 hκ aux_sym_393
  have h_step_22096 : P.valuation (3 * algebraMap κ K t - 1) = 1 := by rw [h_step_53801]; exact alg_hom_lem_109 hκ aux_sym_4050
  have hN := aux_lem_503 t x y hy
  have aux_sym_8200 : aux_sym_373 t x y * aux_sym_281 t x y ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  have hcon : aux_sym_281 t x y ≠ 0 := right_ne_zero_of_mul aux_sym_8200
  have hc1 := alg_hom_eq_of_aeval_lem_3 t x y hy hT hx0 hcon
  have aux_sym_514 : (AuxNs334 (algebraMap κ K t) x y)⁻¹ =
      (algebraMap κ K t - 3) ^ 2 * x ^ 4 / aux_sym_373 t x y := by rw [aux_sym_7629, inv_div]
  have hc3 : (AuxNs334 (algebraMap κ K t) x y)⁻¹ =
      aux_sym_281 t x y / ((3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4) := by rw [hc1, inv_div]
  have h_step_13802 : algebraMap κ K t ∈ P := hκ t
  by_cases hxP : x ∈ P
  · have h_step_49800 : y ∈ P := aux_mem_lem_2512 (hy ▸ aux_sym_8037 hκ hxP _)
    have aux_sym_6048 : aux_sym_373 t x y ∈ P := add_mem (aux_sym_8037 hκ hxP _) (mul_mem (aux_sym_8037 hκ hxP _) h_step_49800)
    have h_step_40279 : aux_sym_281 t x y ∈ P := add_mem (aux_sym_8037 hκ hxP _) (mul_mem (aux_sym_8037 hκ hxP _) h_step_49800)
    have h_step_53376 : x - 1 ∈ P := sub_mem hxP P.one_mem
    constructor
    · rcases (aux_sym_2040 hxP).lt_or_eq with hlt | heq
      · have h_step_54125 : P.valuation (x - algebraMap κ K 0) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := alg_hom_lt_of_aeval_eval_lem hκ hxP h_step_54125 hy (b := 3 * t) (by simp [aux_sym_104]; ring)
        rcases hb with hb | hb
        · exact (hj h_step_54125 hb).elim
        · have hb' : P.valuation (y - algebraMap κ K (-(3 * t))) <   1 := by
            rwa [map_neg, sub_neg_eq_add]
          have := aux_lem_1315 hκ hxP h_step_49800 h_step_54125 hb' (aux_sym_8061 t) (aux_sym_8911 t)
          rw [e2] at this
          have aux_sym_6589 := aux_eq_lem_5464 hκ (mul_ne_zero (aux_ne_zero_lem_593 aux_sym_10106 h2) (pow_ne_zero 2 aux_sym_9449)) this
          rw [hc1]; apply P.mem_of_valuation_le_one; rw [map_div₀,   aux_sym_6589, div_one]
          exact aux_sym_2040 (mul_mem (pow_mem (sub_mem (mul_mem (ofNat_mem P 3) h_step_13802) P.one_mem) 2)
            (pow_mem h_step_53376 4))
      · rw [aux_sym_7629]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, h_step_29664, heq]; simpa using aux_sym_2040 aux_sym_6048
    · rcases (aux_sym_2040 h_step_53376).lt_or_eq with hlt | heq
      · have h_step_7377 : P.valuation (x - algebraMap κ K 1) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := alg_hom_lt_of_aeval_eval_lem hκ hxP h_step_7377 hy (b := 3) (by simp [aux_sym_104]; norm_num)
        rcases hb with hb | hb
        · have := aux_lem_1315 hκ hxP h_step_49800 h_step_7377 hb (aux_sym_8061 t) (-aux_sym_8911 t)
          rw [aux_sym_7858] at this
          have aux_sym_6589 := aux_eq_lem_5464 hκ (aux_ne_zero_lem_593 aux_sym_10106 h2) this
          rw [aux_sym_514]; apply P.mem_of_valuation_le_one; rw [map_div₀, aux_sym_6589, div_one]
          exact aux_sym_2040 (mul_mem (pow_mem (sub_mem h_step_13802 (ofNat_mem P 3)) 2) (pow_mem hxP 4))
        · exact (hi h_step_7377 (by rwa [map_neg, sub_neg_eq_add])).elim
      · rw [hc3]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, h_step_22096, heq]; simpa using aux_sym_2040 h_step_40279
  · have hu : x⁻¹ ∈ P := (P.mem_or_inv_mem x).resolve_left hxP
    have hu1 : P.valuation (x⁻¹ - algebraMap κ K 0) < 1 := by
      rw [map_zero, sub_zero, aux_iff_lem_1526 P (inv_ne_zero hx0), inv_inv]; exact hxP
    have aux_sym_989 : (2 * (t + 1)) ^ 2 = (reflect 6 (aux_sym_104 t)).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), coeff_eq_lem_117]; ring
    obtain ⟨hwP, hb⟩ := alg_hom_lt_of_aeval_eval_lem hκ hu hu1 hw aux_sym_989
    have hinf := aux_lem_444 t x y hx0 hT
    have key : P.valuation (AuxNs334 (algebraMap κ K t) x y) = 1 := by
      have aux_sym_3543 : P.valuation ((algebraMap κ K t - 3) ^ 2) = 1 := by rw [map_pow, h_step_29664, one_pow]
      rcases hb with hb | hb
      · have := aux_lem_1315 hκ hu hwP hu1 hb (aux_sym_1400 t) (-aux_sym_6043 t)
        rw [aux_sym_6595, ← hinf] at this
        have h := aux_eq_lem_5464 hκ (pow_ne_zero 2 aux_sym_393) this
        rwa [map_mul, aux_sym_3543, mul_one] at h
      · have hb' : P.valuation (y / x ^ 3 - algebraMap κ K (-(2 * (t + 1)))) < 1 := by
          rwa [map_neg, sub_neg_eq_add]
        have := aux_lem_1315 hκ hu hwP hu1 hb' (aux_sym_1400 t) (-aux_sym_6043 t)
        rw [aux_sym_8197, ← hinf] at this
        have h := aux_eq_lem_5464 hκ (pow_ne_zero 2 aux_sym_4050) this
        rwa [map_mul, aux_sym_3543, mul_one] at h
    exact ⟨P.mem_of_valuation_le_one _ key.le,
      P.mem_of_valuation_le_one _ (by rw [map_inv₀, key, inv_one])⟩


lemma aux_sym_6316 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : auxDef_1945 j x y a b) : x ∈ ring j := by
  have : x = (x - algebraMap κ K a) + algebraMap κ K a := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (alg_hom_lt_of_laurent_lem_2 hj).le) (alg_hom_mem_of_laurent_lem j a)

lemma aux_sym_5524 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : auxDef_1945 j x y a b) : y ∈ ring j := by
  have : y = (y - algebraMap κ K b) + algebraMap κ K b := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (alg_hom_lt_of_laurent_lem hj).le) (alg_hom_mem_of_laurent_lem j b)

lemma aux_lem_8521 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (aux_sym_104 t)) (aux_sym_4050 : 3 * t - 1 ≠ 0)
    (aux_sym_393 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) : aux_sym_373 t x y ≠ 0 ∧ aux_sym_281 t x y ≠ 0 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr aux_sym_393
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by
    rw [show 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) by
      rw [map_sub, map_mul, map_ofNat, map_one]]
    exact (_root_.map_ne_zero _).mpr aux_sym_4050
  have aux_sym_8200 : aux_sym_373 t x y * aux_sym_281 t x y ≠ 0 := by
    rw [aux_lem_503 t x y hy]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  exact ⟨left_ne_zero_of_mul aux_sym_8200, right_ne_zero_of_mul aux_sym_8200⟩

lemma alg_hom_eq_of_laurent_aeval_lem (t : κ) (x y : K) (i : K →ₐ[κ] κ⸨X⸩) (hi : auxDef_1945 i x y 1 (-3)) (aux_sym_10106 : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (aux_sym_4050 : 3 * t - 1 ≠ 0) (aux_sym_393 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0)
    (hy : y ^ 2 = aeval x (aux_sym_104 t)) : (i (AuxNs334 (algebraMap κ K t) x y)).order = 4 := by
  have hcon := (aux_lem_8521 t x y hy aux_sym_4050 aux_sym_393 hx0 hx1).2
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr aux_sym_393
  have := aux_lem_1315 (alg_hom_mem_of_laurent_lem i) (aux_sym_6316 hi) (aux_sym_5524 hi) (alg_hom_lt_of_laurent_lem_2 hi) (alg_hom_lt_of_laurent_lem hi) (aux_sym_8061 t) (aux_sym_8911 t)
  rw [aux_sym_755] at this
  have aux_sym_6589 := aux_lem_3158 (aux_eq_lem_5464 (alg_hom_mem_of_laurent_lem i) (aux_ne_zero_lem_593 aux_sym_10106 h2) this)
  have hc : AuxNs334 (algebraMap κ K t) x y =
      algebraMap κ K ((3 * t - 1) ^ 2) * (x - algebraMap κ K 1) ^ 4 * (aux_sym_281 t x y)⁻¹ := by
    rw [alg_hom_eq_of_aeval_lem_3 t x y hy hT hx0 hcon]
    simp only [map_pow, map_sub, map_mul, map_ofNat, map_one]
    ring
  have h_step_7377 : x - algebraMap κ K 1 ≠ 0 := by rwa [map_one]
  rw [hc, aux_lem_136 i (mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 aux_sym_4050))
    (pow_ne_zero 4 h_step_7377)) (inv_ne_zero hcon), aux_lem_136 i ((_root_.map_ne_zero _).mpr
    (pow_ne_zero 2 aux_sym_4050)) (pow_ne_zero 4 h_step_7377), aux_eq_lem_15486 i hcon, aux_lem_108, alg_hom_eq_zero_lem_20, alg_hom_eq_of_laurent_lem_2 hi, aux_sym_6589]
  norm_num

lemma alg_hom_eq_of_laurent_lem (t : κ) (x y : K) (j : K →ₐ[κ] κ⸨X⸩) (hj : auxDef_1945 j x y 0 (3 * t)) (aux_sym_10106 : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (aux_sym_9449 : t ≠ 0) (aux_sym_393 : t - 3 ≠ 0) (hx0 : x ≠ 0) :
    (j (AuxNs334 (algebraMap κ K t) x y)).order = -4 := by
  have := aux_lem_1315 (alg_hom_mem_of_laurent_lem j) (aux_sym_6316 hj) (aux_sym_5524 hj) (alg_hom_lt_of_laurent_lem_2 hj) (alg_hom_lt_of_laurent_lem hj) (aux_sym_8061 t) (-aux_sym_8911 t)
  rw [aux_decl_150] at this
  have h_step_51869 : (ring j).valuation (aux_sym_373 t x y) = 1 :=
    aux_eq_lem_5464 (alg_hom_mem_of_laurent_lem j) (mul_ne_zero (aux_ne_zero_lem_593 aux_sym_10106 h2) (pow_ne_zero 2 aux_sym_9449)) this
  have hnum : aux_sym_373 t x y ≠ 0 := fun h => by rw [h, map_zero] at h_step_51869; exact zero_ne_one h_step_51869
  have aux_sym_6589 := aux_lem_3158 h_step_51869
  have hc0 : algebraMap κ K ((t - 3) ^ 2) ≠ 0 := (_root_.map_ne_zero _).mpr (pow_ne_zero 2 aux_sym_393)
  have hx' : x - algebraMap κ K 0 ≠ 0 := by rwa [map_zero, sub_zero]
  have hD : algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4 ≠ 0 :=
    mul_ne_zero hc0 (pow_ne_zero 4 hx')
  have hc : AuxNs334 (algebraMap κ K t) x y =
      aux_sym_373 t x y * (algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4)⁻¹ := by
    rw [aux_sym_7629, div_eq_mul_inv]
    simp only [map_pow, map_sub, map_ofNat, map_zero, sub_zero]
  rw [hc, aux_lem_136 j hnum (inv_ne_zero hD), aux_eq_lem_15486 j hD, aux_lem_136 j hc0 (pow_ne_zero 4 hx'),
    alg_hom_eq_zero_lem_20, aux_lem_108, alg_hom_eq_of_laurent_lem_2 hj, aux_sym_6589]
  norm_num


lemma alg_hom_coeff_eq_zero_of_laurent_lem (t : κ) (x y : K) (q : K →ₐ[κ] κ⸨X⸩) (hq : auxDef_1945 q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (aux_sym_393 : t - 3 ≠ 0) (hx0 : x ≠ 0) : (q (AuxNs334 (algebraMap κ K t) x y)).order = 0 ∧
      (q (AuxNs334 (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr aux_sym_393
  have hinf := aux_lem_444 t x y hx0 hT
  have := aux_lem_1315 (alg_hom_mem_of_laurent_lem q) (aux_sym_6316 hq) (aux_sym_5524 hq) (alg_hom_lt_of_laurent_lem_2 hq) (alg_hom_lt_of_laurent_lem hq) (aux_sym_1400 t) (-aux_sym_6043 t)
  rw [aux_sym_6595, ← hinf] at this
  have h1 : (ring q).valuation (AuxNs334 (algebraMap κ K t) x y - algebraMap κ K 1) < 1 := by
    have e : AuxNs334 (algebraMap κ K t) x y - algebraMap κ K 1 = (AuxNs334 (algebraMap κ K t) x y *
        (algebraMap κ K t - 3) ^ 2 - algebraMap κ K ((t - 3) ^ 2)) *
          algebraMap κ K ((t - 3) ^ 2)⁻¹ := by
      rw [map_inv₀]; simp only [map_pow, map_sub, map_ofNat, map_one]; field_simp
    rw [e]; exact aux_lt_lem_287 this (alg_hom_mem_of_laurent_lem q _)
  have aux_sym_6589 := aux_eq_lem_5464 (alg_hom_mem_of_laurent_lem q) one_ne_zero h1
  refine ⟨aux_lem_3158 aux_sym_6589, ?_⟩
  have := coeff_eq_zero_of_laurent_alg_hom_lem h1
  rw [map_sub, AlgHom.commutes, aux_lem_17685, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at this
  exact this

lemma aux_lem_14515 (x g : K)
    (hg : ∀ V : ValuationSubring K, (∀ a, algebraMap κ K a ∈ V) → x ∈ V → g ∈ V) :
    IsIntegral (Algebra.adjoin κ {x}) g := by
  have hmem :
      g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ K) ∪ {x})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hg V (fun a => hV (Or.inl ⟨a, rfl⟩)) (hV (Or.inr rfl))
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

lemma aeval_eq_of_poly_lem_31 {x : K} (hx : x ≠ 0) (f : κ[X]) {N : ℕ} (hf : f.natDegree ≤ N) :
    aeval x⁻¹ (reflect N f) = aeval x f * x⁻¹ ^ N := by
  let _ := invertibleOfNonzero hx
  have := eval₂_reflect_mul_pow (algebraMap κ K) x N f hf
  rw [invOf_eq_inv] at this
  simp only [aeval_def]
  rw [← this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

lemma aux_sym_5169 (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ}
    (h : P.valuation (algebraMap κ K c) < 1) : c = 0 := by
  by_contra hc; rw [alg_hom_lem_109 hκ hc] at h; exact lt_irrefl _ h

lemma coeff_eq_zero_of_poly_laurent_lem (x y h : K) (Q : K →ₐ[κ] κ⸨X⸩) (b : κ) (hQ : auxDef_1945 Q x⁻¹ (y / x ^ 3) 0 b)
    (hx0 : x ≠ 0) (aux_sym_7731 : h ∈ ring Q) (p qq : κ[X]) (hpq : h * x ^ 2 = aeval x p + aeval x qq * y)
    (k : ℕ) (hp : p.natDegree ≤ k + 3) (hq : qq.natDegree ≤ k) :
    p.coeff (k + 3) + qq.coeff k * b = 0 := by
  have hκ := alg_hom_mem_of_laurent_lem Q
  have e : h * x⁻¹ ^ (k + 1) =
      aeval x⁻¹ (reflect (k + 3) p) + aeval x⁻¹ (reflect k qq) * (y / x ^ 3) := by
    rw [aeval_eq_of_poly_lem_31 hx0 p hp, aeval_eq_of_poly_lem_31 hx0 qq hq, div_eq_mul_inv, ← inv_pow]
    have h_step_54074 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination x⁻¹ ^ (k + 3) * hpq - h * x⁻¹ ^ (k + 1) * (1 + x * x⁻¹) * h_step_54074
  have h1 : (ring Q).valuation (h * x⁻¹ ^ (k + 1)) < 1 := by
    rw [show h * x⁻¹ ^ (k + 1) = (x⁻¹ - algebraMap κ K 0) * (x⁻¹ ^ k * h) by
      rw [map_zero, sub_zero]; ring]
    exact aux_lt_lem_287 (alg_hom_lt_of_laurent_lem_2 hQ) (mul_mem (pow_mem (aux_sym_6316 hQ) k) aux_sym_7731)
  have h2 := aux_lem_1315 hκ (aux_sym_6316 hQ) (aux_sym_5524 hQ) (alg_hom_lt_of_laurent_lem_2 hQ) (alg_hom_lt_of_laurent_lem hQ) (reflect (k + 3) p) (reflect k qq)
  rw [← e] at h2
  have h3 := Valuation.map_sub_lt _ h1 h2
  rw [sub_sub_cancel] at h3
  have h4 := aux_sym_5169 _ hκ h3
  simpa [← coeff_zero_eq_eval_zero, coeff_reflect] using h4


lemma aux_sym_10411 (t : κ) (x y : K) (j j' q q' : K →ₐ[κ] κ⸨X⸩) (hj : auxDef_1945 j x y 0 (3 * t))
    (hj' : auxDef_1945 j' x y 0 (-(3 * t))) (hq : auxDef_1945 q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (hq' : auxDef_1945 q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1)))) (aux_sym_10106 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0)
    (aux_sym_9449 : t ≠ 0) (aux_sym_799 : t + 1 ≠ 0) (hx0 : x ≠ 0)
    (hnorm : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f →
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    (h : K) (hoff : laurentAlgHomDef_5 j h) : (j h).order ≠ -1 ∧ (j h).order ≠ -2 := by
  suffices H : -2 ≤ (j h).order → (j h).order < 0 → False by
    constructor <;> intro e <;> exact H (by omega) (by omega)
  intro hlo hhi
  have h_step_30343 : (j x).order = 1 := by simpa using alg_hom_eq_of_laurent_lem_2 hj
  have h_step_16010 : (j x⁻¹).order = -1 := by rw [aux_eq_lem_15486 j hx0, h_step_30343]
  have aux_sym_8602 : h ≠ 0 := by rintro rfl; simp at hhi
  have hint : IsIntegral (Algebra.adjoin κ {x}) (h * x ^ 2) := by
    apply aux_lem_14515
    intro V h_step_11883 hxV
    by_cases hex : ∃ z ∈ V, (j z).order < 0
    · exact mul_mem (hoff V h_step_11883 hex) (pow_mem hxV 2)
    · simp only [not_exists, not_and, not_lt] at hex
      apply mem_of_laurent_alg_hom_lem_3 j V h_step_11883 hex
      rw [aux_lem_136 j aux_sym_8602 (pow_ne_zero 2 hx0), aux_lem_108, h_step_30343]; simp; omega
  obtain ⟨p, qq, hpq⟩ := hnorm _ hint
  have h_step_22809 : ∀ Q : K →ₐ[κ] κ⸨X⸩, ∀ b, auxDef_1945 Q x⁻¹ (y / x ^ 3) 0 b → h ∈ ring Q := fun Q b hQ =>
    hoff (ring Q) (alg_hom_mem_of_laurent_lem Q) ⟨x⁻¹, aux_sym_6316 hQ, by rw [h_step_16010]; norm_num⟩
  set k := max (p.natDegree - 3) qq.natDegree with hk
  have hp : p.natDegree ≤ k + 3 := by omega
  have aux_sym_5010 : qq.natDegree ≤ k := le_max_right _ _
  have c1 := coeff_eq_zero_of_poly_laurent_lem x y h q _ hq hx0 (h_step_22809 q _ hq) p qq hpq k hp aux_sym_5010
  have c2 := coeff_eq_zero_of_poly_laurent_lem x y h q' _ hq' hx0 (h_step_22809 q' _ hq') p qq hpq k hp aux_sym_5010
  have h_step_51432 : qq.coeff k = 0 := by
    have : qq.coeff k * (2 * (2 * (t + 1))) = 0 := by linear_combination c1 - c2
    rcases mul_eq_zero.mp this with e | e
    · exact e
    · exact absurd e (mul_ne_zero h2 (mul_ne_zero h2 aux_sym_799))
  have hpk : p.coeff (k + 3) = 0 := by rw [h_step_51432, zero_mul, add_zero] at c1; exact c1
  have h_step_55426 : qq = 0 := by
    by_contra aux_sym_2439
    rcases le_or_gt (p.natDegree - 3) qq.natDegree with hle | hlt
    · have : k = qq.natDegree := max_eq_right hle
      rw [this] at h_step_51432; exact aux_sym_2439 (leadingCoeff_eq_zero.mp h_step_51432)
    · have aux_sym_9068 : k + 3 = p.natDegree := by have := max_eq_left hlt.le; omega
      rw [aux_sym_9068] at hpk
      have hp0 := leadingCoeff_eq_zero.mp hpk
      rw [hp0, natDegree_zero] at hlt; omega
  have hp2 : p.natDegree ≤ 2 := by
    by_contra hgt
    have aux_sym_9068 : k + 3 = p.natDegree := by rw [h_step_55426, natDegree_zero] at hk; omega
    rw [aux_sym_9068] at hpk
    have hp0 := leadingCoeff_eq_zero.mp hpk
    rw [hp0, natDegree_zero] at hgt; omega
  rw [h_step_55426, map_zero, zero_mul, add_zero] at hpq
  have hpe : aeval x p = algebraMap κ K (p.coeff 0) +
      x * (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2)) := by
    conv_lhs => rw [as_sum_range' p 3 (by omega)]
    simp [Finset.sum_range_succ, aeval_monomial]; ring
  have hpq' := hpq.trans hpe
  have hyv : (ring j').valuation (y - algebraMap κ K (3 * t)) = 1 := by
    apply aux_eq_lem_5464 (alg_hom_mem_of_laurent_lem j') (c := -(6 * t)) (neg_ne_zero.mpr (mul_ne_zero aux_sym_10106 aux_sym_9449))
    have := alg_hom_lt_of_laurent_lem hj'
    convert this using 2
    simp only [map_neg, map_mul, map_ofNat]; ring
  have h_step_48803 : y - algebraMap κ K (3 * t) ≠ 0 := fun e => by
    rw [e, map_zero] at hyv; exact zero_ne_one hyv
  have hjm : h ∈ ring j' := hoff (ring j') (alg_hom_mem_of_laurent_lem j') ⟨(y - algebraMap κ K (3 * t))⁻¹,
    (ring j').mem_of_valuation_le_one _ (by rw [map_inv₀, hyv, inv_one]),
    by rw [aux_eq_lem_15486 j h_step_48803]; have := (iff_of_laurent_alg_hom_lem_9 h_step_48803).mp (alg_hom_lt_of_laurent_lem hj); omega⟩
  have hxs : (ring j').valuation (x - algebraMap κ K 0) < 1 := alg_hom_lt_of_laurent_lem_2 hj'
  have hxP := aux_sym_6316 hj'
  have hκ := alg_hom_mem_of_laurent_lem j'
  have hxz : x - algebraMap κ K 0 = x := by rw [map_zero, sub_zero]
  have hc0 : p.coeff 0 = 0 := by
    apply aux_sym_5169 (ring j') hκ
    have e : algebraMap κ K (p.coeff 0) = (x - algebraMap κ K 0) *
        (x * h - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) := by
      rw [hxz]; linear_combination -hpq'
    rw [e]
    exact aux_lt_lem_287 hxs (sub_mem (mul_mem hxP hjm) (add_mem (hκ _) (mul_mem hxP (hκ _))))
  rw [hc0, map_zero, zero_add] at hpq'
  have hc1 : p.coeff 1 = 0 := by
    apply aux_sym_5169 (ring j') hκ
    have h' : x * (h * x - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) = 0 := by
      linear_combination hpq'
    have h'' := (mul_eq_zero.mp h').resolve_left hx0
    have e : algebraMap κ K (p.coeff 1) =
        (x - algebraMap κ K 0) * (h - algebraMap κ K (p.coeff 2)) := by
      rw [hxz]; linear_combination -h''
    rw [e]; exact aux_lt_lem_287 hxs (sub_mem hjm (hκ _))
  rw [hc1, map_zero, zero_add] at hpq'
  have h_step_15177 : h = algebraMap κ K (p.coeff 2) := by
    have : x ^ 2 * (h - algebraMap κ K (p.coeff 2)) = 0 := by linear_combination hpq'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0))
  rw [h_step_15177, alg_hom_eq_zero_lem_20] at hhi; exact lt_irrefl _ hhi


theorem aux_decl_21 (aux_sym_5945 : AuxStruct230) (pop : auxDef_5635) (t : κ) (x y : K)
    (ht : 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0) (hH : AuxNs1564 (aux_sym_104 t) x y) :
    (∃ i j : K →ₐ[κ] κ⸨X⸩, laurentAlgHomDef_6 i j 4 (AuxNs334 (algebraMap κ K t) x y) ∧
      ∀ h, laurentAlgHomDef_5 j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧
      ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧ (q (AuxNs334 (algebraMap κ K t) x y)).order = 0 ∧
        (q (AuxNs334 (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have aux_sym_10106 : (6 : κ) ≠ 0 := left_ne_zero_of_mul ht
  have hc := right_ne_zero_of_mul ht
  have aux_sym_393 : t - 3 ≠ 0 := right_ne_zero_of_mul hc
  have hc' := left_ne_zero_of_mul hc
  have aux_sym_4050 : 3 * t - 1 ≠ 0 := right_ne_zero_of_mul hc'
  have aux_sym_1661 := left_ne_zero_of_mul hc'
  have aux_sym_799 : t + 1 ≠ 0 := right_ne_zero_of_mul aux_sym_1661
  have aux_sym_9449 : t ≠ 0 := left_ne_zero_of_mul aux_sym_1661
  have h2 : (2 : κ) ≠ 0 := by
    intro e; apply aux_sym_10106; rw [show (6 : κ) = 2 * 3 by norm_num, e, zero_mul]
  have h3 : (3 : κ) ≠ 0 := by
    intro e; apply aux_sym_10106; rw [show (6 : κ) = 2 * 3 by norm_num, e, mul_zero]
  have good := (aux_sym_5945.fld_930 κ t aux_sym_10106).1 hc
  have hsep := good.2.1
  have h_step_47511 : 0 < (aux_sym_104 t).natDegree := by rw [good.2.2.1]; norm_num
  have aux_sym_6886 := aux_sym_5945.fld_596 κ K (aux_sym_104 t) x y h2 hsep h_step_47511 hH
  have rev := aux_sym_5945.reverse κ K 2 (aux_sym_104 t) good
  have h_step_47210 := rev.2.2 x y hH
  have h_step_9449 := aux_sym_5945.fld_596 κ K _ _ _ h2 rev.1 rev.2.1 h_step_47210
  have aux_sym_9307 := aux_sym_5945.normal κ K (aux_sym_104 t) x y h2 hsep h_step_47511 hH
  have hx0 : x ≠ 0 := by rintro rfl; exact hH.1 isAlgebraic_zero
  have hx1 : x - 1 ≠ 0 := by
    intro e; apply hH.1; rw [sub_eq_zero.mp e]; exact isAlgebraic_one
  have hy := hH.2.1
  have hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (aux_sym_104 t)) := h_step_47210.2.1
  have aux_sym_989 : ∀ s : κ, s ^ 2 = (2 * (t + 1)) ^ 2 →
      s ^ 2 = (reflect (2 * 2 + 2) (aux_sym_104 t)).eval 0 := by
    intro s hs
    show _ = (reflect 6 (aux_sym_104 t)).eval 0
    rw [hs, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), coeff_eq_lem_117]; ring
  obtain ⟨i, hi⟩ := aux_sym_6886 1 (-3) (neg_ne_zero.mpr h3) (by simp [aux_sym_104]; norm_num)
  obtain ⟨j, hj⟩ := aux_sym_6886 0 (3 * t) (mul_ne_zero h3 aux_sym_9449) (by simp [aux_sym_104]; ring)
  obtain ⟨j', hj'⟩ :=
    aux_sym_6886 0 (-(3 * t)) (neg_ne_zero.mpr (mul_ne_zero h3 aux_sym_9449)) (by simp [aux_sym_104]; ring)
  obtain ⟨q, hq⟩ := h_step_9449 0 (2 * (t + 1)) (mul_ne_zero h2 aux_sym_799) (aux_sym_989 _ rfl)
  obtain ⟨q', hq'⟩ :=
    h_step_9449 0 (-(2 * (t + 1))) (neg_ne_zero.mpr (mul_ne_zero h2 aux_sym_799)) (aux_sym_989 _ (by ring))
  have hq3 : auxDef_1945 q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)) := hq
  have h_step_34937 : auxDef_1945 q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1))) := hq'
  have aux_sym_9392 := pop κ K (aux_sym_104 t) x y h2 hsep h_step_47511 hH
  have hoff := fun (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
      (hPi : ∃ z ∈ P, (i z).order < 0) (h_step_48230 : ∃ z ∈ P, (j z).order < 0) =>
    aux_sym_90 t x y P hκ aux_sym_10106 h2 aux_sym_9449 aux_sym_4050 aux_sym_393 hx0 hx1 hy hw
      (fun h1 h_step_48525 => by
        obtain ⟨z, hz, hlt⟩ := hPi
        exact absurd (aux_sym_9392 i 1 (-3) hi P hκ h1 h_step_48525 z hz) (not_le.mpr hlt))
      (fun h1 h_step_48525 => by
        obtain ⟨z, hz, hlt⟩ := h_step_48230
        exact absurd (aux_sym_9392 j 0 (3 * t) hj P hκ h1 h_step_48525 z hz) (not_le.mpr hlt))
  refine ⟨⟨i, j, ⟨⟨_, alg_hom_eq_of_laurent_lem_2 hi⟩, ⟨_, alg_hom_eq_of_laurent_lem_2 hj⟩, by norm_num, ?_, ?_,
    fun P hκ hPi h_step_48230 => (hoff P hκ hPi h_step_48230).1, fun P hκ hPi h_step_48230 => (hoff P hκ hPi h_step_48230).2⟩,
    fun h hh => aux_sym_10411 t x y j j' q q' hj hj' hq3 h_step_34937 aux_sym_10106 h2 aux_sym_9449 aux_sym_799 hx0
      (fun f hf => (aux_sym_9307.2.2 f).2.mp hf) h hh⟩, q, ⟨_, alg_hom_eq_of_laurent_lem_2 hq⟩,
    (alg_hom_coeff_eq_zero_of_laurent_lem t x y q hq3 aux_sym_393 hx0).1, (alg_hom_coeff_eq_zero_of_laurent_lem t x y q hq3 aux_sym_393 hx0).2⟩
  · rw [alg_hom_eq_of_laurent_aeval_lem t x y i hi aux_sym_10106 h2 aux_sym_4050 aux_sym_393 hx0 hx1 hy]; norm_num
  · rw [alg_hom_eq_of_laurent_lem t x y j hj aux_sym_10106 h2 aux_sym_9449 aux_sym_393 hx0]; norm_num

end AuxNs6823

theorem aux_lem_8367 : auxDef_4568 := by
  intro aux_sym_5945 pop κ K _ _ _ t x y ht hH
  exact AuxNs6823.aux_decl_21 aux_sym_5945 pop t x y ht hH

end aux_sym_5167.aux_sym_7962.AuxNs1254
