module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

namespace AuxNs2152

section h_step_38747
variable {K L : Type} [Field K] [Field L]

theorem aux_sym_59 (O : ValuationSubring K) (z : K) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [← ValuationSubring.valuation_le_one_iff, not_le,
      Valuation.one_lt_val_iff _ (inv_ne_zero hz),
      inv_inv]
    simp [hz]

theorem aux_iff_lem_52 (O : ValuationSubring K) (z : K) :
    O.valuation z = 1 ↔ z ∈ O ∧ ¬ O.valuation z < 1 := by
  rw [← ValuationSubring.valuation_le_one_iff, not_lt, le_antisymm_iff]

variable {O : ValuationSubring K} {O' : ValuationSubring L} {g : K →+* L}

theorem aux_iff_lem_1553 (h : O'.comap g = O) (z : K) : O'.valuation (g z) < 1 ↔ O.valuation z < 1 := by
  rw [aux_sym_59, aux_sym_59, ← h, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem iff_of_comap_lem (h : O'.comap g = O) (z : K) : O'.valuation (g z) = 1 ↔ O.valuation z = 1 := by
  rw [aux_iff_lem_52, aux_iff_lem_52, aux_iff_lem_1553 h, ← h, ValuationSubring.mem_comap]

theorem aux_ne_lem_3 (h : O'.comap g = O) (hO : O ≠ ⊤) : O' ≠ ⊤ := by
  rintro rfl
  apply hO
  rw [← h]
  ext z
  simp

theorem aux_lt_lem_194 {x y : K} (hx : O.valuation x < 1) (hy : O.valuation y < 1) :
    O.valuation (x - y) < 1 := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem aux_lt_lem_24 {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).mpr hx)) hy

theorem mem_of_poly_lem_8 (p : K[X]) (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ O) {z : K}
    (hz : p.eval z = 0) :
    z ∈ O := by
  have hl : p ∈ lifts (algebraMap O K) := (lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have hi : IsIntegral O z := ⟨q, hm, by rw [← eval_map, hq, hz]⟩
  obtain ⟨r, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).mp hi
  exact r.2

end h_step_38747

section AuxNs4657
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {O : ValuationSubring K}

theorem aux_mem_lem_2164 {z : K} (hz : aux_sym_311 O z) : z ∈ O := by
  have := hz X X_ne_zero
  rw [aeval_X] at this
  rw [← ValuationSubring.valuation_le_one_iff]
  exact this.le

theorem aux_mem_lem_2554 {z : K} (hz : aux_sym_311 O z) (q : ℚ) : (q : K) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have := hz (C q) (C_ne_zero.mpr hq)
    rw [aeval_C, eq_ratCast] at this
    rw [← ValuationSubring.valuation_le_one_iff]
    exact this.le

theorem of_ring_hom_comap_lem {O' : ValuationSubring L} {g : K →+* L} (h : O'.comap g = O) {x : K}
    (hx : aux_sym_311 O' (g x)) : aux_sym_311 O x := fun p hp => by
  have := hx p hp
  rwa [show aeval (g x) p = g (aeval x p) from aeval_algHom_apply g.toRatAlgHom x p,
    iff_of_comap_lem h] at this

def algHomSubalgebraDef_6 (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => (eq_ratCast (algebraMap ℚ K) q).symm ▸ hq q }

theorem eq_of_alg_hom_lem_277 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (G : aux_sym_3199) : aevalAeval (φ x) (φ y) G = φ (aevalAeval x y G) := by
  have : (aevalAeval (φ x) (φ y) : aux_sym_3199 →ₐ[ℚ] B) = φ.comp (aevalAeval x y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this G)

theorem aux_sym_8037 (hq : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : x ∈ O) (p : ℚ[X]) : aeval x p ∈ O := by
  have h : aeval x p = (algHomSubalgebraDef_6 O hq).val (aeval (⟨x, hx⟩ : algHomSubalgebraDef_6 O hq) p) :=
    aeval_algHom_apply (algHomSubalgebraDef_6 O hq).val (⟨x, hx⟩ : algHomSubalgebraDef_6 O hq) p
  rw [h]
  exact (aeval (⟨x, hx⟩ : algHomSubalgebraDef_6 O hq) p).2

theorem aux_mem_lem_189 (P : AuxNs1909 K) (hq : ∀ q : ℚ, (q : K) ∈ O) (hx : P.x ∈ O) (hy : P.y ∈ O) (G : aux_sym_3199) :
    P.aux_sym_262 G ∈ O := by
  have h : P.aux_sym_262 G =
      (algHomSubalgebraDef_6 O hq).val (aevalAeval (⟨P.x, hx⟩ : algHomSubalgebraDef_6 O hq) ⟨P.y, hy⟩ G) :=
    eq_of_alg_hom_lem_277 (algHomSubalgebraDef_6 O hq).val ⟨P.x, hx⟩ ⟨P.y, hy⟩ G
  rw [h]
  exact (aevalAeval (⟨P.x, hx⟩ : algHomSubalgebraDef_6 O hq) ⟨P.y, hy⟩ G).2

theorem eq_of_ring_hom_lem_264 {P : AuxNs1909 K} {P' : AuxNs1909 L} (g : K →+* L) (hx : P'.x = g P.x) (hy : P'.y = g P.y)
    (G : aux_sym_3199) : P'.aux_sym_262 G = g (P.aux_sym_262 G) := by
  rw [AuxNs1909.aux_sym_262, AuxNs1909.aux_sym_262, hx, hy]
  exact eq_of_alg_hom_lem_277 g.toRatAlgHom P.x P.y G

theorem aeval_eq_of_poly_lem_37 (x y : K) (n : ℕ) (p : ℚ[X]) :
    aevalAeval x y (monomial n p : aux_sym_3199) = aeval x p * y ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

theorem aux_eq_lem_1808 (P : AuxNs1909 K) (f : aux_sym_3199) (q : ℚ) : P.aux_sym_262 (f - C (C q)) = P.aux_sym_262 f - q := by
  rw [AuxNs1909.aux_sym_262, AuxNs1909.aux_sym_262, map_sub, aevalAeval_C, aeval_C, eq_ratCast]

theorem aeval_eval_eq_lem_4 (P : AuxNs1909 K) (f : aux_sym_3199) : P.aux_sym_262 f = (f.map (aeval P.x).toRingHom).eval P.y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [AuxNs1909.aux_sym_262] at *; rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n p =>
    rw [AuxNs1909.aux_sym_262, aeval_eq_of_poly_lem_37, Polynomial.map_monomial, eval_monomial]
    rfl

theorem eq_zero_of_derivation_lem_121 (D : Derivation ℚ K K) (q : ℚ) : D (q : K) = 0 := by
  rw [← eq_ratCast (algebraMap ℚ K) q]
  exact D.map_algebraMap q

theorem aux_eq_lem_14784 (P : AuxNs1909 K) (G : aux_sym_3199) : P.D₂ (P.aux_sym_262 G) = P.aux_sym_262 (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [AuxNs1909.aux_sym_262] at *
    rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n p =>
    rw [AuxNs1909.aux_sym_262, AuxNs1909.aux_sym_262, derivative_monomial, aeval_eq_of_poly_lem_37, aeval_eq_of_poly_lem_37,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, P.dual.2.2.1, P.dual.2.2.2]
    simp only [map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, mul_one]
    ring

theorem poly_lem_151 {f : aux_sym_3199} (hf : f.Monic) (hd : 0 < f.natDegree) (c : ℚ) : (f - C (C c)).Monic :=
  hf.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))

end AuxNs4657

section AuxStruct209
variable {K : Type} [Field K] [CharZero K]

theorem aux_sym_5632 (hS : AuxNs46) (P : AuxNs1909 K) (O : ValuationSubring K) (f : aux_sym_3199) (a b : ℚ) (s : K)
    (hf : f.Monic) (hd : 0 < f.natDegree) (hab : a ≠ b) (aux_sym_4595 : auxDef_101 (f - C (C a)))
    (hx : aux_sym_311 O P.x) (hG : O.valuation (P.aux_sym_262 f - a) < 1) (h0 : P.aux_sym_262 f - a ≠ 0)
    (hs : s ^ 3 * (P.aux_sym_262 f - b) = P.aux_sym_262 f - a) :
    P.y ∈ O ∧ s ∈ O ∧ P.aux_sym_262 (derivative f) ≠ 0 ∧ (P.aux_sym_262 (derivative f))⁻¹ ∈ O ∧ s ≠ 0 ∧
      P.aux_sym_211 P.x s = P.aux_sym_262 (derivative f) * (a - b) / (3 * s ^ 2 * (P.aux_sym_262 f - b) ^ 2) := by
  have hq := aux_mem_lem_2554 hx
  have h_step_30374 := aux_mem_lem_2164 hx
  have h_step_41784 : P.aux_sym_262 f - a ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff]
    exact hG.le
  have h_step_24803 : P.aux_sym_262 f ∈ O := by simpa using add_mem h_step_41784 (hq a)
  have h_step_33697 : P.y ∈ O := by
    refine mem_of_poly_lem_8 (f.map (aeval P.x).toRingHom - C (P.aux_sym_262 f)) ?_ (fun n => ?_) ?_
    · exact (hf.map _).sub_of_left (degree_C_le.trans_lt
        (by rw [hf.degree_map]; exact natDegree_pos_iff_degree_pos.mp hd))
    · rw [coeff_sub, coeff_map, coeff_C]
      split_ifs
      · exact sub_mem (aux_sym_8037 hq h_step_30374 _) h_step_24803
      · rw [sub_zero]
        exact aux_sym_8037 hq h_step_30374 _
    · rw [eval_sub, eval_C, ← aeval_eval_eq_lem_4, sub_self]
  have h_step_40959 : O.valuation ((a : K) - b) = 1 := by
    have := hx (C (a - b)) (C_ne_zero.mpr (sub_ne_zero.mpr hab))
    rwa [aeval_C, eq_ratCast, Rat.cast_sub] at this
  have h_step_4260 : P.aux_sym_262 f - b ≠ 0 ∧ (P.aux_sym_262 f - b)⁻¹ ∈ O := by
    have : ¬ O.valuation (P.aux_sym_262 f - b) < 1 := fun h => by
      have h2 := aux_lt_lem_194 h hG
      rw [show P.aux_sym_262 f - b - (P.aux_sym_262 f - a) = (a : K) - b by ring, h_step_40959] at h2
      exact lt_irrefl _ h2
    rw [aux_sym_59, not_or, not_not] at this
    exact this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hs]
    ring
  have h_step_16278 : s ∈ O := by
    refine mem_of_poly_lem_8 (X ^ 3 - C (s ^ 3)) (monic_X_pow_sub_C _ (by norm_num)) (fun n => ?_) ?_
    · have h3 : s ^ 3 ∈ O := by
        rw [show s ^ 3 = (P.aux_sym_262 f - a) * (P.aux_sym_262 f - b)⁻¹ by rw [← hs]; field_simp [h_step_4260.1]]
        exact mul_mem h_step_41784 h_step_4260.2
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp [h3, O.one_mem]
    · rw [eval_sub, eval_pow, eval_X, eval_C, sub_self]
  obtain ⟨w, p, q, hw, hpq⟩ := hS _ (poly_lem_151 hf hd a) aux_sym_4595
  rw [derivative_sub, derivative_C, sub_zero] at hpq
  have e := congrArg P.aux_sym_262 hpq
  rw [show P.aux_sym_262 (p * (f - C (C a)) + q * derivative f) =
      P.aux_sym_262 p * P.aux_sym_262 (f - C (C a)) + P.aux_sym_262 q * P.aux_sym_262 (derivative f) by
        simp only [AuxNs1909.aux_sym_262, map_add, map_mul],
    aux_eq_lem_1808, show P.aux_sym_262 (C w) = aeval P.x w from aevalAeval_C _ _ _] at e
  have hfy : P.aux_sym_262 (derivative f) ≠ 0 ∧ (P.aux_sym_262 (derivative f))⁻¹ ∈ O := by
    have : ¬ O.valuation (P.aux_sym_262 (derivative f)) < 1 := fun h => by
      have h2 := Valuation.map_add_lt _ (aux_lt_lem_24 (aux_mem_lem_189 P hq h_step_30374 h_step_33697 p) hG)
        (aux_lt_lem_24 (aux_mem_lem_189 P hq h_step_30374 h_step_33697 q) h)
      rw [e, hx w hw] at h2
      exact lt_irrefl _ h2
    rw [aux_sym_59, not_or, not_not] at this
    exact this
  refine ⟨h_step_33697, h_step_16278, hfy.1, hfy.2, hs0, ?_⟩
  have hD := congrArg P.D₂ hs
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, aux_eq_lem_14784, eq_zero_of_derivation_lem_121, sub_zero,
    smul_eq_mul, nsmul_eq_mul] at hD
  rw [AuxNs1909.aux_sym_211, P.dual.1, P.dual.2.2.1, one_mul, zero_mul, sub_zero,
    eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero _ hs0)) (pow_ne_zero _ h_step_4260.1))]
  norm_num at hD
  linear_combination (P.aux_sym_262 f - b) * hD - P.aux_sym_262 (derivative f) * hs

end AuxStruct209

theorem aux_lem_28822 (hS : AuxNs46) (hF : Frame) (hV : auxDef_11051) (hH : polyDef_97) : polyDef_116 := by
  intro K _ _ P s f A₁ A₂ B a b hK hf hab hs hsa aux_sym_8090 h₁ h₂ hB O hO
  have hd : 0 < f.natDegree := by
    have := h₁.1
    rw [natDegree_sub_C] at this
    omega
  by_cases h0 : P.aux_sym_262 f - a = 0 ∨ P.aux_sym_262 f - b = 0
  · refine ⟨0, O.zero_mem, 0, O.zero_mem, 0, O.zero_mem, ?_⟩
    rcases h0 with h0 | h0 <;> simp [h0]
  rw [not_or] at h0
  obtain ⟨ha0, aux_sym_989⟩ := h0
  have hq : ∀ q : ℚ, (q : K) ∈ O := aux_mem_lem_2554 hO.2.choose_spec
  have hA : P.aux_sym_262 (A₁ * A₂ * B) = P.aux_sym_262 A₁ * P.aux_sym_262 A₂ * P.aux_sym_262 B := by simp only [AuxNs1909.aux_sym_262, map_mul]
  have hab' : (a : K) - b ≠ 0 := by rwa [sub_ne_zero, Ne, Rat.cast_inj]
  by_cases c1 : aux_sym_311 O P.x ∧ O.valuation (P.aux_sym_262 f - a) < 1
  · obtain ⟨hy, h_step_16278, hfy, h_step_6178, hs0, hj⟩ := aux_sym_5632 hS P O f a b s hf hd hab hsa c1.1 c1.2 ha0 hs
    have h_step_30374 := aux_mem_lem_2164 c1.1
    refine ⟨P.x, h_step_30374, s, h_step_16278, 27 * P.aux_sym_262 (A₁ * A₂ * B) * (P.aux_sym_262 f - b) ^ 3 *
      (P.aux_sym_262 (derivative f))⁻¹ ^ 3 * (((a - b)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · refine mul_mem (mul_mem (mul_mem (mul_mem (by simp) (aux_mem_lem_189 P hq h_step_30374 hy _))
        (pow_mem (sub_mem (aux_mem_lem_189 P hq h_step_30374 hy _) (hq b)) _)) (pow_mem h_step_6178 _)) (pow_mem (hq _) _)
    · rw [hj, ← hs]
      push_cast
      field_simp
      ring
  by_cases c2 : aux_sym_311 O P.x ∧ O.valuation (P.aux_sym_262 f - b) < 1
  · have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      rw [← hs]
      ring
    have hs' : s⁻¹ ^ 3 * (P.aux_sym_262 f - a) = P.aux_sym_262 f - b := by
      rw [← hs]
      field_simp
    obtain ⟨hy, h_step_38711, hfy, h_step_6178, aux_sym_9449, hj⟩ :=
      aux_sym_5632 hS P O f b a s⁻¹ hf hd hab.symm aux_sym_8090 c2.1 c2.2 aux_sym_989 hs'
    have h_step_30374 := aux_mem_lem_2164 c2.1
    refine ⟨P.x, h_step_30374, s⁻¹, h_step_38711, 27 * P.aux_sym_262 (A₁ * A₂ * B) * (P.aux_sym_262 f - a) ^ 2 * (P.aux_sym_262 f - b) *
      (P.aux_sym_262 (derivative f))⁻¹ ^ 3 * (((b - a)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · have aux_sym_8343 := sub_mem (aux_mem_lem_189 P hq h_step_30374 hy f) (hq a)
      have hfb := sub_mem (aux_mem_lem_189 P hq h_step_30374 hy f) (hq b)
      refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (by simp) (aux_mem_lem_189 P hq h_step_30374 hy _))
        (pow_mem aux_sym_8343 _)) hfb) (pow_mem h_step_6178 _)) (pow_mem (hq _) _)
    · have hba : (b : K) - a ≠ 0 := fun h => hab' (by linear_combination -h)
      rw [hj, ← hs']
      push_cast
      field_simp
      ring
  obtain ⟨u, hu, v, aux_sym_6589, P', O', hx', hy', hc, h_step_34781⟩ := hF K P O hK hO
  have aux_sym_875 : ∀ g, P'.aux_sym_262 g = algebraMap K _ (P.aux_sym_262 g) := eq_of_ring_hom_lem_264 (algebraMap K _) hx' hy'
  have hq' : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O' := fun q => by
    rw [← map_ratCast (algebraMap K (AlgebraicClosure K)) q, ← ValuationSubring.mem_comap, hc]
    exact hq q
  have hpos : ∀ (c : ℚ) (A : aux_sym_3199), auxDef_101 (f - C (C c)) → auxDef_163 (f - C (C c)) A →
      (aux_sym_311 O P.x → ¬ O.valuation (P.aux_sym_262 f - c) < 1) →
        ∃ e ∈ O, P.aux_sym_262 A / (P.aux_sym_262 f - c) = e * P.aux_sym_211 u v := by
    intro c A aux_sym_4595 aux_sym_1012 hnot
    apply h_step_34781
    rw [← aux_eq_lem_1808 P f c, map_div₀, ← aux_sym_875, ← aux_sym_875]
    by_cases hxF : aux_sym_311 O' P'.x
    · refine hH _ P' O' _ A (poly_lem_151 hf hd c) aux_sym_4595 aux_sym_1012 (aux_ne_lem_3 hc hO.1) hxF ?_
      rw [aux_sym_875, aux_eq_lem_1808, ← not_lt, aux_iff_lem_1553 hc]
      rw [hx'] at hxF
      exact hnot (of_ring_hom_comap_lem hc hxF)
    · exact hV _ P' O' _ A (poly_lem_151 hf hd c) aux_sym_4595 aux_sym_1012 hq' hxF
  have n1 : aux_sym_311 O P.x → ¬ O.valuation (P.aux_sym_262 f - a) < 1 := fun hx h => c1 ⟨hx, h⟩
  obtain ⟨e₁, he₁, E₁⟩ := hpos a A₁ hsa h₁ n1
  obtain ⟨e₂, he₂, E₂⟩ := hpos a A₂ hsa h₂ n1
  obtain ⟨e₃, h_step_32022, E₃⟩ := hpos b B aux_sym_8090 hB fun hx h => c2 ⟨hx, h⟩
  refine ⟨u, hu, v, aux_sym_6589, e₁ * e₂ * e₃, mul_mem (mul_mem he₁ he₂) h_step_32022, ?_⟩
  rw [hA, show P.aux_sym_262 A₁ * P.aux_sym_262 A₂ * P.aux_sym_262 B / ((P.aux_sym_262 f - a) ^ 2 * (P.aux_sym_262 f - b)) =
    P.aux_sym_262 A₁ / (P.aux_sym_262 f - a) * (P.aux_sym_262 A₂ / (P.aux_sym_262 f - a)) * (P.aux_sym_262 B / (P.aux_sym_262 f - b)) by
      rw [div_mul_div_comm, div_mul_div_comm, sq], E₁, E₂, E₃]
  ring

end AuxNs2152

theorem aux_sym_507 : AuxNs2152 := AuxNs2152.aux_lem_28822
end aux_sym_5167.AuxNs288.AuxNs2543
