import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.V.WeierstrassPolyNs

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def polyCoeffDef (p : K[X]) (d : ℕ) (c : K) : Prop := p.natDegree ≤ d ∧ p.coeff d = c

theorem aux_lem_374 {p q : K[X]} {a b : ℕ} {α β : K} (hp : polyCoeffDef p a α) (hq : polyCoeffDef q b β) :
    polyCoeffDef (p * q) (a + b) (α * β) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

theorem of_poly_lem_6 {p q : K[X]} {d : ℕ} {α β : K} (hp : polyCoeffDef p d α) (hq : polyCoeffDef q d β) :
    polyCoeffDef (p + q) d (α + β) :=
  ⟨(natDegree_add_le p q).trans (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

theorem aux_lem_21278 {p q : K[X]} {d : ℕ} {α β : K} (hp : polyCoeffDef p d α) (hq : polyCoeffDef q d β) :
    polyCoeffDef (p - q) d (α - β) :=
  ⟨(natDegree_sub_le p q).trans (max_le hp.1 hq.1), by rw [coeff_sub, hp.2, hq.2]⟩

theorem of_poly_lem_80 {p : K[X]} {d : ℕ} (h : p.natDegree < d) : polyCoeffDef p d 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem of_poly_lem_201 {p : K[X]} {d : ℕ} {α : K} (h : polyCoeffDef p d α) : polyCoeffDef p (d + 1) 0 :=
  of_poly_lem_80 (Nat.lt_succ_of_le h.1)

theorem of_poly_lem_115 {p : K[X]} {d d' : ℕ} {α α' : K} (h : polyCoeffDef p d α) (hd : d = d') (ha : α = α') :
    polyCoeffDef p d' α' := hd ▸ ha ▸ h

theorem aux_lem_19725 (a : K) : polyCoeffDef (C a) 0 a := ⟨(natDegree_C a).le, coeff_C_zero⟩

theorem poly_lem_167 : polyCoeffDef (X : K[X]) 1 1 := ⟨natDegree_X_le, coeff_X_one⟩

theorem poly_lem_88 {p : K[X]} (h : p.Monic) : polyCoeffDef p p.natDegree 1 := ⟨le_rfl, h⟩

theorem eq_zero_of_poly_lem_14 {d : ℕ} {α : K} (h : polyCoeffDef (0 : K[X]) d α) : α = 0 := by
  rw [← h.2, coeff_zero]

theorem of_poly_lem_142 {p q : K[X]} {a b D : ℕ} {α β : K} (hp : polyCoeffDef p a α) (hq : polyCoeffDef q b β)
    (hD : D + 1 = a + b) : polyCoeffDef (derivative p * q) D ((a : K) * α * β) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : derivative p = 0 := derivative_of_natDegree_zero (Nat.le_zero.1 hp.1)
    rw [this, zero_mul]; simp only [Nat.cast_zero, zero_mul]
    exact ⟨by simp, by simp⟩
  · have hd : polyCoeffDef (derivative p) (a - 1) ((a : K) * α) := by
      refine ⟨(natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp.1 1), ?_⟩
      rw [coeff_derivative, Nat.sub_add_cancel ha, hp.2]
      rw [show ((a - 1 : ℕ) : K) + 1 = a by rw [Nat.cast_sub ha]; simp]
      ring
    exact of_poly_lem_115 (aux_lem_374 hd hq) (by omega) (by ring)

theorem of_poly_lem_276 {p q : K[X]} {a b D : ℕ} {α β : K} (hp : polyCoeffDef p a α) (hq : polyCoeffDef q b β)
    (hD : D + 1 = a + b) :
    polyCoeffDef (derivative p * q - p * derivative q) D (((a : K) - b) * α * β) := by
  have h1 := of_poly_lem_142 hp hq hD
  have h2 := of_poly_lem_142 hq hp (D := D) (by omega)
  rw [show p * derivative q = derivative q * p by ring]
  exact of_poly_lem_115 (aux_lem_21278 h1 h2) rfl (by ring)

theorem of_poly_lem_40 (p q : K[X]) (hq : q ≠ 0) :
    polyAlgHomDef (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
        (algebraMap K[X] (RatFunc K) q) ^ 2 := by
  set z := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with h_step_4499
  have aux_sym_6589 : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero aux_sym_6589
  have key : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective K
    have hz := RatFunc.num_div_denom z
    rw [h_step_4499, div_eq_div_iff hv' hq'] at hz
    rw [map_mul, map_mul]; exact hz
  have aux_sym_4918 := congrArg derivative key
  simp only [derivative_mul] at aux_sym_4918
  unfold polyAlgHomDef
  rw [div_eq_div_iff (pow_ne_zero 2 hv') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * aux_sym_4918 - (derivative z.denom * q + derivative q * z.denom) * key

theorem aux_eq_lem_5316 (z w : RatFunc K) : polyAlgHomDef (z - w) = polyAlgHomDef z - polyAlgHomDef w := by
  obtain ⟨u, v, aux_sym_6589, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  obtain ⟨u', v', aux_sym_3543, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      w = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero w, (RatFunc.num_div_denom w).symm⟩
  have h1 := RatFunc.algebraMap_ne_zero aux_sym_6589
  have h2 := RatFunc.algebraMap_ne_zero aux_sym_3543
  have e : algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v -
      algebraMap K[X] (RatFunc K) u' / algebraMap K[X] (RatFunc K) v' =
      algebraMap K[X] (RatFunc K) (u * v' - v * u') / algebraMap K[X] (RatFunc K) (v * v') := by
    rw [div_sub_div _ _ h1 h2]; simp only [map_mul, map_sub]
  rw [e, of_poly_lem_40 _ _ (mul_ne_zero aux_sym_6589 aux_sym_3543), of_poly_lem_40 _ _ aux_sym_6589, of_poly_lem_40 _ _ aux_sym_3543]
  simp only [derivative_mul, map_sub, map_mul, map_add]
  field_simp
  ring

theorem poly_alg_hom_lt_of_finset_lem {ι : Type*} (s : Finset ι) (h : ι → RatFunc K)
    (hh : ∀ i ∈ s, ∃ u v : K[X], v.Monic ∧ u.degree < v.degree ∧
      h i = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v) :
    ∃ U B : K[X], B.Monic ∧ U.degree < B.degree ∧
      ∑ i ∈ s, h i = algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, monic_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, B, hB, h_step_6070, hs⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, v, aux_sym_6589, huv, hi⟩ := hh a (Finset.mem_insert_self a s)
    refine ⟨u * B + U * v, v * B, aux_sym_6589.mul hB, ?_, ?_⟩
    · have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have aux_sym_10642 : v.degree ≠ ⊥ := degree_ne_bot.2 aux_sym_6589.ne_zero
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0 huv
      · rw [degree_mul, degree_mul, add_comm v.degree]; exact WithBot.add_lt_add_right aux_sym_10642 h_step_6070
    · rw [Finset.sum_insert ha, hs, hi, div_add_div _ _ (RatFunc.algebraMap_ne_zero aux_sym_6589.ne_zero)
        (RatFunc.algebraMap_ne_zero hB.ne_zero)]
      simp only [map_mul, map_add]
      ring

theorem eq_of_poly_lem_120 {P Q : K[X]} [CharZero K] (hP : P.Monic) (hQ : Q.Monic)
    (h : derivative P * Q = P * derivative Q) : P = Q := by
  have aux_sym_8921 : P.natDegree = Q.natDegree := by
    rcases Nat.eq_zero_or_pos (P.natDegree + Q.natDegree) with h0 | h0
    · omega
    · have t := of_poly_lem_276 (poly_lem_88 hP) (poly_lem_88 hQ) (D := P.natDegree + Q.natDegree - 1) (by omega)
      rw [h, sub_self] at t
      have := eq_zero_of_poly_lem_14 t
      simp only [mul_one, sub_eq_zero, Nat.cast_inj] at this
      exact this
  by_contra aux_sym_8036
  have hW : P - Q ≠ 0 := sub_ne_zero.2 aux_sym_8036
  have hlt : (P - Q).degree < P.degree :=
    degree_sub_lt_left (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, aux_sym_8921])
      hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  have hj : (P - Q).natDegree < Q.natDegree := by
    rw [← aux_sym_8921]; exact natDegree_lt_natDegree hW hlt
  have aux_sym_8043 : polyCoeffDef (P - Q) (P - Q).natDegree (P - Q).leadingCoeff := ⟨le_rfl, rfl⟩
  have t := of_poly_lem_276 aux_sym_8043 (poly_lem_88 hQ) (D := (P - Q).natDegree + Q.natDegree - 1)
    (by omega)
  have e : derivative (P - Q) * Q - (P - Q) * derivative Q = 0 := by
    rw [derivative_sub]; linear_combination h
  rw [e] at t
  have := eq_zero_of_poly_lem_14 t
  rw [mul_one, mul_eq_zero, sub_eq_zero, Nat.cast_inj] at this
  rcases this with h1 | h1
  · omega
  · exact hW (leadingCoeff_eq_zero.1 h1)


section AuxStruct209

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797]

theorem aux_lem_24202 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    (auxDef_8330 l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (aux_sym_7379 l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem poly_alg_hom_lt_lem_5 (a b c : aux_sym_1797) : ∃ u v : aux_sym_1797[X], v.Monic ∧ u.degree < v.degree ∧
    algebraMap aux_sym_1797 (RatFunc aux_sym_1797) a / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) b) +
      2 * algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c / (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) b) ^ 2 =
    algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) u / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) v := by
  refine ⟨C a * (X - C b) + C (2 * c), (X - C b) ^ 2, (monic_X_sub_C b).pow 2, ?_, ?_⟩
  · have h1 : (C a * (X - C b) + C (2 * c)).degree ≤ 1 := by compute_degree
    refine h1.trans_lt ?_
    rw [degree_pow, degree_X_sub_C]
    decide
  · have aux_sym_8036 : (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) b) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
    simp only [map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_ofNat]
    field_simp

theorem poly_alg_hom_lt_lem_6 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    ∃ U B : aux_sym_1797[X], B.Monic ∧ U.degree < B.degree ∧
      aux_sym_3073 l C = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (X * B + U) / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) B := by
  obtain ⟨U, B, hB, h_step_6070, hs⟩ := poly_alg_hom_lt_of_finset_lem (aux_lem_24202 l C).toFinset
    (fun T => algebraMap aux_sym_1797 (RatFunc aux_sym_1797) ((derivative (f l)).eval (aux_sym_10735 T)) /
        (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) +
      2 * algebraMap aux_sym_1797 (RatFunc aux_sym_1797) ((f l).eval (aux_sym_10735 T)) /
        (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) ^ 2) (fun T _ => poly_alg_hom_lt_lem_5 _ _ _)
  refine ⟨U, B, hB, h_step_6070, ?_⟩
  rw [aux_sym_3073, finsum_mem_eq_finite_toFinset_sum _ (aux_lem_24202 l C), hs, map_add, map_mul,
    RatFunc.algebraMap_X, add_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hB.ne_zero)]

theorem poly_lem_50 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] : (aux_sym_10647 l C).Monic := by
  rw [aux_sym_10647, finprod_mem_eq_finite_toFinset_prod _ (aux_lem_24202 l C)]
  exact monic_prod_of_monic _ _ (fun T _ => monic_X_sub_C _)

theorem eval_lem_3 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (t : aux_sym_1797) :
    (aux_sym_10647 l C).eval t = 0 ↔ ∃ T ∈ auxDef_8330 l C, t = aux_sym_10735 T := by
  rw [aux_sym_10647, finprod_mem_eq_finite_toFinset_prod _ (aux_lem_24202 l C), eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem aux_lem_13063 (l : aux_sym_1797) : polyCoeffDef (f l) 3 1 := by
  have h1 : polyCoeffDef (X - 1 : aux_sym_1797[X]) 1 1 :=
    of_poly_lem_115 (aux_lem_21278 poly_lem_167 (of_poly_lem_80 (p := (1 : aux_sym_1797[X])) (by simp))) rfl (by ring)
  have h2 : polyCoeffDef (X - C l) 1 1 := of_poly_lem_115 (aux_lem_21278 poly_lem_167 (of_poly_lem_80 (by simp))) rfl (by ring)
  exact of_poly_lem_115 (aux_lem_374 (aux_lem_374 poly_lem_167 h1) h2) rfl (by ring)

theorem aux_lem_12809 {l : aux_sym_1797} (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) : Squarefree (f l) := by
  have e : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [e]
  refine Separable.squarefree ((separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : aux_sym_1797) - 1 ≠ 0).isUnit
  · exact IsCoprime.mul_left
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm h_step_17229)).isUnit)
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm aux_sym_2961)).isUnit)

theorem aux_ne_zero_lem_1170 (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    (aux_sym_61 l C : aux_sym_1797) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.card_pos (α := C)).ne'

end AuxStruct209

theorem aux_sym_10575 [CharZero K] {f A B : K[X]} (c : K) (hf : Squarefree f) (hcop : IsCoprime A B)
    (hA : 0 < A.natDegree)
    (h : f * (derivative A * B - A * derivative B) ^ 2 = A ^ 2 * (A + C c * B) * B) : False := by
  have h_step_37854 : A ≠ 0 := by rintro rfl; simp at hA
  have h_step_1139 : ¬ IsUnit A := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hA; exact lt_irrefl 0 hA
  obtain ⟨π, hπ, h_step_44733⟩ := WfDvdMonoid.exists_irreducible_factor h_step_1139 h_step_37854
  obtain ⟨k, u, hu, h_step_5159⟩ := WfDvdMonoid.max_power_factor h_step_37854 hπ
  have h_step_24217 : ¬ π ∣ B := fun hB => hπ.not_isUnit (hcop.isUnit_of_dvd' h_step_44733 hB)
  have hp : Prime π := hπ.prime
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exfalso; rw [pow_zero, one_mul] at h_step_5159; exact hu (h_step_5159 ▸ h_step_44733)
    · exact ⟨j, rfl⟩
  set w := C ((j : K) + 1) * derivative π * u * B + π * (derivative u * B - u * derivative B)
    with hw
  have hW : derivative A * B - A * derivative B = π ^ j * w := by
    rw [h_step_5159, hw]
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have h_step_42874 : ¬ π ∣ w := by
    intro hd
    have h1 : π ∣ C ((j : K) + 1) * derivative π * u * B := by
      have := dvd_sub hd (dvd_mul_right π (derivative u * B - u * derivative B))
      rwa [hw, add_sub_cancel_right] at this
    have aux_sym_5293 : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
    rcases hp.dvd_or_dvd h1 with h1 | h1
    · rcases hp.dvd_or_dvd h1 with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h1 | h1
        · have hu1 : IsUnit (C ((j : K) + 1)) := isUnit_C.2 (Ne.isUnit (Nat.cast_add_one_ne_zero j))
          exact hπ.not_isUnit (isUnit_of_dvd_unit h1 hu1)
        · have aux_sym_6653 : derivative π ≠ 0 := fun h0 => by
            rw [derivative_eq_zero.1 h0] at aux_sym_5293; exact lt_irrefl 0 aux_sym_5293
          have := natDegree_le_of_dvd h1 aux_sym_6653
          have := natDegree_derivative_le π
          omega
      · exact hu h1
    · exact h_step_24217 h1
  rw [hW] at h
  have h' : π ^ (2 * j) * (f * w ^ 2) = π ^ (2 * j) * (π ^ 2 * (u ^ 2 * (A + C c * B) * B)) := by
    linear_combination h + (A + π ^ (j + 1) * u) * (A + C c * B) * B * h_step_5159
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h'
  have h_step_53324 : IsCoprime (π ^ 2) (w ^ 2) := ((hπ.coprime_iff_not_dvd).2 h_step_42874).pow
  have hf2 : π ^ 2 ∣ f := h_step_53324.dvd_of_dvd_mul_right ⟨_, h2⟩
  exact hπ.not_isUnit (hf π (by rw [← sq]; exact hf2))

theorem aux_lem_3097 (h_step_49766 : polyAlgHomAevalDef_12) : aux_sym_3077 := by
  intro aux_sym_1797 _ _ _ l h_step_17229 aux_sym_2961 C _ hD
  have hQR : Q l C ^ 3 = R l C ^ 2 := by
    simp [AuxNs261, auxDef_14107, auxDef_12785, aux_sym_2737] at hD
    linear_combination hD
  have hn := aux_ne_zero_lem_1170 l C
  obtain ⟨r, hQ, hR⟩ : ∃ r : aux_sym_1797, Q l C = r ^ 2 ∧ R l C = r ^ 3 := by
    by_cases hq : Q l C = 0
    · refine ⟨0, by simp [hq], ?_⟩
      have : R l C ^ 2 = 0 := by rw [← hQR, hq]; ring
      simpa using this
    · refine ⟨R l C / Q l C, ?_, ?_⟩
      · field_simp
        linear_combination hQR
      · field_simp
        linear_combination R l C * hQR
  obtain ⟨e, he⟩ : ∃ e : aux_sym_1797, e = (aux_sym_61 l C : aux_sym_1797) * r - aux_decl_67 l / 3 := ⟨_, rfl⟩
  obtain ⟨e2, aux_sym_5187⟩ : ∃ e2 : aux_sym_1797, e2 = -(aux_decl_67 l / 3) - 2 * (aux_sym_61 l C : aux_sym_1797) * r := ⟨_, rfl⟩
  have h_step_17269 : 9 * (aux_sym_61 l C : aux_sym_1797) ^ 2 * Q l C = aux_decl_67 l ^ 2 - 3 * (l - 5 * aux_decl_162 l C) := by
    unfold Q; field_simp
  have h_step_29834 : 2 * (aux_sym_61 l C : aux_sym_1797) ^ 3 * R l C =
      2 * aux_decl_67 l ^ 3 / 27 - aux_decl_67 l * (l - 5 * aux_decl_162 l C) / 3 + (-4 * aux_decl_67 l * aux_decl_162 l C - 7 * aux_decl_177 l C) := by
    unfold R; field_simp
  have c1 : l - 5 * aux_decl_162 l C = e ^ 2 + 2 * e * e2 := by
    rw [he, aux_sym_5187]; linear_combination (1 / 3 : aux_sym_1797) * h_step_17269 - 3 * (aux_sym_61 l C : aux_sym_1797) ^ 2 * hQ
  have c0 : -4 * aux_decl_67 l * aux_decl_162 l C - 7 * aux_decl_177 l C = -(e ^ 2 * e2) := by
    have := c1
    rw [he, aux_sym_5187] at this ⊢
    linear_combination -h_step_29834 + 2 * (aux_sym_61 l C : aux_sym_1797) ^ 3 * hR + (aux_decl_67 l / 3) * this
  have c2 : aux_decl_67 l = -(2 * e + e2) := by rw [he, aux_sym_5187]; ring
  have hg : g l C = (X - Polynomial.C e) ^ 2 * (X - Polynomial.C e2) := by
    rw [g, c0, c1, c2]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨U, B, hB, h_step_6070, hX⟩ := poly_alg_hom_lt_lem_6 l C
  have h2 := h_step_49766 aux_sym_1797 l h_step_17229 aux_sym_2961 C
  rw [hg] at h2
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h2
  set A := X * B + U - Polynomial.C e * B with hA
  have hB0 := hB.ne_zero
  have h_step_11213 : A.natDegree = B.natDegree + 1 := by
    have hXB : (X * B).natDegree = B.natDegree + 1 := by
      exact natDegree_X_mul hB0
    have aux_sym_8976 : (U - Polynomial.C e * B).natDegree < (X * B).natDegree := by
      rw [hXB]
      have := natDegree_le_natDegree h_step_6070.le
      have := natDegree_C_mul_le e B
      have := natDegree_sub_le U (Polynomial.C e * B)
      omega
    rw [show A = X * B + (U - Polynomial.C e * B) by rw [hA]; ring,
      natDegree_add_eq_left_of_natDegree_lt aux_sym_8976, hXB]
  have h_step_37854 : A ≠ 0 := by intro h0; rw [h0] at h_step_11213; simp at h_step_11213
  obtain ⟨A1, hA1⟩ := gcd_dvd_left A B
  obtain ⟨aux_sym_10729, hB1⟩ := gcd_dvd_right A B
  have h_step_28909 := isCoprime_div_gcd_div_gcd (p := A) hB0
  have h_step_41509 : gcd A B ≠ 0 := gcd_ne_zero_of_right hB0
  generalize gcd A B = G at hA1 hB1 h_step_28909 h_step_41509
  have hcop : IsCoprime A1 aux_sym_10729 := by
    rw [hA1, hB1, mul_div_cancel_left₀ _ h_step_41509, mul_div_cancel_left₀ _ h_step_41509] at h_step_28909
    exact h_step_28909
  have h_step_4266 : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at hA1; exact h_step_37854 hA1
  have h_step_7111 : aux_sym_10729 ≠ 0 := by rintro rfl; rw [mul_zero] at hB1; exact hB0 hB1
  have h_step_40436 : A1.natDegree = aux_sym_10729.natDegree + 1 := by
    rw [hA1, natDegree_mul h_step_41509 h_step_4266] at h_step_11213
    rw [hB1, natDegree_mul h_step_41509 h_step_7111] at h_step_11213
    omega
  have h_step_55049 : aux_sym_3073 l C = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (A1 + Polynomial.C e * aux_sym_10729) /
      algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) aux_sym_10729 := by
    rw [hX, show X * B + U = G * (A1 + Polynomial.C e * aux_sym_10729) by
        linear_combination hA1 - hA + Polynomial.C e * hB1,
      hB1, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero h_step_41509)]
  rw [h_step_55049, of_poly_lem_40 _ _ h_step_7111] at h2
  have h_step_46224 := RatFunc.algebraMap_ne_zero h_step_7111
  refine aux_sym_10575 (e - e2) (aux_lem_12809 h_step_17229 aux_sym_2961) hcop (by omega) ?_
  apply RatFunc.algebraMap_injective aux_sym_1797
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add] at h2
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h2 ⊢
  field_simp at h2
  linear_combination h2

theorem of_poly_lem_296 {p : K[X]} {a : ℕ} {α : K} (h : polyCoeffDef p a α) : polyCoeffDef (p ^ 2) (a + a) (α * α) := by
  rw [sq]; exact aux_lem_374 h h

theorem of_poly_lem_229 (f N B N' B' : K[X]) (a c1 c0 : K)
    (aux_sym_10280 : f * (derivative N * B - N * derivative B) ^ 2 =
      (N ^ 3 + C a * N ^ 2 * B + C c1 * N * B ^ 2 + C c0 * B ^ 3) * B)
    (E2 : f * (derivative N' * B' - N' * derivative B') ^ 2 =
      (N' ^ 3 + C a * N' ^ 2 * B' + C c1 * N' * B' ^ 2 + C c0 * B' ^ 3) * B') :
    f * (derivative (N * B' - N' * B) * (B * B') - (N * B' - N' * B) * derivative (B * B')) *
        ((derivative N * B - N * derivative B) * B' ^ 2 +
          (derivative N' * B' - N' * derivative B') * B ^ 2) =
      (N * B' - N' * B) * (N ^ 2 * B' ^ 2 + N * N' * (B * B') + N' ^ 2 * B ^ 2 +
        C a * (N * B' + N' * B) * (B * B') + C c1 * (B * B') ^ 2) * (B * B') := by
  simp only [derivative_mul, derivative_sub]
  linear_combination B' ^ 4 * aux_sym_10280 - B ^ 4 * E2

section aux_sym_8336

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797]

theorem poly_of_alg_hom_lem (h_step_49766 : polyAlgHomAevalDef_12) (l : aux_sym_1797) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] {U B : aux_sym_1797[X]} (hB : B.Monic)
    (hX : aux_sym_3073 l C = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (X * B + U) / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) B) :
    f l * (derivative (X * B + U) * B - (X * B + U) * derivative B) ^ 2 =
      ((X * B + U) ^ 3 + Polynomial.C (aux_decl_67 l) * (X * B + U) ^ 2 * B +
        Polynomial.C (l - 5 * aux_decl_162 l C) * (X * B + U) * B ^ 2 +
        Polynomial.C (-4 * aux_decl_67 l * aux_decl_162 l C - 7 * aux_decl_177 l C) * B ^ 3) * B := by
  have h := h_step_49766 aux_sym_1797 l h_step_17229 aux_sym_2961 C
  rw [hX, of_poly_lem_40 _ _ hB.ne_zero, g] at h
  have hB' := RatFunc.algebraMap_ne_zero hB.ne_zero
  apply RatFunc.algebraMap_injective aux_sym_1797
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h ⊢
  field_simp at h
  linear_combination h

theorem aux_le_lem_9620 {l : aux_sym_1797} (C C' : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] [Finite C']
    (h : aux_sym_10647 l C = aux_sym_10647 l C') : C ≤ C' := by
  intro T hT
  by_cases h0 : T = 0
  · rw [h0]; exact C'.zero_mem
  obtain ⟨T', ⟨h_step_13203, h_step_21873⟩, hx⟩ := (eval_lem_3 l C' (aux_sym_10735 T)).1
    (by rw [← h]; exact (eval_lem_3 l C (aux_sym_10735 T)).2 ⟨T, ⟨hT, h0⟩, rfl⟩)
  cases T with
  | zero => exact absurd rfl h0
  | some x y hxy =>
    cases T' with
    | zero => exact absurd (Set.mem_singleton_iff.2 rfl) h_step_21873
    | some x' y' hxy' =>
      simp only [aux_sym_10735] at hx
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · subst hy; exact h_step_13203
      · subst hy
        have := C'.neg_mem h_step_13203
        rwa [WeierstrassCurve.Affine.Point.neg_some] at this

theorem aux_lem_21101 (h_step_13897 : algHomDef_158) (h_step_49766 : polyAlgHomAevalDef_12) (h_step_10658 : algHomDef_187) : aux_sym_8336 := by
  intro aux_sym_1797 _ _ _ l h_step_17229 aux_sym_2961 C C' _ _ hn aux_sym_6589
  have hP : P l C = P l C' := by simpa [aux_sym_2737] using congrFun aux_sym_6589 2
  have hQ : Q l C = Q l C' := by simpa [aux_sym_2737] using congrFun aux_sym_6589 3
  have hR : R l C = R l C' := by simpa [aux_sym_2737] using congrFun aux_sym_6589 4
  have aux_sym_1930 := aux_ne_zero_lem_1170 l C
  have h_step_8984 := aux_ne_zero_lem_1170 l C'
  have aux_sym_799 : aux_decl_162 l C = aux_decl_162 l C' := by
    unfold Q at hQ; rw [hn] at hQ
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ h_step_8984))).1 hQ
    linear_combination this / 15
  have aux_sym_4050 : aux_decl_177 l C = aux_decl_177 l C' := by
    unfold R at hR; rw [hn, aux_sym_799] at hR
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ h_step_8984))).1 hR
    linear_combination -this / 7
  have hp : p l C = p l C' := by unfold P at hP; linear_combination hP
  obtain ⟨U, B, hB, h_step_6070, hX⟩ := poly_alg_hom_lt_lem_6 l C
  obtain ⟨U', B', hB', h_step_10717, hX'⟩ := poly_alg_hom_lt_lem_6 l C'
  have aux_sym_10280 := poly_of_alg_hom_lem h_step_49766 l h_step_17229 aux_sym_2961 C hB hX
  have E2 := poly_of_alg_hom_lem h_step_49766 l h_step_17229 aux_sym_2961 C' hB' hX'
  rw [← aux_sym_799, ← aux_sym_4050] at E2
  have aux_sym_8526 := of_poly_lem_229 _ _ _ _ _ _ _ _ aux_sym_10280 E2
  have h_step_26865 : aux_sym_3073 l C = aux_sym_3073 l C' := by
    by_contra aux_sym_8036
    set W := (X * B + U) * B' - (X * B' + U') * B with h_step_33335
    have h_step_30850 : W ≠ 0 := by
      intro h0; apply aux_sym_8036
      rw [hX, hX', div_eq_div_iff (RatFunc.algebraMap_ne_zero hB.ne_zero)
        (RatFunc.algebraMap_ne_zero hB'.ne_zero), ← map_mul, ← map_mul]
      congr 1; linear_combination h0
    have h_step_45557 : (B * B').natDegree = B.natDegree + B'.natDegree := hB.natDegree_mul hB'
    have hj : W.natDegree < B.natDegree + B'.natDegree := by
      rw [← h_step_45557]
      refine natDegree_lt_natDegree h_step_30850 ?_
      have hW : W = U * B' - U' * B := by rw [h_step_33335]; ring
      rw [hW]
      have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have h_step_35633 : B'.degree ≠ ⊥ := degree_ne_bot.2 hB'.ne_zero
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right h_step_35633 h_step_6070
      · rw [degree_mul, degree_mul, add_comm B.degree]; exact WithBot.add_lt_add_right hB0 h_step_10717
    have hN : polyCoeffDef (X * B + U) (B.natDegree + 1) 1 := by
      have := natDegree_le_natDegree h_step_6070.le
      exact of_poly_lem_115 (of_poly_lem_6 (aux_lem_374 poly_lem_167 (poly_lem_88 hB)) (of_poly_lem_80 (by omega))) (by omega)
        (by ring)
    have hN' : polyCoeffDef (X * B' + U') (B'.natDegree + 1) 1 := by
      have := natDegree_le_natDegree h_step_10717.le
      exact of_poly_lem_115 (of_poly_lem_6 (aux_lem_374 poly_lem_167 (poly_lem_88 hB')) (of_poly_lem_80 (by omega))) (by omega)
        (by ring)
    have aux_sym_1012 := of_poly_lem_276 hN (poly_lem_88 hB) (D := B.natDegree + B.natDegree) (by omega)
    have h_step_27133 := of_poly_lem_276 hN' (poly_lem_88 hB') (D := B'.natDegree + B'.natDegree) (by omega)
    have hS := of_poly_lem_6 (aux_lem_374 aux_sym_1012 (of_poly_lem_296 (poly_lem_88 hB')))
      (of_poly_lem_115 (aux_lem_374 h_step_27133 (of_poly_lem_296 (poly_lem_88 hB))) (add_comm _ _) rfl)
    have h_step_40482 := aux_lem_374 (poly_lem_88 hB) (poly_lem_88 hB')
    have h_step_25290 : polyCoeffDef W W.natDegree W.leadingCoeff := ⟨le_rfl, rfl⟩
    have h_step_2235 := of_poly_lem_276 h_step_25290 h_step_40482 (D := W.natDegree + (B.natDegree + B'.natDegree) - 1) (by omega)
    have hL := aux_lem_374 (aux_lem_374 (aux_lem_13063 l) h_step_2235) hS
    have hS1 := aux_lem_374 (of_poly_lem_296 hN) (of_poly_lem_296 (poly_lem_88 hB'))
    have hS2 := aux_lem_374 (aux_lem_374 hN hN') h_step_40482
    have aux_sym_6639 := aux_lem_374 (of_poly_lem_296 hN') (of_poly_lem_296 (poly_lem_88 hB))
    have aux_sym_2784 := of_poly_lem_201 (aux_lem_374 (aux_lem_374 (aux_lem_19725 (aux_decl_67 l))
      (of_poly_lem_6 (aux_lem_374 hN (poly_lem_88 hB')) (of_poly_lem_115 (aux_lem_374 hN' (poly_lem_88 hB)) (by omega) rfl)))
      h_step_40482)
    have aux_sym_4548 := of_poly_lem_201 (of_poly_lem_201 (aux_lem_374 (aux_lem_19725 (l - 5 * aux_decl_162 l C)) (of_poly_lem_296 h_step_40482)))
    have hSig := of_poly_lem_6 (of_poly_lem_6 (of_poly_lem_6 (of_poly_lem_6 hS1 (of_poly_lem_115 hS2 (by omega) rfl))
      (of_poly_lem_115 aux_sym_6639 (by omega) rfl)) (of_poly_lem_115 aux_sym_2784 (by omega) rfl)) (of_poly_lem_115 aux_sym_4548 (by omega) rfl)
    have h_step_17170 := aux_lem_374 (aux_lem_374 h_step_25290 hSig) h_step_40482
    rw [← aux_sym_8526] at h_step_17170
    have hc := h_step_17170.2.symm.trans (of_poly_lem_115 hL (by omega) rfl).2
    have hlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_step_30850
    have hcast : ((2 * W.natDegree : ℕ) : aux_sym_1797) = ((2 * (B.natDegree + B'.natDegree) + 3 : ℕ) : aux_sym_1797) := by
      push_cast at hc ⊢
      apply mul_left_cancel₀ hlc
      linear_combination -hc
    have := Nat.cast_injective hcast
    omega
  have hM : M l (aux_sym_2064 l C - aux_sym_2064 l C') = 0 := by
    have h1 := h_step_13897 aux_sym_1797 l C
    have h2 := h_step_13897 aux_sym_1797 l C'
    have h_step_22194 : aux_sym_1849 l C = aux_sym_1849 l C' := by unfold aux_sym_1849; rw [h_step_26865, hn]
    rw [h_step_22194, h2, hp] at h1
    unfold M at h1 ⊢
    rw [aux_eq_lem_5316]
    linear_combination h1
  have hL := (h_step_10658 aux_sym_1797 l h_step_17229 aux_sym_2961 (aux_sym_2064 l C - aux_sym_2064 l C') 0 0 (by simp [hM])).1
  rw [sub_eq_zero] at hL
  have hnR : ((aux_sym_61 l C' : ℕ) : RatFunc aux_sym_1797) ≠ 0 := by
    rw [← map_natCast (algebraMap aux_sym_1797 (RatFunc aux_sym_1797))]
    exact (_root_.map_ne_zero _).2 h_step_8984
  have hD0 := RatFunc.algebraMap_ne_zero (poly_lem_50 l C).ne_zero
  have h_step_16218 := RatFunc.algebraMap_ne_zero (poly_lem_50 l C').ne_zero
  unfold aux_sym_2064 at hL
  rw [hn, div_eq_div_iff (mul_ne_zero hnR hD0) (mul_ne_zero hnR h_step_16218)] at hL
  have h_step_40688 : derivative (aux_sym_10647 l C) * aux_sym_10647 l C' = aux_sym_10647 l C * derivative (aux_sym_10647 l C') := by
    apply RatFunc.algebraMap_injective aux_sym_1797
    rw [map_mul, map_mul]
    apply mul_left_cancel₀ hnR
    linear_combination hL
  have h_step_3639 := eq_of_poly_lem_120 (poly_lem_50 l C) (poly_lem_50 l C') h_step_40688
  exact le_antisymm (aux_le_lem_9620 C C' h_step_3639) (aux_le_lem_9620 C' C h_step_3639.symm)

end aux_sym_8336

theorem aux_lem_1840 (h_step_49766 : polyAlgHomAevalDef_12) : auxDef_2613 := by
  intro aux_sym_1797 _ _ _ l h_step_17229 aux_sym_2961 C _
  refine ⟨?_, aux_lem_3097 h_step_49766 aux_sym_1797 l h_step_17229 aux_sym_2961 C⟩
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 aux_sym_2961
  simp [aux_sym_6612, aux_sym_6285, aux_sym_2453, aux_sym_2737, a]
  field_simp
  ring

end

end aux_sym_8266.V.WeierstrassPolyNs
