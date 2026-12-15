import Mathlib
import Proofs.AbelianHeights.VAbs186

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.V.AbelianHeightsNs80

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def IsCoeffNatDegLePred2 (p : K[X]) (d : ℕ) (c : K) : Prop := p.natDegree ≤ d ∧ p.coeff d = c

theorem abelian_heights_prop_lem_2 {p q : K[X]} {a b : ℕ} {α β : K} (hp : IsCoeffNatDegLePred2 p a α) (hq : IsCoeffNatDegLePred2 q b β) :
    IsCoeffNatDegLePred2 (p * q) (a + b) (α * β) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

theorem abelian_heights_prop_lem_4 {p q : K[X]} {d : ℕ} {α β : K} (hp : IsCoeffNatDegLePred2 p d α) (hq : IsCoeffNatDegLePred2 q d β) :
    IsCoeffNatDegLePred2 (p + q) d (α + β) :=
  ⟨(natDegree_add_le p q).trans (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

theorem abelian_heights_prop_lem_472 {p q : K[X]} {d : ℕ} {α β : K} (hp : IsCoeffNatDegLePred2 p d α) (hq : IsCoeffNatDegLePred2 q d β) :
    IsCoeffNatDegLePred2 (p - q) d (α - β) :=
  ⟨(natDegree_sub_le p q).trans (max_le hp.1 hq.1), by rw [coeff_sub, hp.2, hq.2]⟩

theorem coeff_nat_deg_eq_lem_6 {p : K[X]} {d : ℕ} (h : p.natDegree < d) : IsCoeffNatDegLePred2 p d 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem abelian_heights_eq_lem_2196 {p : K[X]} {d : ℕ} {α : K} (h : IsCoeffNatDegLePred2 p d α) : IsCoeffNatDegLePred2 p (d + 1) 0 :=
  coeff_nat_deg_eq_lem_6 (Nat.lt_succ_of_le h.1)

theorem abelian_heights_prop_lem_284 {p : K[X]} {d d' : ℕ} {α α' : K} (h : IsCoeffNatDegLePred2 p d α) (hd : d = d') (ha : α = α') :
    IsCoeffNatDegLePred2 p d' α' := hd ▸ ha ▸ h

theorem coeff_nat_deg_eq_lem_24 (a : K) : IsCoeffNatDegLePred2 (C a) 0 a := ⟨(natDegree_C a).le, coeff_C_zero⟩

theorem coeff_nat_deg_eq_lem_46 : IsCoeffNatDegLePred2 (X : K[X]) 1 1 := ⟨natDegree_X_le, coeff_X_one⟩

theorem nat_deg_eq_zero_lem_16 {p : K[X]} (h : p.Monic) : IsCoeffNatDegLePred2 p p.natDegree 1 := ⟨le_rfl, h⟩

theorem deriv_coeff_eq_zero_lem_4 {d : ℕ} {α : K} (h : IsCoeffNatDegLePred2 (0 : K[X]) d α) : α = 0 := by
  rw [← h.2, coeff_zero]

theorem deriv_prop_lem_20 {p q : K[X]} {a b D : ℕ} {α β : K} (hp : IsCoeffNatDegLePred2 p a α) (hq : IsCoeffNatDegLePred2 q b β)
    (hD : D + 1 = a + b) : IsCoeffNatDegLePred2 (derivative p * q) D ((a : K) * α * β) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : derivative p = 0 := derivative_of_natDegree_zero (Nat.le_zero.1 hp.1)
    rw [this, zero_mul]; simp only [Nat.cast_zero, zero_mul]
    exact ⟨by simp, by simp⟩
  · have hd : IsCoeffNatDegLePred2 (derivative p) (a - 1) ((a : K) * α) := by
      refine ⟨(natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp.1 1), ?_⟩
      rw [coeff_derivative, Nat.sub_add_cancel ha, hp.2]
      rw [show ((a - 1 : ℕ) : K) + 1 = a by rw [Nat.cast_sub ha]; simp]
      ring
    exact abelian_heights_prop_lem_284 (abelian_heights_prop_lem_2 hd hq) (by omega) (by ring)

theorem deriv_prop_lem_60 {p q : K[X]} {a b D : ℕ} {α β : K} (hp : IsCoeffNatDegLePred2 p a α) (hq : IsCoeffNatDegLePred2 q b β)
    (hD : D + 1 = a + b) :
    IsCoeffNatDegLePred2 (derivative p * q - p * derivative q) D (((a : K) - b) * α * β) := by
  have h1 := deriv_prop_lem_20 hp hq hD
  have h2 := deriv_prop_lem_20 hq hp (D := D) (by omega)
  rw [show p * derivative q = derivative q * p by ring]
  exact abelian_heights_prop_lem_284 (abelian_heights_prop_lem_472 h1 h2) rfl (by ring)

theorem deriv_eq_lem_98 (p q : K[X]) (hq : q ≠ 0) :
    derivDef_24 (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
        (algebraMap K[X] (RatFunc K) q) ^ 2 := by
  set z := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with h_step_hyp_5108
  have core_arithmetic_eq_lem_15176 : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero core_arithmetic_eq_lem_15176
  have key : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective K
    have hz := RatFunc.num_div_denom z
    rw [h_step_hyp_5108, div_eq_div_iff hv' hq'] at hz
    rw [map_mul, map_mul]; exact hz
  have artin_galois_eq_lem_4406 := congrArg derivative key
  simp only [derivative_mul] at artin_galois_eq_lem_4406
  unfold derivDef_24
  rw [div_eq_div_iff (pow_ne_zero 2 hv') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * artin_galois_eq_lem_4406 - (derivative z.denom * q + derivative q * z.denom) * key

theorem abelian_heights_exists_lem_68 (z w : RatFunc K) : derivDef_24 (z - w) = derivDef_24 z - derivDef_24 w := by
  obtain ⟨u, v, core_arithmetic_eq_lem_15176, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  obtain ⟨u', v', matrix_linear_eq_lem_4296, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      w = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero w, (RatFunc.num_div_denom w).symm⟩
  have h1 := RatFunc.algebraMap_ne_zero core_arithmetic_eq_lem_15176
  have h2 := RatFunc.algebraMap_ne_zero matrix_linear_eq_lem_4296
  have e : algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v -
      algebraMap K[X] (RatFunc K) u' / algebraMap K[X] (RatFunc K) v' =
      algebraMap K[X] (RatFunc K) (u * v' - v * u') / algebraMap K[X] (RatFunc K) (v * v') := by
    rw [div_sub_div _ _ h1 h2]; simp only [map_mul, map_sub]
  rw [e, deriv_eq_lem_98 _ _ (mul_ne_zero core_arithmetic_eq_lem_15176 matrix_linear_eq_lem_4296), deriv_eq_lem_98 _ _ core_arithmetic_eq_lem_15176, deriv_eq_lem_98 _ _ matrix_linear_eq_lem_4296]
  simp only [derivative_mul, map_sub, map_mul, map_add]
  field_simp
  ring

theorem deg_sum_lt_lem_6 {ι : Type*} (s : Finset ι) (h : ι → RatFunc K)
    (hh : ∀ i ∈ s, ∃ u v : K[X], v.Monic ∧ u.degree < v.degree ∧
      h i = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v) :
    ∃ U B : K[X], B.Monic ∧ U.degree < B.degree ∧
      ∑ i ∈ s, h i = algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, monic_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, B, hB, h_step_hyp_6948, hs⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, v, core_arithmetic_eq_lem_15176, huv, hi⟩ := hh a (Finset.mem_insert_self a s)
    refine ⟨u * B + U * v, v * B, core_arithmetic_eq_lem_15176.mul hB, ?_, ?_⟩
    · have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have abs_sum_le_lem_246 : v.degree ≠ ⊥ := degree_ne_bot.2 core_arithmetic_eq_lem_15176.ne_zero
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0 huv
      · rw [degree_mul, degree_mul, add_comm v.degree]; exact WithBot.add_lt_add_right abs_sum_le_lem_246 h_step_hyp_6948
    · rw [Finset.sum_insert ha, hs, hi, div_add_div _ _ (RatFunc.algebraMap_ne_zero core_arithmetic_eq_lem_15176.ne_zero)
        (RatFunc.algebraMap_ne_zero hB.ne_zero)]
      simp only [map_mul, map_add]
      ring

theorem abelian_heights_eq_of_deriv_lem_10 {P Q : K[X]} [CharZero K] (hP : P.Monic) (hQ : Q.Monic)
    (h : derivative P * Q = P * derivative Q) : P = Q := by
  have IsPolyCoeffNatDegLePred6 : P.natDegree = Q.natDegree := by
    rcases Nat.eq_zero_or_pos (P.natDegree + Q.natDegree) with h0 | h0
    · omega
    · have t := deriv_prop_lem_60 (nat_deg_eq_zero_lem_16 hP) (nat_deg_eq_zero_lem_16 hQ) (D := P.natDegree + Q.natDegree - 1) (by omega)
      rw [h, sub_self] at t
      have := deriv_coeff_eq_zero_lem_4 t
      simp only [mul_one, sub_eq_zero, Nat.cast_inj] at this
      exact this
  by_contra coeff_ne_zero_of_val_lem
  have hW : P - Q ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
  have hlt : (P - Q).degree < P.degree :=
    degree_sub_lt_left (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, IsPolyCoeffNatDegLePred6])
      hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  have hj : (P - Q).natDegree < Q.natDegree := by
    rw [← IsPolyCoeffNatDegLePred6]; exact natDegree_lt_natDegree hW hlt
  have convexMeasureDef_648 : IsCoeffNatDegLePred2 (P - Q) (P - Q).natDegree (P - Q).leadingCoeff := ⟨le_rfl, rfl⟩
  have t := deriv_prop_lem_60 convexMeasureDef_648 (nat_deg_eq_zero_lem_16 hQ) (D := (P - Q).natDegree + Q.natDegree - 1)
    (by omega)
  have e : derivative (P - Q) * Q - (P - Q) * derivative Q = 0 := by
    rw [derivative_sub]; linear_combination h
  rw [e] at t
  have := deriv_coeff_eq_zero_lem_4 t
  rw [mul_one, mul_eq_zero, sub_eq_zero, Nat.cast_inj] at this
  rcases this with h1 | h1
  · omega
  · exact hW (leadingCoeff_eq_zero.1 h1)


section CoreArithmeticNs2430

variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound]

theorem abelian_heights_finite_lem_8 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    (abelianHeightsDef_522 l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (CoreArithmeticNs2748 l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem deg_lt_lem_28 (a b c : towerBound) : ∃ u v : towerBound[X], v.Monic ∧ u.degree < v.degree ∧
    algebraMap towerBound (RatFunc towerBound) a / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) b) +
      2 * algebraMap towerBound (RatFunc towerBound) c / (RatFunc.X - algebraMap towerBound (RatFunc towerBound) b) ^ 2 =
    algebraMap towerBound[X] (RatFunc towerBound) u / algebraMap towerBound[X] (RatFunc towerBound) v := by
  refine ⟨C a * (X - C b) + C (2 * c), (X - C b) ^ 2, (monic_X_sub_C b).pow 2, ?_, ?_⟩
  · have h1 : (C a * (X - C b) + C (2 * c)).degree ≤ 1 := by compute_degree
    refine h1.trans_lt ?_
    rw [degree_pow, degree_X_sub_C]
    decide
  · have coeff_ne_zero_of_val_lem : (RatFunc.X - algebraMap towerBound (RatFunc towerBound) b) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
    simp only [map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_ofNat]
    field_simp

theorem deg_lt_lem_32 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    ∃ U B : towerBound[X], B.Monic ∧ U.degree < B.degree ∧
      zmodDef_102 l C = algebraMap towerBound[X] (RatFunc towerBound) (X * B + U) / algebraMap towerBound[X] (RatFunc towerBound) B := by
  obtain ⟨U, B, hB, h_step_hyp_6948, hs⟩ := deg_sum_lt_lem_6 (abelian_heights_finite_lem_8 l C).toFinset
    (fun T => algebraMap towerBound (RatFunc towerBound) ((derivative (f l)).eval (wittSubspaceDef_1026 T)) /
        (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) +
      2 * algebraMap towerBound (RatFunc towerBound) ((f l).eval (wittSubspaceDef_1026 T)) /
        (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) ^ 2) (fun T _ => deg_lt_lem_28 _ _ _)
  refine ⟨U, B, hB, h_step_hyp_6948, ?_⟩
  rw [zmodDef_102, finsum_mem_eq_finite_toFinset_sum _ (abelian_heights_finite_lem_8 l C), hs, map_add, map_mul,
    RatFunc.algebraMap_X, add_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hB.ne_zero)]

theorem abelian_heights_iff_lem_56 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] : (CoreArithmeticNs3878 l C).Monic := by
  rw [CoreArithmeticNs3878, finprod_mem_eq_finite_toFinset_prod _ (abelian_heights_finite_lem_8 l C)]
  exact monic_prod_of_monic _ _ (fun T _ => monic_X_sub_C _)

theorem abelian_heights_iff_lem (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (t : towerBound) :
    (CoreArithmeticNs3878 l C).eval t = 0 ↔ ∃ T ∈ abelianHeightsDef_522 l C, t = wittSubspaceDef_1026 T := by
  rw [CoreArithmeticNs3878, finprod_mem_eq_finite_toFinset_prod _ (abelian_heights_finite_lem_8 l C), eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem abelian_heights_eq_lem_1268 (l : towerBound) : IsCoeffNatDegLePred2 (f l) 3 1 := by
  have h1 : IsCoeffNatDegLePred2 (X - 1 : towerBound[X]) 1 1 :=
    abelian_heights_prop_lem_284 (abelian_heights_prop_lem_472 coeff_nat_deg_eq_lem_46 (coeff_nat_deg_eq_lem_6 (p := (1 : towerBound[X])) (by simp))) rfl (by ring)
  have h2 : IsCoeffNatDegLePred2 (X - C l) 1 1 := abelian_heights_prop_lem_284 (abelian_heights_prop_lem_472 coeff_nat_deg_eq_lem_46 (coeff_nat_deg_eq_lem_6 (by simp))) rfl (by ring)
  exact abelian_heights_prop_lem_284 (abelian_heights_prop_lem_2 (abelian_heights_prop_lem_2 coeff_nat_deg_eq_lem_46 h1) h2) rfl (by ring)

theorem abelian_heights_eq_lem_1252 {l : towerBound} (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) : Squarefree (f l) := by
  have e : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [e]
  refine Separable.squarefree ((separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : towerBound) - 1 ≠ 0).isUnit
  · exact IsCoprime.mul_left
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm h_ne_zero_hyp_608)).isUnit)
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm val_fld_1682)).isUnit)

theorem abelian_heights_ne_zero_lem_384 (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] :
    (nat_deg_exists_lem l C : towerBound) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.card_pos (α := C)).ne'

end CoreArithmeticNs2430

theorem abelian_heights_not_of_deriv_coprime_lem [CharZero K] {f A B : K[X]} (c : K) (hf : Squarefree f) (hcop : IsCoprime A B)
    (hA : 0 < A.natDegree)
    (h : f * (derivative A * B - A * derivative B) ^ 2 = A ^ 2 * (A + C c * B) * B) : False := by
  have h_ne_zero_hyp_1368 : A ≠ 0 := by rintro rfl; simp at hA
  have h_not_hyp_8 : ¬ IsUnit A := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hA; exact lt_irrefl 0 hA
  obtain ⟨π, hπ, h_mem_hyp_3446⟩ := WfDvdMonoid.exists_irreducible_factor h_not_hyp_8 h_ne_zero_hyp_1368
  obtain ⟨k, u, hu, h_step_hyp_5882⟩ := WfDvdMonoid.max_power_factor h_ne_zero_hyp_1368 hπ
  have h_dvd_hyp_116 : ¬ π ∣ B := fun hB => hπ.not_isUnit (hcop.isUnit_of_dvd' h_mem_hyp_3446 hB)
  have hp : Prime π := hπ.prime
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exfalso; rw [pow_zero, one_mul] at h_step_hyp_5882; exact hu (h_step_hyp_5882 ▸ h_mem_hyp_3446)
    · exact ⟨j, rfl⟩
  set w := C ((j : K) + 1) * derivative π * u * B + π * (derivative u * B - u * derivative B)
    with hw
  have hW : derivative A * B - A * derivative B = π ^ j * w := by
    rw [h_step_hyp_5882, hw]
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have h_dvd_hyp_206 : ¬ π ∣ w := by
    intro hd
    have h1 : π ∣ C ((j : K) + 1) * derivative π * u * B := by
      have := dvd_sub hd (dvd_mul_right π (derivative u * B - u * derivative B))
      rwa [hw, add_sub_cancel_right] at this
    have nat_deg_lt_fld_2 : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
    rcases hp.dvd_or_dvd h1 with h1 | h1
    · rcases hp.dvd_or_dvd h1 with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h1 | h1
        · have hu1 : IsUnit (C ((j : K) + 1)) := isUnit_C.2 (Ne.isUnit (Nat.cast_add_one_ne_zero j))
          exact hπ.not_isUnit (isUnit_of_dvd_unit h1 hu1)
        · have core_arithmetic_exists_lem_828 : derivative π ≠ 0 := fun h0 => by
            rw [derivative_eq_zero.1 h0] at nat_deg_lt_fld_2; exact lt_irrefl 0 nat_deg_lt_fld_2
          have := natDegree_le_of_dvd h1 core_arithmetic_exists_lem_828
          have := natDegree_derivative_le π
          omega
      · exact hu h1
    · exact h_dvd_hyp_116 h1
  rw [hW] at h
  have h' : π ^ (2 * j) * (f * w ^ 2) = π ^ (2 * j) * (π ^ 2 * (u ^ 2 * (A + C c * B) * B)) := by
    linear_combination h + (A + π ^ (j + 1) * u) * (A + C c * B) * B * h_step_hyp_5882
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h'
  have h_coprime_hyp_34 : IsCoprime (π ^ 2) (w ^ 2) := ((hπ.coprime_iff_not_dvd).2 h_dvd_hyp_206).pow
  have hf2 : π ^ 2 ∣ f := h_coprime_hyp_34.dvd_of_dvd_mul_right ⟨_, h2⟩
  exact hπ.not_isUnit (hf π (by rw [← sq]; exact hf2))

theorem abelian_heights_eq_lem_268 (h_step_hyp_56214 : IsAbelianHeightsNeZeroPred58) : MatrixLinearNs848 := by
  intro towerBound _ _ _ l h_ne_zero_hyp_608 val_fld_1682 C _ hD
  have hQR : Q l C ^ 3 = R l C ^ 2 := by
    simp [MatrixLinearNs90, abelianHeightsDef_854, abelianHeightsDef_766, derivCoeffSumDef] at hD
    linear_combination hD
  have hn := abelian_heights_ne_zero_lem_384 l C
  obtain ⟨r, hQ, hR⟩ : ∃ r : towerBound, Q l C = r ^ 2 ∧ R l C = r ^ 3 := by
    by_cases hq : Q l C = 0
    · refine ⟨0, by simp [hq], ?_⟩
      have : R l C ^ 2 = 0 := by rw [← hQR, hq]; ring
      simpa using this
    · refine ⟨R l C / Q l C, ?_, ?_⟩
      · field_simp
        linear_combination hQR
      · field_simp
        linear_combination R l C * hQR
  obtain ⟨e, he⟩ : ∃ e : towerBound, e = (nat_deg_exists_lem l C : towerBound) * r - polynomial_rings_le_lem_2 l / 3 := ⟨_, rfl⟩
  obtain ⟨e2, matrix_linear_eq_lem_6442⟩ : ∃ e2 : towerBound, e2 = -(polynomial_rings_le_lem_2 l / 3) - 2 * (nat_deg_exists_lem l C : towerBound) * r := ⟨_, rfl⟩
  have h_step_hyp_19510 : 9 * (nat_deg_exists_lem l C : towerBound) ^ 2 * Q l C = polynomial_rings_le_lem_2 l ^ 2 - 3 * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C) := by
    unfold Q; field_simp
  have h_step_hyp_33862 : 2 * (nat_deg_exists_lem l C : towerBound) ^ 3 * R l C =
      2 * polynomial_rings_le_lem_2 l ^ 3 / 27 - polynomial_rings_le_lem_2 l * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C) / 3 + (-4 * polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C - 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C) := by
    unfold R; field_simp
  have c1 : l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C = e ^ 2 + 2 * e * e2 := by
    rw [he, matrix_linear_eq_lem_6442]; linear_combination (1 / 3 : towerBound) * h_step_hyp_19510 - 3 * (nat_deg_exists_lem l C : towerBound) ^ 2 * hQ
  have c0 : -4 * polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C - 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C = -(e ^ 2 * e2) := by
    have := c1
    rw [he, matrix_linear_eq_lem_6442] at this ⊢
    linear_combination -h_step_hyp_33862 + 2 * (nat_deg_exists_lem l C : towerBound) ^ 3 * hR + (polynomial_rings_le_lem_2 l / 3) * this
  have c2 : polynomial_rings_le_lem_2 l = -(2 * e + e2) := by rw [he, matrix_linear_eq_lem_6442]; ring
  have hg : g l C = (X - Polynomial.C e) ^ 2 * (X - Polynomial.C e2) := by
    rw [g, c0, c1, c2]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨U, B, hB, h_step_hyp_6948, hX⟩ := deg_lt_lem_32 l C
  have h2 := h_step_hyp_56214 towerBound l h_ne_zero_hyp_608 val_fld_1682 C
  rw [hg] at h2
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h2
  set A := X * B + U - Polynomial.C e * B with hA
  have hB0 := hB.ne_zero
  have h_nat_deg_hyp_10 : A.natDegree = B.natDegree + 1 := by
    have hXB : (X * B).natDegree = B.natDegree + 1 := by
      exact natDegree_X_mul hB0
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : (U - Polynomial.C e * B).natDegree < (X * B).natDegree := by
      rw [hXB]
      have := natDegree_le_natDegree h_step_hyp_6948.le
      have := natDegree_C_mul_le e B
      have := natDegree_sub_le U (Polynomial.C e * B)
      omega
    rw [show A = X * B + (U - Polynomial.C e * B) by rw [hA]; ring,
      natDegree_add_eq_left_of_natDegree_lt polynomial_rings_le_of_mvpoly_poly_lem_152, hXB]
  have h_ne_zero_hyp_1368 : A ≠ 0 := by intro h0; rw [h0] at h_nat_deg_hyp_10; simp at h_nat_deg_hyp_10
  obtain ⟨A1, hA1⟩ := gcd_dvd_left A B
  obtain ⟨WittSubspaceNs1172, hB1⟩ := gcd_dvd_right A B
  have h_coprime_eq_hyp_2 := isCoprime_div_gcd_div_gcd (p := A) hB0
  have h_ne_zero_hyp_1506 : gcd A B ≠ 0 := gcd_ne_zero_of_right hB0
  generalize gcd A B = G at hA1 hB1 h_coprime_eq_hyp_2 h_ne_zero_hyp_1506
  have hcop : IsCoprime A1 WittSubspaceNs1172 := by
    rw [hA1, hB1, mul_div_cancel_left₀ _ h_ne_zero_hyp_1506, mul_div_cancel_left₀ _ h_ne_zero_hyp_1506] at h_coprime_eq_hyp_2
    exact h_coprime_eq_hyp_2
  have h_ne_zero_hyp_138 : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at hA1; exact h_ne_zero_hyp_1368 hA1
  have h_ne_zero_hyp_238 : WittSubspaceNs1172 ≠ 0 := by rintro rfl; rw [mul_zero] at hB1; exact hB0 hB1
  have h_nat_deg_hyp_56 : A1.natDegree = WittSubspaceNs1172.natDegree + 1 := by
    rw [hA1, natDegree_mul h_ne_zero_hyp_1506 h_ne_zero_hyp_138] at h_nat_deg_hyp_10
    rw [hB1, natDegree_mul h_ne_zero_hyp_1506 h_ne_zero_hyp_238] at h_nat_deg_hyp_10
    omega
  have h_step_hyp_62182 : zmodDef_102 l C = algebraMap towerBound[X] (RatFunc towerBound) (A1 + Polynomial.C e * WittSubspaceNs1172) /
      algebraMap towerBound[X] (RatFunc towerBound) WittSubspaceNs1172 := by
    rw [hX, show X * B + U = G * (A1 + Polynomial.C e * WittSubspaceNs1172) by
        linear_combination hA1 - hA + Polynomial.C e * hB1,
      hB1, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero h_ne_zero_hyp_1506)]
  rw [h_step_hyp_62182, deriv_eq_lem_98 _ _ h_ne_zero_hyp_238] at h2
  have h_eq_hyp_8044 := RatFunc.algebraMap_ne_zero h_ne_zero_hyp_238
  refine abelian_heights_not_of_deriv_coprime_lem (e - e2) (abelian_heights_eq_lem_1252 h_ne_zero_hyp_608 val_fld_1682) hcop (by omega) ?_
  apply RatFunc.algebraMap_injective towerBound
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add] at h2
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h2 ⊢
  field_simp at h2
  linear_combination h2

theorem deriv_eq_lem_872 {p : K[X]} {a : ℕ} {α : K} (h : IsCoeffNatDegLePred2 p a α) : IsCoeffNatDegLePred2 (p ^ 2) (a + a) (α * α) := by
  rw [sq]; exact abelian_heights_prop_lem_2 h h

theorem deriv_prop_lem_46 (f N B N' B' : K[X]) (a c1 c0 : K)
    (CoreArithmeticNs3744 : f * (derivative N * B - N * derivative B) ^ 2 =
      (N ^ 3 + C a * N ^ 2 * B + C c1 * N * B ^ 2 + C c0 * B ^ 3) * B)
    (E2 : f * (derivative N' * B' - N' * derivative B') ^ 2 =
      (N' ^ 3 + C a * N' ^ 2 * B' + C c1 * N' * B' ^ 2 + C c0 * B' ^ 3) * B') :
    f * (derivative (N * B' - N' * B) * (B * B') - (N * B' - N' * B) * derivative (B * B')) *
        ((derivative N * B - N * derivative B) * B' ^ 2 +
          (derivative N' * B' - N' * derivative B') * B ^ 2) =
      (N * B' - N' * B) * (N ^ 2 * B' ^ 2 + N * N' * (B * B') + N' ^ 2 * B ^ 2 +
        C a * (N * B' + N' * B) * (B * B') + C c1 * (B * B') ^ 2) * (B * B') := by
  simp only [derivative_mul, derivative_sub]
  linear_combination B' ^ 4 * CoreArithmeticNs3744 - B ^ 4 * E2

section CoreArithmeticNs3086

variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound]

theorem poly_deriv_eq_lem_46 (h_step_hyp_56214 : IsAbelianHeightsNeZeroPred58) (l : towerBound) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] {U B : towerBound[X]} (hB : B.Monic)
    (hX : zmodDef_102 l C = algebraMap towerBound[X] (RatFunc towerBound) (X * B + U) / algebraMap towerBound[X] (RatFunc towerBound) B) :
    f l * (derivative (X * B + U) * B - (X * B + U) * derivative B) ^ 2 =
      ((X * B + U) ^ 3 + Polynomial.C (polynomial_rings_le_lem_2 l) * (X * B + U) ^ 2 * B +
        Polynomial.C (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C) * (X * B + U) * B ^ 2 +
        Polynomial.C (-4 * polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C - 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C) * B ^ 3) * B := by
  have h := h_step_hyp_56214 towerBound l h_ne_zero_hyp_608 val_fld_1682 C
  rw [hX, deriv_eq_lem_98 _ _ hB.ne_zero, g] at h
  have hB' := RatFunc.algebraMap_ne_zero hB.ne_zero
  apply RatFunc.algebraMap_injective towerBound
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h ⊢
  field_simp at h
  linear_combination h

theorem abelian_heights_le_lem_1076 {l : towerBound} (C C' : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] [Finite C']
    (h : CoreArithmeticNs3878 l C = CoreArithmeticNs3878 l C') : C ≤ C' := by
  intro T hT
  by_cases h0 : T = 0
  · rw [h0]; exact C'.zero_mem
  obtain ⟨T', ⟨h_scheme_eq_hyp_4, h_step_hyp_24714⟩, hx⟩ := (abelian_heights_iff_lem l C' (wittSubspaceDef_1026 T)).1
    (by rw [← h]; exact (abelian_heights_iff_lem l C (wittSubspaceDef_1026 T)).2 ⟨T, ⟨hT, h0⟩, rfl⟩)
  cases T with
  | zero => exact absurd rfl h0
  | some x y hxy =>
    cases T' with
    | zero => exact absurd (Set.mem_singleton_iff.2 rfl) h_step_hyp_24714
    | some x' y' hxy' =>
      simp only [wittSubspaceDef_1026] at hx
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · subst hy; exact h_scheme_eq_hyp_4
      · subst hy
        have := C'.neg_mem h_scheme_eq_hyp_4
        rwa [WeierstrassCurve.Affine.Point.neg_some] at this

theorem abelian_heights_eq_lem_2056 (h_step_hyp_15736 : IsAbelianHeightsEqPred664) (h_step_hyp_56214 : IsAbelianHeightsNeZeroPred58) (h_step_hyp_12096 : IsAbelianHeightsNeZeroPred64) : CoreArithmeticNs3086 := by
  intro towerBound _ _ _ l h_ne_zero_hyp_608 val_fld_1682 C C' _ _ hn core_arithmetic_eq_lem_15176
  have hP : P l C = P l C' := by simpa [derivCoeffSumDef] using congrFun core_arithmetic_eq_lem_15176 2
  have hQ : Q l C = Q l C' := by simpa [derivCoeffSumDef] using congrFun core_arithmetic_eq_lem_15176 3
  have hR : R l C = R l C' := by simpa [derivCoeffSumDef] using congrFun core_arithmetic_eq_lem_15176 4
  have core_arithmetic_le_lem_1142 := abelian_heights_ne_zero_lem_384 l C
  have h_eq_hyp_1548 := abelian_heights_ne_zero_lem_384 l C'
  have core_arithmetic_eq_lem_1284 : lin_indep_iff_of_mvpoly_poly_lem l C = lin_indep_iff_of_mvpoly_poly_lem l C' := by
    unfold Q at hQ; rw [hn] at hQ
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ h_eq_hyp_1548))).1 hQ
    linear_combination this / 15
  have polynomial_rings_eq_lem_2624 : matrix_linear_iff_of_mvpoly_poly_lem_2 l C = matrix_linear_iff_of_mvpoly_poly_lem_2 l C' := by
    unfold R at hR; rw [hn, core_arithmetic_eq_lem_1284] at hR
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ h_eq_hyp_1548))).1 hR
    linear_combination -this / 7
  have hp : p l C = p l C' := by unfold P at hP; linear_combination hP
  obtain ⟨U, B, hB, h_step_hyp_6948, hX⟩ := deg_lt_lem_32 l C
  obtain ⟨U', B', hB', h_matrix_eq_hyp_2, hX'⟩ := deg_lt_lem_32 l C'
  have CoreArithmeticNs3744 := poly_deriv_eq_lem_46 h_step_hyp_56214 l h_ne_zero_hyp_608 val_fld_1682 C hB hX
  have E2 := poly_deriv_eq_lem_46 h_step_hyp_56214 l h_ne_zero_hyp_608 val_fld_1682 C' hB' hX'
  rw [← core_arithmetic_eq_lem_1284, ← polynomial_rings_eq_lem_2624] at E2
  have coreArithmeticDef_2274 := deriv_prop_lem_46 _ _ _ _ _ _ _ _ CoreArithmeticNs3744 E2
  have h_step_hyp_30444 : zmodDef_102 l C = zmodDef_102 l C' := by
    by_contra coeff_ne_zero_of_val_lem
    set W := (X * B + U) * B' - (X * B' + U') * B with h_eq_hyp_5796
    have h_prod_ne_zero_hyp_6 : W ≠ 0 := by
      intro h0; apply coeff_ne_zero_of_val_lem
      rw [hX, hX', div_eq_div_iff (RatFunc.algebraMap_ne_zero hB.ne_zero)
        (RatFunc.algebraMap_ne_zero hB'.ne_zero), ← map_mul, ← map_mul]
      congr 1; linear_combination h0
    have h_nat_deg_eq_hyp_30 : (B * B').natDegree = B.natDegree + B'.natDegree := hB.natDegree_mul hB'
    have hj : W.natDegree < B.natDegree + B'.natDegree := by
      rw [← h_nat_deg_eq_hyp_30]
      refine natDegree_lt_natDegree h_prod_ne_zero_hyp_6 ?_
      have hW : W = U * B' - U' * B := by rw [h_eq_hyp_5796]; ring
      rw [hW]
      have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have h_deg_ne_hyp : B'.degree ≠ ⊥ := degree_ne_bot.2 hB'.ne_zero
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right h_deg_ne_hyp h_step_hyp_6948
      · rw [degree_mul, degree_mul, add_comm B.degree]; exact WithBot.add_lt_add_right hB0 h_matrix_eq_hyp_2
    have hN : IsCoeffNatDegLePred2 (X * B + U) (B.natDegree + 1) 1 := by
      have := natDegree_le_natDegree h_step_hyp_6948.le
      exact abelian_heights_prop_lem_284 (abelian_heights_prop_lem_4 (abelian_heights_prop_lem_2 coeff_nat_deg_eq_lem_46 (nat_deg_eq_zero_lem_16 hB)) (coeff_nat_deg_eq_lem_6 (by omega))) (by omega)
        (by ring)
    have hN' : IsCoeffNatDegLePred2 (X * B' + U') (B'.natDegree + 1) 1 := by
      have := natDegree_le_natDegree h_matrix_eq_hyp_2.le
      exact abelian_heights_prop_lem_284 (abelian_heights_prop_lem_4 (abelian_heights_prop_lem_2 coeff_nat_deg_eq_lem_46 (nat_deg_eq_zero_lem_16 hB')) (coeff_nat_deg_eq_lem_6 (by omega))) (by omega)
        (by ring)
    have combinatoricsGraphDef_90 := deriv_prop_lem_60 hN (nat_deg_eq_zero_lem_16 hB) (D := B.natDegree + B.natDegree) (by omega)
    have h_nat_deg_eq_hyp_24 := deriv_prop_lem_60 hN' (nat_deg_eq_zero_lem_16 hB') (D := B'.natDegree + B'.natDegree) (by omega)
    have hS := abelian_heights_prop_lem_4 (abelian_heights_prop_lem_2 combinatoricsGraphDef_90 (deriv_eq_lem_872 (nat_deg_eq_zero_lem_16 hB')))
      (abelian_heights_prop_lem_284 (abelian_heights_prop_lem_2 h_nat_deg_eq_hyp_24 (deriv_eq_lem_872 (nat_deg_eq_zero_lem_16 hB))) (add_comm _ _) rfl)
    have h_eq_hyp_7050 := abelian_heights_prop_lem_2 (nat_deg_eq_zero_lem_16 hB) (nat_deg_eq_zero_lem_16 hB')
    have h_prod_eq_hyp_8 : IsCoeffNatDegLePred2 W W.natDegree W.leadingCoeff := ⟨le_rfl, rfl⟩
    have h_nat_deg_eq_hyp := deriv_prop_lem_60 h_prod_eq_hyp_8 h_eq_hyp_7050 (D := W.natDegree + (B.natDegree + B'.natDegree) - 1) (by omega)
    have hL := abelian_heights_prop_lem_2 (abelian_heights_prop_lem_2 (abelian_heights_eq_lem_1268 l) h_nat_deg_eq_hyp) hS
    have hS1 := abelian_heights_prop_lem_2 (deriv_eq_lem_872 hN) (deriv_eq_lem_872 (nat_deg_eq_zero_lem_16 hB'))
    have hS2 := abelian_heights_prop_lem_2 (abelian_heights_prop_lem_2 hN hN') h_eq_hyp_7050
    have val_fld_3972 := abelian_heights_prop_lem_2 (deriv_eq_lem_872 hN') (deriv_eq_lem_872 (nat_deg_eq_zero_lem_16 hB))
    have val_fld_1558 := abelian_heights_eq_lem_2196 (abelian_heights_prop_lem_2 (abelian_heights_prop_lem_2 (coeff_nat_deg_eq_lem_24 (polynomial_rings_le_lem_2 l))
      (abelian_heights_prop_lem_4 (abelian_heights_prop_lem_2 hN (nat_deg_eq_zero_lem_16 hB')) (abelian_heights_prop_lem_284 (abelian_heights_prop_lem_2 hN' (nat_deg_eq_zero_lem_16 hB)) (by omega) rfl)))
      h_eq_hyp_7050)
    have val_fld_2704 := abelian_heights_eq_lem_2196 (abelian_heights_eq_lem_2196 (abelian_heights_prop_lem_2 (coeff_nat_deg_eq_lem_24 (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C)) (deriv_eq_lem_872 h_eq_hyp_7050)))
    have hSig := abelian_heights_prop_lem_4 (abelian_heights_prop_lem_4 (abelian_heights_prop_lem_4 (abelian_heights_prop_lem_4 hS1 (abelian_heights_prop_lem_284 hS2 (by omega) rfl))
      (abelian_heights_prop_lem_284 val_fld_3972 (by omega) rfl)) (abelian_heights_prop_lem_284 val_fld_1558 (by omega) rfl)) (abelian_heights_prop_lem_284 val_fld_2704 (by omega) rfl)
    have h_eq_hyp_2992 := abelian_heights_prop_lem_2 (abelian_heights_prop_lem_2 h_prod_eq_hyp_8 hSig) h_eq_hyp_7050
    rw [← coreArithmeticDef_2274] at h_eq_hyp_2992
    have hc := h_eq_hyp_2992.2.symm.trans (abelian_heights_prop_lem_284 hL (by omega) rfl).2
    have hlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_prod_ne_zero_hyp_6
    have hcast : ((2 * W.natDegree : ℕ) : towerBound) = ((2 * (B.natDegree + B'.natDegree) + 3 : ℕ) : towerBound) := by
      push_cast at hc ⊢
      apply mul_left_cancel₀ hlc
      linear_combination -hc
    have := Nat.cast_injective hcast
    omega
  have hM : M l (MatrixLinearNs596 l C - MatrixLinearNs596 l C') = 0 := by
    have h1 := h_step_hyp_15736 towerBound l C
    have h2 := h_step_hyp_15736 towerBound l C'
    have h_step_hyp_25070 : abelianHeightsDef_156 l C = abelianHeightsDef_156 l C' := by unfold abelianHeightsDef_156; rw [h_step_hyp_30444, hn]
    rw [h_step_hyp_25070, h2, hp] at h1
    unfold M at h1 ⊢
    rw [abelian_heights_exists_lem_68]
    linear_combination h1
  have hL := (h_step_hyp_12096 towerBound l h_ne_zero_hyp_608 val_fld_1682 (MatrixLinearNs596 l C - MatrixLinearNs596 l C') 0 0 (by simp [hM])).1
  rw [sub_eq_zero] at hL
  have hnR : ((nat_deg_exists_lem l C' : ℕ) : RatFunc towerBound) ≠ 0 := by
    rw [← map_natCast (algebraMap towerBound (RatFunc towerBound))]
    exact (_root_.map_ne_zero _).2 h_eq_hyp_1548
  have hD0 := RatFunc.algebraMap_ne_zero (abelian_heights_iff_lem_56 l C).ne_zero
  have h_eq_hyp_2818 := RatFunc.algebraMap_ne_zero (abelian_heights_iff_lem_56 l C').ne_zero
  unfold MatrixLinearNs596 at hL
  rw [hn, div_eq_div_iff (mul_ne_zero hnR hD0) (mul_ne_zero hnR h_eq_hyp_2818)] at hL
  have h_deriv_hyp_20 : derivative (CoreArithmeticNs3878 l C) * CoreArithmeticNs3878 l C' = CoreArithmeticNs3878 l C * derivative (CoreArithmeticNs3878 l C') := by
    apply RatFunc.algebraMap_injective towerBound
    rw [map_mul, map_mul]
    apply mul_left_cancel₀ hnR
    linear_combination hL
  have h_eq_hyp_594 := abelian_heights_eq_of_deriv_lem_10 (abelian_heights_iff_lem_56 l C) (abelian_heights_iff_lem_56 l C') h_deriv_hyp_20
  exact le_antisymm (abelian_heights_le_lem_1076 C C' h_eq_hyp_594) (abelian_heights_le_lem_1076 C' C h_eq_hyp_594.symm)

end CoreArithmeticNs3086

theorem abelian_heights_ne_zero_lem_12 (h_step_hyp_56214 : IsAbelianHeightsNeZeroPred58) : IsAbelianHeightsNeZeroPred20 := by
  intro towerBound _ _ _ l h_ne_zero_hyp_608 val_fld_1682 C _
  refine ⟨?_, abelian_heights_eq_lem_268 h_step_hyp_56214 towerBound l h_ne_zero_hyp_608 val_fld_1682 C⟩
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 val_fld_1682
  simp [abelianHeightsDef_526, abelianHeightsDef_498, abelianHeightsDef_204, derivCoeffSumDef, a]
  field_simp
  ring

end

end AbelianHeightsNs446.V.AbelianHeightsNs80
