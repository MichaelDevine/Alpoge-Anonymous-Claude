import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ArtinGaloisNs1110

variable {k : Type} [Field k]

theorem artin_galois_eq_of_coeff_lem_8 {s : k⸨X⸩} {m : ℤ} (hm : s.coeff m ≠ 0) (hlt : ∀ n < m, s.coeff n = 0) :
    s.order = m := by
  have hs : s ≠ 0 := by rintro rfl; simp at hm
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  rw [not_le] at h
  exact hs (HahnSeries.coeff_order_eq_zero.1 (hlt _ h))

theorem coeff_eq_zero_lem_332 {s : k⸨X⸩} (hs : ∀ n ≤ 0, s.coeff n = 0) : s = 0 ∨ 1 ≤ s.order := by
  by_cases h : s = 0
  · exact Or.inl h
  · right
    by_contra h'
    rw [not_le] at h'
    exact h (HahnSeries.coeff_order_eq_zero.1 (hs _ (by omega)))

theorem coeff_le_lem_74 (q : k[X]) (n : ℤ) :
    (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff n =
      if n ≤ 0 then q.coeff (-n).toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i r =>
    rw [aeval_monomial, HahnSeries.single_pow, LaurentSeries.algebraMap_apply,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single, coeff_monomial]
    simp only [smul_neg, nsmul_eq_mul, mul_one, one_pow, smul_eq_mul]
    by_cases h1 : n = -(i : ℤ)
    · subst h1
      simp
    · simp only [h1, ↓reduceIte, mul_zero]
      by_cases h2 : n ≤ 0
      · have h3 : i ≠ (-n).toNat := by omega
        simp [h2, h3]
      · simp [h2]

theorem nat_deg_ne_zero_lem_18 {q : k[X]} (hq : q ≠ 0) :
    aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q ≠ 0 ∧
      (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).order = -(q.natDegree : ℤ) := by
  have hc : (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff (-(q.natDegree : ℤ)) ≠ 0 := by
    have h0 : -(q.natDegree : ℤ) ≤ 0 := by omega
    simp only [coeff_le_lem_74, h0, ↓reduceIte]
    simpa using hq
  refine ⟨fun h => by rw [h] at hc; simp at hc, artin_galois_eq_of_coeff_lem_8 hc fun n hn => ?_⟩
  rw [coeff_le_lem_74]
  split_ifs with h
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

theorem tendsto_eq_lem_608 (s : k⸨X⸩) (M : ℕ) (hs : ∀ n < -(M : ℤ), s.coeff n = 0) :
    ∃ P : k[X], ∀ n ≤ 0, (s - aeval (HahnSeries.single (-1 : ℤ) (1 : k)) P).coeff n = 0 := by
  refine ⟨∑ i ∈ Finset.range (M + 1), monomial i (s.coeff (-(i : ℤ))), fun n hn => ?_⟩
  rw [HahnSeries.coeff_sub, coeff_le_lem_74, finsetSum_coeff]
  simp only [hn, ↓reduceIte, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have : -(((-n).toNat : ℕ) : ℤ) = n := by omega
    rw [this, sub_self]
  · rw [Finset.mem_range] at h
    rw [hs n (by omega), sub_zero]

theorem artin_galois_eq_of_coeff_lem_2 {a b : k⸨X⸩} (ha : ∀ n < 0, a.coeff n = 0) (hb : b ≠ 0) (hbo : b.order < 0) :
    (a + b).order = b.order := by
  refine artin_galois_eq_of_coeff_lem_8 ?_ fun n hn => ?_
  · rw [HahnSeries.coeff_add, ha _ hbo, zero_add]
    exact mt HahnSeries.coeff_order_eq_zero.1 hb
  · rw [HahnSeries.coeff_add, ha _ (by omega), HahnSeries.coeff_eq_zero_of_lt_order hn, add_zero]

def tensor_liouville_le_lem_6 : Subring k⸨X⸩ where
  carrier := {s | 0 ≤ s.order}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    by_cases h : a + b = 0
    · simp [h]
    · exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  mul_mem' := by
    intro a b ha hb
    by_cases h1 : a = 0
    · simp [h1]
    by_cases h2 : b = 0
    · simp [h2]
    show 0 ≤ (a * b).order
    rw [HahnSeries.order_mul h1 h2]
    exact add_nonneg ha hb
  neg_mem' := by
    intro a ha
    show 0 ≤ (-a).order
    rw [HahnSeries.order_neg]
    exact ha

def submoduleIrredDef {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  toSubring := (tensor_liouville_le_lem_6 (k := k)).comap j.toRingHom
  mem_or_inv_mem' := by
    intro f
    by_cases h : 0 ≤ (j f).order
    · exact Or.inl h
    · right
      rw [not_le] at h
      have hf : j f ≠ 0 := by
        intro h0
        rw [h0, HahnSeries.order_zero] at h
        exact lt_irrefl _ h
      show 0 ≤ (j.toRingHom f⁻¹).order
      change 0 ≤ (j f⁻¹).order
      rw [map_inv₀]
      have := HahnSeries.order_mul hf (inv_ne_zero hf)
      rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at this
      omega

theorem artin_galois_iff_lem_114 {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    f ∈ submoduleIrredDef j ↔ 0 ≤ (j f).order := Iff.rfl

end ArtinGaloisNs1110

theorem artin_galois_eq_lem_2112 : IsWittSubspaceEqPred922 := by
  intro E matrix_linear_prop_lem_2132 matrix_linear_nonempty_lem_12 rev k K _ _ _ _ g G x y hG hH
  classical
  obtain ⟨h2, hsep, IsPolyCoeffNatDegLePred6, c, hc⟩ := id hG
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    simp at IsPolyCoeffNatDegLePred6
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, leadingCoeff_eq_zero] at hc
    exact h_ne_zero_hyp_1506 hc
  have h_lt_hyp_842 : 0 < G.natDegree := by omega
  obtain ⟨h_step_hyp_24818, h_tot_deg_le_hyp_84, h_mem_hyp_4030⟩ := rev k K g G hG
  have h_lt_hyp_1960 := h_mem_hyp_4030 x y hH
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (reflect (2 * g + 2) G).eval 0 = c * c := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (by omega), Nat.sub_zero, ← IsPolyCoeffNatDegLePred6, ← hc]
    rfl
  obtain ⟨jp, h_step_hyp_8258, h_step_hyp_31602, h_step_hyp_48082, -⟩ :=
    matrix_linear_nonempty_lem_12 k K _ _ _ h2 h_step_hyp_24818 h_tot_deg_le_hyp_84 h_lt_hyp_1960 0 c hc0 (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; ring)
  obtain ⟨matrix_linear_ne_zero_lem_760, h_lt_hyp_1772, h_step_hyp_22516, h_step_hyp_53058, -⟩ :=
    matrix_linear_nonempty_lem_12 k K _ _ _ h2 h_step_hyp_24818 h_tot_deg_le_hyp_84 h_lt_hyp_1960 0 (-c) (neg_ne_zero.mpr hc0) (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; ring)
  set T : k⸨X⸩ := HahnSeries.single (-1 : ℤ) 1 with hT
  have hx0 : x ≠ 0 := fun h => hH.1 (h ▸ isAlgebraic_zero)
  have h_step_hyp_53286 : (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) * T = 1 := by
    rw [hT, HahnSeries.single_mul_single]
    simp
  have jx : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 → j x = T := by
    intro j hj
    rw [map_zero, zero_add] at hj
    have h1 : j x * j x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    rw [hj] at h1
    calc j x = j x * (HahnSeries.single 1 1 * T) := by rw [h_step_hyp_53286, mul_one]
      _ = T := by rw [← mul_assoc, h1, one_mul]
  have h_eq_hyp_7558 := jx jp h_step_hyp_8258
  have h_eq_hyp_9280 := jx matrix_linear_ne_zero_lem_760 h_lt_hyp_1772
  have h_step_hyp_40106 : ∀ j : K →ₐ[k] k⸨X⸩, j x = T → ∀ p : k[X], j (aeval x p) = aeval T p := by
    intro j h p
    rw [← Polynomial.aeval_algHom_apply, h]
  set y' := y / x ^ (g + 1) with hy'
  have h_step_hyp_19990 : y = x ^ (g + 1) * y' := by
    rw [hy']
    field_simp
  have hsq : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 →
      j y' ^ 2 = aeval (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) (reflect (2 * g + 2) G) := by
    intro j hj
    rw [← map_pow, h_lt_hyp_1960.2.1, ← Polynomial.aeval_algHom_apply, hj, map_zero, zero_add]
  have matrix_linear_eq_lem_7668 : jp y' = -matrix_linear_ne_zero_lem_760 y' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq jp h_step_hyp_8258).trans (hsq matrix_linear_ne_zero_lem_760 h_lt_hyp_1772).symm) with h | h
    · exfalso
      have h' := congrArg (fun s : k⸨X⸩ => s.coeff 0) h
      simp only [h_step_hyp_48082, h_step_hyp_53058] at h'
      have h_step_hyp_60864 : (2 : k) * c = 0 := by linear_combination h'
      rcases mul_eq_zero.mp h_step_hyp_60864 with h3 | h3
      · exact h2 h3
      · exact hc0 h3
    · exact h
  have h_step_hyp_37528 : matrix_linear_ne_zero_lem_760 y = T ^ (g + 1) * matrix_linear_ne_zero_lem_760 y' := by rw [h_step_hyp_19990, map_mul, map_pow, h_eq_hyp_9280]
  have polynomial_rings_eq_of_mvpoly_poly_lem_792 : jp y = -matrix_linear_ne_zero_lem_760 y := by rw [h_step_hyp_37528, h_step_hyp_19990, map_mul, map_pow, h_eq_hyp_7558, matrix_linear_eq_lem_7668, mul_neg]
  have h_ne_zero_hyp_1660 : matrix_linear_ne_zero_lem_760 y' ≠ 0 := by
    intro h
    rw [h] at h_step_hyp_53058
    simp only [HahnSeries.coeff_zero] at h_step_hyp_53058
    exact hc0 (neg_eq_zero.mp h_step_hyp_53058.symm)
  have val_fld_2864 : T ≠ 0 := by simp [hT]
  have h_coeff_sum_eq_hyp : T.order = -1 := HahnSeries.order_single one_ne_zero
  have h_le_hyp_11494 : matrix_linear_ne_zero_lem_760 y ≠ 0 := by
    rw [h_step_hyp_37528]
    exact mul_ne_zero (pow_ne_zero _ val_fld_2864) h_ne_zero_hyp_1660
  have h_eq_hyp_1278 : (matrix_linear_ne_zero_lem_760 y).order = -((g : ℤ) + 1) := by
    rw [h_step_hyp_37528, HahnSeries.order_mul (pow_ne_zero _ val_fld_2864) h_ne_zero_hyp_1660, HahnSeries.order_pow, h_coeff_sum_eq_hyp, h_step_hyp_22516]
    simp
  have h_inj_hyp_344 : Function.Injective matrix_linear_ne_zero_lem_760 := matrix_linear_ne_zero_lem_760.toRingHom.injective
  have h_inj_hyp_96 : Function.Injective jp := jp.toRingHom.injective
  obtain ⟨-, -, hrep⟩ := matrix_linear_prop_lem_2132 k K G x y h2 hsep h_lt_hyp_842 hH
  let S := Algebra.adjoin k {x}
  let IC := integralClosure S K
  let V := ArtinGaloisNs1110.submoduleIrredDef matrix_linear_ne_zero_lem_760
  let IsMvpolyPolyIdealEqZeroPred6 : Subalgebra k K :=
    { toSubsemiring := V.toSubring.toSubsemiring
      algebraMap_mem' := fun a => by
        show 0 ≤ (matrix_linear_ne_zero_lem_760 (algebraMap k K a)).order
        rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] }
  let R : Subalgebra k K := IC.restrictScalars k ⊓ IsMvpolyPolyIdealEqZeroPred6
  have val_fld_892 : ∀ f, f ∈ R ↔ IsIntegral S f ∧ 0 ≤ (matrix_linear_ne_zero_lem_760 f).order := fun f => Iff.rfl
  have h_step_hyp_17634 : ∀ p q : k[X], matrix_linear_ne_zero_lem_760 (aeval x p + aeval x q * y) = aeval T p + aeval T q * matrix_linear_ne_zero_lem_760 y := by
    intro p q
    rw [map_add, map_mul, h_step_hyp_40106 matrix_linear_ne_zero_lem_760 h_eq_hyp_9280, h_step_hyp_40106 matrix_linear_ne_zero_lem_760 h_eq_hyp_9280]
  have h_step_hyp_15374 : ∀ p q : k[X], jp (aeval x p + aeval x q * y) =
      matrix_linear_ne_zero_lem_760 (aeval x p + aeval x q * y) + HahnSeries.C (-2 : k) * (aeval T q * matrix_linear_ne_zero_lem_760 y) := by
    intro p q
    rw [h_step_hyp_17634, map_add, map_mul, h_step_hyp_40106 jp h_eq_hyp_7558, h_step_hyp_40106 jp h_eq_hyp_7558, polynomial_rings_eq_of_mvpoly_poly_lem_792]
    simp only [map_neg, map_ofNat]
    ring
  have hC : (HahnSeries.C (-2 : k) : k⸨X⸩) ≠ 0 := by
    intro h
    rw [map_eq_zero_iff _ HahnSeries.C_injective, neg_eq_zero] at h
    exact h2 h
  have h_step_hyp_61872 : ∀ p q : k[X], q ≠ 0 → 0 ≤ (matrix_linear_ne_zero_lem_760 (aeval x p + aeval x q * y)).order →
      (jp (aeval x p + aeval x q * y)).order = -((q.natDegree : ℤ) + g + 1) := by
    intro p q hq hV
    obtain ⟨h_ne_zero_hyp_604, hQ⟩ := ArtinGaloisNs1110.nat_deg_ne_zero_lem_18 hq
    have hB0 : HahnSeries.C (-2 : k) * (aeval T q * matrix_linear_ne_zero_lem_760 y) ≠ 0 :=
      mul_ne_zero hC (mul_ne_zero h_ne_zero_hyp_604 h_le_hyp_11494)
    have h_step_hyp_1302 : (HahnSeries.C (-2 : k) * (aeval T q * matrix_linear_ne_zero_lem_760 y)).order =
        -((q.natDegree : ℤ) + g + 1) := by
      rw [HahnSeries.order_mul hC (mul_ne_zero h_ne_zero_hyp_604 h_le_hyp_11494), HahnSeries.order_mul h_ne_zero_hyp_604 h_le_hyp_11494,
        HahnSeries.order_C, hQ, h_eq_hyp_1278]
      ring
    rw [h_step_hyp_15374, ArtinGaloisNs1110.artin_galois_eq_of_coeff_lem_2 (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order
      (by omega)) hB0 (by rw [h_step_hyp_1302]; omega), h_step_hyp_1302]
  have h_mem_hyp_1630 : ∀ f ∈ R, (jp f).order = 0 ∨ (jp f).order ≤ -((g : ℤ) + 1) := by
    intro f hf
    obtain ⟨hI, hV⟩ := (val_fld_892 f).1 hf
    obtain ⟨p, q, rfl⟩ := ((hrep f).2).1 hI
    by_cases hq : q = 0
    · left
      subst hq
      rw [h_step_hyp_15374, h_step_hyp_17634] at *
      simp only [map_zero, zero_mul, mul_zero, add_zero] at hV ⊢
      refine le_antisymm ?_ hV
      by_cases hp : p = 0
      · simp [hp]
      · rw [(ArtinGaloisNs1110.nat_deg_ne_zero_lem_18 hp).2]
        omega
    · right
      rw [h_step_hyp_61872 p q hq hV]
      omega
  have hu : ∀ i : ℕ, ∃ u ∈ R, (jp u).order = -((i : ℤ) + g + 1) ∧ u ≠ 0 ∧
      ∀ n ≤ 0, (matrix_linear_ne_zero_lem_760 u).coeff n = 0 := by
    intro i
    have h_step_hyp_38152 : (X ^ i : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    obtain ⟨h_ne_zero_hyp_604, hQ⟩ := ArtinGaloisNs1110.nat_deg_ne_zero_lem_18 h_step_hyp_38152
    have hs : ∀ n < -((i + g + 1 : ℕ) : ℤ), (aeval T (X ^ i : k[X]) * matrix_linear_ne_zero_lem_760 y).coeff n = 0 := by
      intro n hn
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul h_ne_zero_hyp_604 h_le_hyp_11494, hQ, natDegree_X_pow, h_eq_hyp_1278]
      push_cast at hn
      omega
    obtain ⟨P, hP⟩ := ArtinGaloisNs1110.tendsto_eq_lem_608 _ _ hs
    have h_step_hyp_22494 : matrix_linear_ne_zero_lem_760 (aeval x (-P) + aeval x (X ^ i : k[X]) * y) =
        aeval T (X ^ i : k[X]) * matrix_linear_ne_zero_lem_760 y - aeval T P := by
      rw [h_step_hyp_17634, map_neg]
      ring
    have h_step_hyp_40776 : ∀ n ≤ 0, (matrix_linear_ne_zero_lem_760 (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).coeff n = 0 := by
      rw [h_step_hyp_22494]
      exact hP
    have hV : 0 ≤ (matrix_linear_ne_zero_lem_760 (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).order := by
      rcases ArtinGaloisNs1110.coeff_eq_zero_lem_332 h_step_hyp_40776 with h | h
      · rw [h, HahnSeries.order_zero]
      · omega
    have ho := h_step_hyp_61872 (-P) (X ^ i) h_step_hyp_38152 hV
    rw [natDegree_X_pow] at ho
    refine ⟨_, (val_fld_892 _).2 ⟨(hrep _).2.2 ⟨-P, X ^ i, rfl⟩, hV⟩, ho, ?_, h_step_hyp_40776⟩
    intro h0
    rw [h0, map_zero, HahnSeries.order_zero] at ho
    omega
  obtain ⟨u, h_mem_hyp_98, -, hu0, h_step_hyp_46644⟩ := hu 0
  have h_ne_zero_hyp_1838 : matrix_linear_ne_zero_lem_760 u ≠ 0 := fun h => hu0 (h_inj_hyp_344 (h.trans (map_zero matrix_linear_ne_zero_lem_760).symm))
  have hu1 : 1 ≤ (matrix_linear_ne_zero_lem_760 u).order := (ArtinGaloisNs1110.coeff_eq_zero_lem_332 h_step_hyp_46644).resolve_left h_ne_zero_hyp_1838
  have h_step_hyp_31246 : ∀ z : K, IsIntegral S z → ∃ N : ℕ, u ^ N * z ∈ R := by
    intro z hz
    refine ⟨(-(matrix_linear_ne_zero_lem_760 z).order).toNat, (val_fld_892 _).2 ⟨(((val_fld_892 u).1 h_mem_hyp_98).1.pow _).mul hz, ?_⟩⟩
    by_cases h_step_hyp_21172 : z = 0
    · simp [h_step_hyp_21172]
    have h_step_hyp_16642 : matrix_linear_ne_zero_lem_760 z ≠ 0 := fun h => h_step_hyp_21172 (h_inj_hyp_344 (h.trans (map_zero matrix_linear_ne_zero_lem_760).symm))
    rw [map_mul, map_pow, HahnSeries.order_mul (pow_ne_zero _ h_ne_zero_hyp_1838) h_step_hyp_16642, HahnSeries.order_pow,
      nsmul_eq_mul]
    have hN := Int.self_le_toNat (-(matrix_linear_ne_zero_lem_760 z).order)
    nlinarith
  have h_eq_hyp_7502 : ∀ f : K, ∃ c ∈ R, c ≠ 0 ∧ c * f ∈ R := by
    intro f
    obtain ⟨p, q, s, hs0, matrix_eq_lem_1888⟩ := (hrep f).1
    have h_step_hyp_59778 : IsIntegral S (aeval x s) := (hrep _).2.2 ⟨s, 0, by simp⟩
    have hfI : IsIntegral S (f * aeval x s) := (hrep _).2.2 ⟨p, q, matrix_eq_lem_1888⟩
    obtain ⟨WittSubspaceWeightNs10, h1⟩ := h_step_hyp_31246 _ h_step_hyp_59778
    obtain ⟨N2, h2'⟩ := h_step_hyp_31246 _ hfI
    have h_ne_zero_hyp_1960 : aeval x s ≠ 0 := fun h => hH.1 ⟨s, hs0, h⟩
    refine ⟨u ^ (WittSubspaceWeightNs10 + N2) * aeval x s, ?_, ?_, ?_⟩
    · have : u ^ (WittSubspaceWeightNs10 + N2) * aeval x s = u ^ N2 * (u ^ WittSubspaceWeightNs10 * aeval x s) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem h_mem_hyp_98 _) h1
    · exact mul_ne_zero (pow_ne_zero _ hu0) h_ne_zero_hyp_1960
    · have : u ^ (WittSubspaceWeightNs10 + N2) * aeval x s * f = u ^ WittSubspaceWeightNs10 * (u ^ N2 * (f * aeval x s)) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem h_mem_hyp_98 _) h2'
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨c, hc, hc0, hcz⟩ := h_eq_hyp_7502 z
    refine ⟨⟨c * z, hcz⟩, ⟨c, hc⟩, ?_⟩
    change z = c * z / c
    field_simp
  have h_step_hyp_54978 : IsIntegrallyClosed R := by
    rw [isIntegrallyClosed_iff K]
    intro z hz
    have hzV : IsIntegral V z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom V
        fun r => ((val_fld_892 r.1).1 r.2).2) (RingHom.id K) (by ext; rfl) hz
    have hzI : IsIntegral IC z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom IC
        fun r => ((val_fld_892 r.1).1 r.2).1) (RingHom.id K) (by ext; rfl) hz
    have h_step_hyp_3496 : IsIntegral S z := isIntegral_trans (A := IC) z hzI
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K).1 (inferInstance : IsIntegrallyClosed V) hzV
    have h_le_hyp_2276 : 0 ≤ (matrix_linear_ne_zero_lem_760 z).order := by
      rw [← hw]
      exact w.2
    exact ⟨⟨z, (val_fld_892 z).2 ⟨h_step_hyp_3496, h_le_hyp_2276⟩⟩, rfl⟩
  let A : Subalgebra k k⸨X⸩ := R.map jp
  have hA : ∀ f ∈ A, f.order = 0 ∨ f.order ≤ -((g : ℤ) + 1) := by
    rintro f ⟨r, hr, rfl⟩
    exact h_mem_hyp_1630 r hr
  refine (E.schemes_curves_prop_lem_330 k K g jp A ⟨fun f hf => ?_, ?_⟩
    (IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R jp h_inj_hyp_96).toRingEquiv)
    ⟨?_, fun f => ?_⟩).1
  · rcases hA f hf with h | h <;> omega
  · have h_closed_hyp_32 : {n : ℕ | ∀ f ∈ A, f.order ≠ -n} = (Finset.Icc 1 g : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
      constructor
      · intro h
        constructor
        · by_contra h0
          have hn : n = 0 := by omega
          apply h 1 A.one_mem
          simp [hn]
        · by_contra hn
          obtain ⟨v, h_mem_hyp_3984, hvo, -⟩ := hu (n - (g + 1))
          apply h (jp v) ⟨v, h_mem_hyp_3984, rfl⟩
          rw [hvo]
          omega
      · rintro ⟨h1, h2⟩ f hf
        rcases hA f hf with h | h <;> omega
    rw [h_closed_hyp_32, Set.encard_coe_eq_coe_finsetCard]
    simp
  · rintro _ ⟨r, -, rfl⟩
    exact ⟨r, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := h_eq_hyp_7502 f
    refine ⟨jp c, ⟨c, hc, rfl⟩, fun h => hc0 (h_inj_hyp_96 (h.trans (map_zero jp).symm)), ?_⟩
    rw [← map_mul]
    exact ⟨c * f, hcf, rfl⟩

end Arithmetic2.MilnorWood.ArtinGaloisNs490
