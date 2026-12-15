import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs2230
open Polynomial IntermediateField Module
open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_eq_lem_688 (u : K) : k⟮u⁻¹⟯ = k⟮u⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k u)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k u⁻¹)

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (core_arithmetic_eq_lem_15176 : v ∈ Q) (p : k[X]) : aeval v p ∈ Q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hQ c) (pow_mem core_arithmetic_eq_lem_15176 n)

theorem val_iff_lem_102 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {c : k}
    (hc : c ≠ 0) : Q.valuation (algebraMap k K c) = 1 := by
  have h1 := (Q.valuation_le_one_iff _).2 (hQ c⁻¹)
  have h0 : Q.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h1
  exact le_antisymm ((Q.valuation_le_one_iff _).2 (hQ c)) ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1)

theorem mvpoly_poly_mem_lem_304 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (core_arithmetic_eq_lem_15176 : Q.valuation v < 1) (q : k[X]) (hq : q.coeff 0 ≠ 0) : Q.valuation (aeval v q) = 1 := by
  have h_step_hyp_46874 : v ∈ Q := (Q.valuation_le_one_iff _).1 core_arithmetic_eq_lem_15176.le
  conv_lhs => rw [← divX_mul_X_add q]
  rw [map_add, map_mul, aeval_X, aeval_C, Valuation.map_add_eq_of_lt_right, val_iff_lem_102 Q hQ hq]
  rw [val_iff_lem_102 Q hQ hq, map_mul]
  calc _ ≤ 1 * Q.valuation v := by
        rw [one_mul]
        exact mul_le_of_le_one_left' ((Q.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 Q hQ h_step_hyp_46874 _))
    _ < 1 := by rw [one_mul]; exact core_arithmetic_eq_lem_15176

theorem mvpoly_poly_weighted_homog_iff_lem (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (abs_sum_le_lem_246 : v ≠ 0) (core_arithmetic_eq_lem_15176 : Q.valuation v < 1) (a b : ℕ) (r s : k[X]) (hr : r.coeff 0 ≠ 0)
    (hs : s.coeff 0 ≠ 0) : v ^ a * aeval v r / (v ^ b * aeval v s) ∈ Q ↔ b ≤ a := by
  rw [← Q.valuation_le_one_iff, map_div₀, map_mul, map_mul, map_pow, map_pow,
    mvpoly_poly_mem_lem_304 Q hQ core_arithmetic_eq_lem_15176 r hr, mvpoly_poly_mem_lem_304 Q hQ core_arithmetic_eq_lem_15176 s hs, mul_one, mul_one]
  have h0 : 0 < Q.valuation v := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 abs_sum_le_lem_246)
  rw [div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 core_arithmetic_eq_lem_15176]

theorem poly_coeff_exists_lem_6 (p : k[X]) (hp : p ≠ 0) :
    ∃ (a : ℕ) (q : k[X]), p = (Polynomial.X : k[X]) ^ a * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  exact ⟨_, q, by simpa using h, fun h0 => hn (by simpa using X_dvd_iff.2 h0)⟩

theorem artin_galois_mem_of_val_lem {v : K} (hK : k⟮v⟯ = ⊤) (Q P : ValuationSubring K)
    (hQ : ∀ a : k, algebraMap k K a ∈ Q) (hP : ∀ a : k, algebraMap k K a ∈ P) (abs_sum_le_lem_246 : v ≠ 0)
    (h_step_hyp_46874 : Q.valuation v < 1) (mvpolyPolyMatrixDef_154 : P.valuation v < 1) (y : K) (hy : y ∈ Q) : y ∈ P := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k y).1 (by rw [hK]; exact mem_top)
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨a, r', rfl, hr'⟩ := poly_coeff_exists_lem_6 r hr
  obtain ⟨b, s', rfl, hs'⟩ := poly_coeff_exists_lem_6 s hs
  simp only [map_mul, map_pow, aeval_X] at hy ⊢
  exact (mvpoly_poly_weighted_homog_iff_lem P hP abs_sum_le_lem_246 mvpolyPolyMatrixDef_154 a b r' s' hr' hs').2 ((mvpoly_poly_weighted_homog_iff_lem Q hQ abs_sum_le_lem_246 h_step_hyp_46874 a b r' s' hr' hs').1 hy)


theorem val_lt_lem_98 (Q : ValuationSubring K) {u : K} (hu : u ∉ Q) : Q.valuation u⁻¹ < 1 := by
  have h1 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  refine lt_of_le_of_ne ((Q.valuation_le_one_iff _).2 h1) fun h => hu ?_
  rw [← Q.valuation_le_one_iff, ← inv_inv u, map_inv₀, h, inv_one]

theorem submodule_le_lem_210 (j : K →ₐ[k] k⸨X⸩) (c : k) : (j (algebraMap k K c)).order = 0 := by
  rw [j.commutes, LaurentSeries.algebraMap_apply]; exact HahnSeries.order_C

theorem artin_galois_eq_lem_9116 (j : K →ₐ[k] k⸨X⸩) {y : K} (hy : y ≠ 0) : (j y⁻¹).order = -(j y).order := by
  have h1 : j y ≠ 0 := (map_ne_zero j).2 hy
  have h2 : j y⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hy)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hy, map_one, HahnSeries.order_one] at this
  omega

theorem artin_galois_prop_lem_1378 (h_step_hyp_36616 : ArtinGaloisStruct568) (j : K →ₐ[k] k⸨X⸩) {u : K} (hu : k⟮u⟯ = ⊤)
    (ho : (j u).order < 0) : MilnorWood.Field.IsArtinGaloisExistsPred56 j u := by
  obtain ⟨MatrixLinearNs342, -, h_step_hyp_54458⟩ := (h_step_hyp_36616 k K).2 j
  have h_step_hyp_33274 : ∀ a : k, algebraMap k K a ∈ MatrixLinearNs342 := fun a => (h_step_hyp_54458 _).1 (by rw [submodule_le_lem_210])
  have hu0 : u ≠ 0 := by rintro rfl; simp at ho
  have h_step_hyp_29102 : u ∉ MatrixLinearNs342 := fun h => absurd ((h_step_hyp_54458 u).2 h) (not_le.2 ho)
  rintro P hP ⟨y, h_step_hyp_56252, hy⟩
  by_contra hu'
  have := artin_galois_mem_of_val_lem (by rw [artin_galois_eq_lem_688]; exact hu) P MatrixLinearNs342 hP h_step_hyp_33274 (inv_ne_zero hu0)
    (val_lt_lem_98 P hu') (val_lt_lem_98 MatrixLinearNs342 h_step_hyp_29102) y h_step_hyp_56252
  exact absurd ((h_step_hyp_54458 y).2 this) (not_le.2 hy)

theorem artin_galois_eq_lem_32 {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    convex_measure_eq_lem_122 k u = Algebra.adjoin k {u} := by
  let R := Algebra.adjoin k {u}
  let e : k[X] ≃ₐ[k] R := (AlgEquiv.ofInjective (aeval u) (transcendental_iff_injective.1 ht)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k u).symm)
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff k z).1 (by rw [hu]; exact mem_top)
    exact ⟨⟨_, aeval_mem_adjoin_singleton k u⟩, ⟨_, aeval_mem_adjoin_singleton k u⟩, h⟩
  have hb := IsIntegrallyClosed.integralClosure_eq_bot R K
  ext x
  change x ∈ integralClosure R K ↔ x ∈ R
  rw [hb, Algebra.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem submodule_ne_zero_lem_2 {u : K} (ht : Transcendental k u) : Transcendental k u⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.1 h)

theorem submodule_mem_lem_244 {u : K} (hu0 : u ≠ 0) (n : ℕ) (p : k[X]) :
    u⁻¹ ^ n * aeval u p ∈
      (Algebra.adjoin k {u}).toSubmodule ⊔ (Algebra.adjoin k {u⁻¹}).toSubmodule := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
  | monomial i c =>
    rw [aeval_monomial]
    rcases le_total n i with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_left
      have : u⁻¹ ^ n * (algebraMap k K c * u ^ (n + m)) = algebraMap k K c * u ^ m := by
        rw [pow_add, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u) m)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_right
      have : u⁻¹ ^ (i + m) * (algebraMap k K c * u ^ i) = algebraMap k K c * u⁻¹ ^ m := by
        rw [pow_add, inv_pow, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u⁻¹) m)

theorem artin_galois_prop_lem_54 {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    IsFunctionField k K := by
  refine ⟨⟨u, ht, Module.finite_of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.2 hu]; omega)⟩,
    fun x hx => ?_⟩
  have hi : IsIntegral (Algebra.adjoin k {u}) x := hx.isIntegral.tower_top
  have hx' : x ∈ Algebra.adjoin k {u} := by
    rw [← artin_galois_eq_lem_32 ht hu]; exact hi
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  by_cases hp : p.natDegree = 0
  · exact ⟨p.coeff 0, by rw [eq_C_of_natDegree_eq_zero hp]; simp⟩
  · have hp0 : p ≠ 0 := fun h => hp (by simp [h])
    exact absurd (IsAlgebraic.of_aeval p hp
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 hp0)) hx) ht

theorem artin_galois_eq_lem_6382 [PerfectField k] (hB : CoreArithmeticStruct334) {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    MilnorWood.IsFinrankEventuallyPred k K 0 := by
  have hF := artin_galois_prop_lem_54 ht hu
  have hu0 : u ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have h_step_hyp_9298 := hB.val_fld_1666 k K hF.1 u ht
  obtain ⟨-, hH⟩ := (hB.val_fld_2050 k K).2 hF
  obtain ⟨-, hr⟩ := hH _ _ h_step_hyp_9298.1
  refine ((hB.val_fld_2050 k K).1 0).2 ⟨hF, ?_⟩
  rw [← hr]
  have : Subsingleton (H (convex_measure_eq_lem_122 k u) (convex_measure_eq_lem_122 k u⁻¹)) := by
    apply Submodule.Quotient.subsingleton_iff.2
    apply Submodule.comap_subtype_eq_top.2
    intro x hx
    obtain ⟨n, hn⟩ := (h_step_hyp_9298.2.2.1 x).1 hx
    rw [artin_galois_eq_lem_32 ht hu, Algebra.adjoin_singleton_eq_range_aeval] at hn
    obtain ⟨p, hp⟩ := hn
    have hx' : x = u⁻¹ ^ n * aeval u p := by
      have hp' : aeval u p = u ^ n * x := hp
      rw [hp', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
    rw [hx', artin_galois_eq_lem_32 ht hu, artin_galois_eq_lem_32 (submodule_ne_zero_lem_2 ht) (by rw [artin_galois_eq_lem_688]; exact hu)]
    exact submodule_mem_lem_244 hu0 n p
  exact Module.finrank_zero_of_subsingleton

theorem coprime_eq_lem [PerfectField k] (hB : CoreArithmeticStruct334) (h_step_hyp_56438 : IsFinrankIffPred10) (j : K →ₐ[k] k⸨X⸩)
    (hg : MilnorWood.IsFinrankEventuallyPred k K 0) (ht : ∃ t, (j t).order = 1) :
    ∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0 := by
  have val_fld_2332 := Set.encard_eq_zero.1 (hB.card_le_of_prime_lem_16 k K 0 j hg ht).1.2
  have h1 : (1 : ℕ) ∉ {m : ℕ | ∀ f ∈ regularOff j, f.order ≠ -(m : ℤ)} := by
    rw [val_fld_2332]; simp
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at h1
  obtain ⟨f, hf, hfo⟩ := h1
  obtain ⟨y, hy, rfl⟩ := ((hB.prime_abs_eq_lem k K 0 j hg ht).1 f).1 hf
  have hyo : (j y).order = -((1 : ℕ) : ℤ) := by simpa using hfo
  obtain ⟨-, hd, -⟩ := h_step_hyp_56438 k K 0 j hg ht y 1 hy hyo one_pos
  exact ⟨y, finrank_eq_one_iff_eq_top.1 hd, by rw [hyo]; norm_num⟩

end ArtinGaloisNs2230

theorem ArtinGaloisNs2230 : IsCoreArithmeticEqPred666 := by
  intro hB h_step_hyp_56438 k K _ _ _ _
  refine ⟨fun u ht hu => ⟨ArtinGaloisNs2230.artin_galois_eq_lem_6382 hB ht hu, ArtinGaloisNs2230.artin_galois_eq_lem_32 ht hu⟩, ?_⟩
  intro j hg ht
  refine ⟨ArtinGaloisNs2230.coprime_eq_lem hB h_step_hyp_56438 j hg ht, fun u hu ho => ?_⟩
  have hoff := ArtinGaloisNs2230.artin_galois_prop_lem_1378 hB.val_fld_996 j hu ho
  refine ⟨hoff, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j u).order = -(n : ℤ) := ⟨(-(j u).order).toNat, by omega⟩
  obtain ⟨-, hd, -⟩ := h_step_hyp_56438 k K 0 j hg ht u n hoff hn (by omega)
  rw [IntermediateField.finrank_eq_one_iff_eq_top.2 hu] at hd
  omega

end Arithmetic2.SmoothCurve
