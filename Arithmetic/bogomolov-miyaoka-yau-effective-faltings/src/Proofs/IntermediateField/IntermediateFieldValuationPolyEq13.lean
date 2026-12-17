import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4863
open Polynomial IntermediateField Module
open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_eq_lem_1203 (u : K) : k⟮u⁻¹⟯ = k⟮u⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k u)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k u⁻¹)

theorem aux_sym_8037 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (aux_sym_6589 : v ∈ Q) (p : k[X]) : aeval v p ∈ Q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hQ c) (pow_mem aux_sym_6589 n)

theorem alg_hom_eq_lem_71 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {c : k}
    (hc : c ≠ 0) : Q.valuation (algebraMap k K c) = 1 := by
  have h1 := (Q.valuation_le_one_iff _).2 (hQ c⁻¹)
  have h0 : Q.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h1
  exact le_antisymm ((Q.valuation_le_one_iff _).2 (hQ c)) ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1)

theorem aux_sym_10227 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (aux_sym_6589 : Q.valuation v < 1) (q : k[X]) (hq : q.coeff 0 ≠ 0) : Q.valuation (aeval v q) = 1 := by
  have h_step_41411 : v ∈ Q := (Q.valuation_le_one_iff _).1 aux_sym_6589.le
  conv_lhs => rw [← divX_mul_X_add q]
  rw [map_add, map_mul, aeval_X, aeval_C, Valuation.map_add_eq_of_lt_right, alg_hom_eq_lem_71 Q hQ hq]
  rw [alg_hom_eq_lem_71 Q hQ hq, map_mul]
  calc _ ≤ 1 * Q.valuation v := by
        rw [one_mul]
        exact mul_le_of_le_one_left' ((Q.valuation_le_one_iff _).2 (aux_sym_8037 Q hQ h_step_41411 _))
    _ < 1 := by rw [one_mul]; exact aux_sym_6589

theorem aux_iff_lem_47 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (aux_sym_10642 : v ≠ 0) (aux_sym_6589 : Q.valuation v < 1) (a b : ℕ) (r s : k[X]) (hr : r.coeff 0 ≠ 0)
    (hs : s.coeff 0 ≠ 0) : v ^ a * aeval v r / (v ^ b * aeval v s) ∈ Q ↔ b ≤ a := by
  rw [← Q.valuation_le_one_iff, map_div₀, map_mul, map_mul, map_pow, map_pow,
    aux_sym_10227 Q hQ aux_sym_6589 r hr, aux_sym_10227 Q hQ aux_sym_6589 s hs, mul_one, mul_one]
  have h0 : 0 < Q.valuation v := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 aux_sym_10642)
  rw [div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 aux_sym_6589]

theorem poly_coeff_ne_zero_lem_5 (p : k[X]) (hp : p ≠ 0) :
    ∃ (a : ℕ) (q : k[X]), p = (Polynomial.X : k[X]) ^ a * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  exact ⟨_, q, by simpa using h, fun h0 => hn (by simpa using X_dvd_iff.2 h0)⟩

theorem aux_lem_421 {v : K} (hK : k⟮v⟯ = ⊤) (Q P : ValuationSubring K)
    (hQ : ∀ a : k, algebraMap k K a ∈ Q) (hP : ∀ a : k, algebraMap k K a ∈ P) (aux_sym_10642 : v ≠ 0)
    (h_step_41411 : Q.valuation v < 1) (aux_sym_10432 : P.valuation v < 1) (y : K) (hy : y ∈ Q) : y ∈ P := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k y).1 (by rw [hK]; exact mem_top)
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨a, r', rfl, hr'⟩ := poly_coeff_ne_zero_lem_5 r hr
  obtain ⟨b, s', rfl, hs'⟩ := poly_coeff_ne_zero_lem_5 s hs
  simp only [map_mul, map_pow, aeval_X] at hy ⊢
  exact (aux_iff_lem_47 P hP aux_sym_10642 aux_sym_10432 a b r' s' hr' hs').2 ((aux_iff_lem_47 Q hQ aux_sym_10642 h_step_41411 a b r' s' hr' hs').1 hy)


theorem aux_lt_lem_418 (Q : ValuationSubring K) {u : K} (hu : u ∉ Q) : Q.valuation u⁻¹ < 1 := by
  have h1 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  refine lt_of_le_of_ne ((Q.valuation_le_one_iff _).2 h1) fun h => hu ?_
  rw [← Q.valuation_le_one_iff, ← inv_inv u, map_inv₀, h, inv_one]

theorem alg_hom_lem_167 (j : K →ₐ[k] k⸨X⸩) (c : k) : (j (algebraMap k K c)).order = 0 := by
  rw [j.commutes, LaurentSeries.algebraMap_apply]; exact HahnSeries.order_C

theorem eq_of_laurent_lem_23 (j : K →ₐ[k] k⸨X⸩) {y : K} (hy : y ≠ 0) : (j y⁻¹).order = -(j y).order := by
  have h1 : j y ≠ 0 := (map_ne_zero j).2 hy
  have h2 : j y⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hy)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hy, map_one, HahnSeries.order_one] at this
  omega

theorem of_laurent_alg_hom_lem_8 (h_step_32314 : laurentAlgHomDef_13) (j : K →ₐ[k] k⸨X⸩) {u : K} (hu : k⟮u⟯ = ⊤)
    (ho : (j u).order < 0) : aux_sym_7962.Field.laurentAlgHomDef_5 j u := by
  obtain ⟨aux_sym_1158, -, h_step_48230⟩ := (h_step_32314 k K).2 j
  have h_step_29317 : ∀ a : k, algebraMap k K a ∈ aux_sym_1158 := fun a => (h_step_48230 _).1 (by rw [alg_hom_lem_167])
  have hu0 : u ≠ 0 := by rintro rfl; simp at ho
  have h_step_25717 : u ∉ aux_sym_1158 := fun h => absurd ((h_step_48230 u).2 h) (not_le.2 ho)
  rintro P hP ⟨y, h_step_49800, hy⟩
  by_contra hu'
  have := aux_lem_421 (by rw [aux_eq_lem_1203]; exact hu) P aux_sym_1158 hP h_step_29317 (inv_ne_zero hu0)
    (aux_lt_lem_418 P hu') (aux_lt_lem_418 aux_sym_1158 h_step_25717) y h_step_49800
  exact absurd ((h_step_48230 y).2 this) (not_le.2 hy)

theorem aux_eq_lem_61 {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    aux_sym_354 k u = Algebra.adjoin k {u} := by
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

theorem aux_lem_4827 {u : K} (ht : Transcendental k u) : Transcendental k u⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.1 h)

theorem aeval_mem_of_poly_lem_8 {u : K} (hu0 : u ≠ 0) (n : ℕ) (p : k[X]) :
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

theorem aux_lem_730 {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    auxDef_3164 k K := by
  refine ⟨⟨u, ht, Module.finite_of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.2 hu]; omega)⟩,
    fun x hx => ?_⟩
  have hi : IsIntegral (Algebra.adjoin k {u}) x := hx.isIntegral.tower_top
  have hx' : x ∈ Algebra.adjoin k {u} := by
    rw [← aux_eq_lem_61 ht hu]; exact hi
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  by_cases hp : p.natDegree = 0
  · exact ⟨p.coeff 0, by rw [eq_C_of_natDegree_eq_zero hp]; simp⟩
  · have hp0 : p ≠ 0 := fun h => hp (by simp [h])
    exact absurd (IsAlgebraic.of_aeval p hp
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 hp0)) hx) ht

theorem aux_lem_20361 [PerfectField k] (hB : AuxStruct230) {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    aux_sym_7962.auxDef_11259 k K 0 := by
  have hF := aux_lem_730 ht hu
  have hu0 : u ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have h_step_8171 := hB.aux_sym_2939 k K hF.1 u ht
  obtain ⟨-, hH⟩ := (hB.aux_sym_3531 k K).2 hF
  obtain ⟨-, hr⟩ := hH _ _ h_step_8171.1
  refine ((hB.aux_sym_3531 k K).1 0).2 ⟨hF, ?_⟩
  rw [← hr]
  have : Subsingleton (H (aux_sym_354 k u) (aux_sym_354 k u⁻¹)) := by
    apply Submodule.Quotient.subsingleton_iff.2
    apply Submodule.comap_subtype_eq_top.2
    intro x hx
    obtain ⟨n, hn⟩ := (h_step_8171.2.2.1 x).1 hx
    rw [aux_eq_lem_61 ht hu, Algebra.adjoin_singleton_eq_range_aeval] at hn
    obtain ⟨p, hp⟩ := hn
    have hx' : x = u⁻¹ ^ n * aeval u p := by
      have hp' : aeval u p = u ^ n * x := hp
      rw [hp', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
    rw [hx', aux_eq_lem_61 ht hu, aux_eq_lem_61 (aux_lem_4827 ht) (by rw [aux_eq_lem_1203]; exact hu)]
    exact aeval_mem_of_poly_lem_8 hu0 n p
  exact Module.finrank_zero_of_subsingleton

theorem aux_lem_52 [PerfectField k] (hB : AuxStruct230) (h_step_49945 : finrankDef_72) (j : K →ₐ[k] k⸨X⸩)
    (hg : aux_sym_7962.auxDef_11259 k K 0) (ht : ∃ t, (j t).order = 1) :
    ∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0 := by
  have aux_sym_3898 := Set.encard_eq_zero.1 (hB.aux_sym_7455 k K 0 j hg ht).1.2
  have h1 : (1 : ℕ) ∉ {m : ℕ | ∀ f ∈ regularOff_2 j, f.order ≠ -(m : ℤ)} := by
    rw [aux_sym_3898]; simp
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at h1
  obtain ⟨f, hf, hfo⟩ := h1
  obtain ⟨y, hy, rfl⟩ := ((hB.aux_sym_2113 k K 0 j hg ht).1 f).1 hf
  have hyo : (j y).order = -((1 : ℕ) : ℤ) := by simpa using hfo
  obtain ⟨-, hd, -⟩ := h_step_49945 k K 0 j hg ht y 1 hy hyo one_pos
  exact ⟨y, finrank_eq_one_iff_eq_top.1 hd, by rw [hyo]; norm_num⟩

end AuxNs4863

theorem AuxNs4863 : auxDef_3172 := by
  intro hB h_step_49945 k K _ _ _ _
  refine ⟨fun u ht hu => ⟨AuxNs4863.aux_lem_20361 hB ht hu, AuxNs4863.aux_eq_lem_61 ht hu⟩, ?_⟩
  intro j hg ht
  refine ⟨AuxNs4863.aux_lem_52 hB h_step_49945 j hg ht, fun u hu ho => ?_⟩
  have hoff := AuxNs4863.of_laurent_alg_hom_lem_8 hB.aux_sym_1918 j hu ho
  refine ⟨hoff, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j u).order = -(n : ℤ) := ⟨(-(j u).order).toNat, by omega⟩
  obtain ⟨-, hd, -⟩ := h_step_49945 k K 0 j hg ht u n hoff hn (by omega)
  rw [IntermediateField.finrank_eq_one_iff_eq_top.2 hu] at hd
  omega

end aux_sym_5167.AuxNs2369
