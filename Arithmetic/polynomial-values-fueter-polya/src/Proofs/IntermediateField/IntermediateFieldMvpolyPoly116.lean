module
public import Proofs.NumberField.NumberFieldPolyIdeal

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial AuxNs3019.AuxNs6255 IntermediateField

namespace AuxNs980

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

def aux_sym_137 (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem alg_hom_aeval_eq_of_poly_lem_12 (p : k[X]) : algebraMap k⟮t⟯ K (aux_sym_137 t p) = aeval t p := by
  rw [aux_sym_137, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

theorem aeval_eval_eq_of_poly_lem_17 (P : k[X][X]) :
    aeval y (P.map (aux_sym_137 t)) = P.eval₂ (aeval t).toRingHom y := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext alg_hom_aeval_eq_of_poly_lem_12

theorem aux_injective_lem_95 (ht : Transcendental k t) : Function.Injective (aux_sym_137 (k := k) t) := by
  intro p q h
  have := congrArg (algebraMap k⟮t⟯ K) h
  rw [alg_hom_aeval_eq_of_poly_lem_12, alg_hom_aeval_eq_of_poly_lem_12] at this
  exact (transcendental_iff_injective.mp ht) this

theorem aeval_ne_zero_lem_27 (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) : aeval t p ≠ 0 := fun h =>
  hp ((transcendental_iff_injective.mp ht) (h.trans (map_zero _).symm))

theorem aux_lem_142 (hM : AuxNs6188 G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem aux_sym_5582 (hM : AuxNs6188 G t y) : adjoin k⟮t⟯ {y} = ⊤ := by
  apply restrictScalars_injective k
  rw [adjoin_adjoin_left, restrictScalars_top, Set.singleton_union]
  exact hM.adjoin_eq

theorem poly_lem (hM : AuxNs6188 G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := aux_lem_142 hM
  rw [hM.natDegree_eq, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k⟮t⟯ y),
    aux_sym_5582 hM, IntermediateField.finrank_top']

theorem eq_zero_of_eval_lem_2 (hM : AuxNs6188 G t y) {P : k[X][X]} (hP : P.natDegree < G.natDegree)
    (h0 : P.eval₂ (aeval t).toRingHom y = 0) : P = 0 := by
  have := aux_lem_142 hM
  have hinj := aux_injective_lem_95 hM.transcendental
  have h1 : aeval y (P.map (aux_sym_137 t)) = 0 := by rw [aeval_eval_eq_of_poly_lem_17]; exact h0
  by_contra aux_sym_8036
  have hne' : P.map (aux_sym_137 t) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr aux_sym_8036
  have := natDegree_le_of_dvd (minpoly.dvd _ _ h1) hne'
  rw [poly_lem hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem aux_lem_12963 (p : k⟮t⟯[X]) :
    ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧ P.map (aux_sym_137 t) = C (aux_sym_137 t b) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P₁, b₁, hb₁, h₁⟩ := hp
    obtain ⟨P₂, b₂, hb₂, h₂⟩ := hq
    refine ⟨P₁ * C b₂ + P₂ * C b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, h₁, h₂, map_mul]
    ring
  | monomial m a =>
    by_cases ha : a = 0
    · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : K)).mp a.2
    have hs : aeval t s ≠ 0 := by
      intro h
      apply ha
      have : (a : K) = 0 := by rw [hrs, h, div_zero]
      exact_mod_cast this
    refine ⟨monomial m r, s, ?_, ?_⟩
    · rintro rfl
      simp at hs
    · rw [Polynomial.map_monomial, C_mul_monomial]
      congr 1
      apply (algebraMap k⟮t⟯ K).injective
      rw [map_mul, alg_hom_aeval_eq_of_poly_lem_12, alg_hom_aeval_eq_of_poly_lem_12, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem aux_lem_15144 (hM : AuxNs6188 G t y) (x : K) : ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧
    P.natDegree < G.natDegree ∧ P.eval₂ (aeval t).toRingHom y = aeval t b * x := by
  have := aux_lem_142 hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := aux_injective_lem_95 hM.transcendental
  have hx : x ∈ Algebra.adjoin k⟮t⟯ {y} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    show x ∈ adjoin k⟮t⟯ {y}
    rw [aux_sym_5582 hM]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hm : (minpoly k⟮t⟯ y).Monic := minpoly.monic hint
  have hm1 : minpoly k⟮t⟯ y ≠ 1 := by
    intro h
    have := poly_lem hM
    rw [h, natDegree_one] at this
    exact hM.natDegree_pos.ne this
  obtain ⟨P, b, hb, hP⟩ := aux_lem_12963 (p %ₘ minpoly k⟮t⟯ y)
  have hb' : aux_sym_137 t b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  refine ⟨P, b, hb, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hb', ← poly_lem hM]
    exact natDegree_modByMonic_lt _ hm hm1
  · rw [← aeval_eval_eq_of_poly_lem_17, hP, map_mul, aeval_C, aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _),
      alg_hom_aeval_eq_of_poly_lem_12]
    rfl

theorem aux_lem_15105 (hM : AuxNs6188 G t y) {H : k[X][X]} (hH : H.eval₂ (aeval t).toRingHom y = 0) :
    ∃ (E : k[X]) (Q : k[X][X]), E ≠ 0 ∧ C E * H = G * Q := by
  have := aux_lem_142 hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := aux_injective_lem_95 hM.transcendental
  set c := (G.map (aux_sym_137 t)).leadingCoeff with hc
  have hG : G.map (aux_sym_137 t) = C c * minpoly k⟮t⟯ y :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (minpoly.dvd _ _ (by rw [aeval_eval_eq_of_poly_lem_17]; exact hM.root))
      (by rw [natDegree_map_eq_of_injective hinj, poly_lem hM])
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, leadingCoeff_eq_zero, Polynomial.map_eq_zero_iff hinj]
    exact ne_zero_of_natDegree_gt hM.natDegree_pos
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y (p := H.map (aux_sym_137 t)) (by rw [aeval_eval_eq_of_poly_lem_17]; exact hH)
  obtain ⟨Q, E, hE, hQ⟩ := aux_lem_12963 (C c⁻¹ * q)
  refine ⟨E, Q, hE, ?_⟩
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hQ, hq, hG]
  have : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
  linear_combination (-(C (aux_sym_137 t E) * minpoly k⟮t⟯ y * q)) * this

end Model


section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

def aux_sym_5556 (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range (r + 1), C (C (μ.coeff i)) * P ^ i * C b ^ (r - i)

theorem eq_of_poly_lem_280 (f : R →+* S) (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) :
    (aux_sym_5556 μ P b r).map (mapRingHom f) = aux_sym_5556 (μ.map f) (P.map (mapRingHom f)) (b.map f) r := by
  simp [aux_sym_5556, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

def auxDef_11137 (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) : R :=
  (P.coeff j).coeff i * b.coeff i₀ - (P.coeff 0).coeff i₀ * ((C b).coeff j).coeff i

theorem eq_of_poly_ring_hom_lem_28 (f : R →+* S) (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) :
    auxDef_11137 (P.map (mapRingHom f)) (b.map f) j i i₀ = f (auxDef_11137 P b j i i₀) := by
  simp only [auxDef_11137, coeff_map, coeff_C, coe_mapRingHom, map_sub, map_mul]
  split_ifs <;> simp [coeff_map]

theorem eq_zero_of_poly_lem_5 (c : R) (b : R[X]) (j i i₀ : ℕ) : auxDef_11137 (C (C c * b)) b j i i₀ = 0 := by
  simp only [auxDef_11137, coeff_C]
  split_ifs <;> simp
  ring

def polySumDef_3 {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → R) : R[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1), C (C (c p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

theorem eq_of_ring_hom_lem_209 {n : ℕ} (f : R →+* S) (c : Fin (n + 1) × Fin (n + 1) → R) :
    (polySumDef_3 c).map (mapRingHom f) = polySumDef_3 (fun p => f (c p)) := by
  simp [polySumDef_3, Polynomial.map_sum]

theorem eq_of_poly_coeff_lem_3 {n : ℕ} {G : R[X][X]} (hG : G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n) :
    polySumDef_3 (coeffDef_3 n G) = G := by
  ext j i
  have h_step_12338 : ∀ p : Fin (n + 1) × Fin (n + 1),
      ((C (C (coeffDef_3 n G p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) : R[X][X]).coeff j).coeff i =
        if (p.2 : ℕ) = j ∧ (p.1 : ℕ) = i then (G.coeff j).coeff i else 0 := by
    intro p
    rw [coeff_mul_X_pow', ← C_mul, coeff_C]
    by_cases h2 : (p.2 : ℕ) = j
    · subst h2
      simp only [le_refl, ite_true, Nat.sub_self, C_mul_X_pow_eq_monomial, coeff_monomial, true_and, coeffDef_3]
      split_ifs with h1 <;> simp_all
    · have aux_sym_8036 : ¬ ((p.2 : ℕ) = j ∧ (p.1 : ℕ) = i) := fun h => h2 h.1
      simp only [aux_sym_8036, ite_false]
      split_ifs with h3 h4
      · exact absurd (by omega) h2
      · simp
      · rfl
  simp only [polySumDef_3, finsetSum_coeff, h_step_12338]
  by_cases hj : j ≤ n
  · by_cases hi : i ≤ n
    · rw [Finset.sum_eq_single (⟨⟨i, by omega⟩, ⟨j, by omega⟩⟩ : Fin (n + 1) × Fin (n + 1))]
      · simp
      · rintro ⟨a, b⟩ _ aux_sym_8036
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) aux_sym_8036
      · simp
    · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt ((hG.2 j).trans_lt (by omega))]
      rintro ⟨a, b⟩ _
      rw [ite_eq_right_iff]
      rintro ⟨_, h2⟩
      have := a.isLt
      omega
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (hG.1.trans_lt (by omega)), coeff_zero]
    rintro ⟨a, b⟩ _
    rw [ite_eq_right_iff]
    rintro ⟨h1, _⟩
    have := b.isLt
    omega

def coeffDef_19 [DecidableEq R] (P : R[X][X]) : Finset R := P.support.biUnion fun j => (P.coeff j).coeffs

theorem coeff_mem_lem_20 [DecidableEq R] {P : R[X][X]} {j i : ℕ} (h : (P.coeff j).coeff i ≠ 0) :
    (P.coeff j).coeff i ∈ coeffDef_19 P := by
  refine Finset.mem_biUnion.mpr ⟨j, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

theorem aux_sym_10008 [DecidableEq R] {P : R[X][X]} {z : R} (hz : z ∈ coeffDef_19 P) : z ≠ 0 := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.mp hj
  exact mem_support_iff.mp hi

theorem aux_lem_477 (f : R →+* S) (p : S[X]) (h : ∀ i, p.coeff i ∈ Set.range f) : ∃ q : R[X], q.map f = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr h)

theorem poly_eq_lem_168 (f : R →+* S) (P : S[X][X]) (h : ∀ j i, (P.coeff j).coeff i ∈ Set.range f) :
    ∃ Q : R[X][X], Q.map (mapRingHom f) = P :=
  aux_lem_477 (mapRingHom f) P fun j => by
    obtain ⟨q, hq⟩ := aux_lem_477 f (P.coeff j) (h j)
    exact ⟨q, hq⟩

theorem ne_zero_of_poly_ring_hom_lem_4 [Nontrivial S] (f : R →+* S) {p : R[X]} {m : ℕ} (h : IsUnit (p.coeff m)) :
    p.map f ≠ 0 := fun h0 => (h.map f).ne_zero (by rw [← coeff_map, h0, coeff_zero])

end Algebra

section h_step_4113
variable {A k : Type} [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]

def auxDef_9520 (S : Finset k) : A :=
  ∏ z ∈ S, ((IsLocalization.sec (nonZeroDivisors A) z).1 * (IsLocalization.sec (nonZeroDivisors A) z).2)

theorem ne_zero_of_finset_lem_28 {S : Finset k} (hS : ∀ z ∈ S, z ≠ 0) : auxDef_9520 (A := A) S ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun z hz => mul_ne_zero ?_ (nonZeroDivisors.coe_ne_zero _)
  intro h0
  have := IsLocalization.sec_spec (nonZeroDivisors A) z
  rw [h0, map_zero] at this
  have hs : algebraMap A k (IsLocalization.sec (nonZeroDivisors A) z).2 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsLocalization.sec (nonZeroDivisors A) z).2.prop
  exact mul_ne_zero (hS z hz) hs this

variable (S : Finset k) (hS : ∀ z ∈ S, z ≠ 0) (R : Type) [CommRing R] [Algebra A R]
  [IsLocalization.Away (auxDef_9520 (A := A) S) R] (h : IsUnit (algebraMap A k (auxDef_9520 S)))
include hS

theorem aux_injective_lem_7 : Function.Injective (IsLocalization.Away.lift (auxDef_9520 S) h : R →+* k) := by
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [(IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors (ne_zero_of_finset_lem_28 hS))).eq_iff,
    (IsFractionRing.injective A k).eq_iff]

omit hS in
theorem localization_eq_lem_3 {z : k} (hz : z ∈ S) :
    ∃ u : R, IsUnit u ∧ IsLocalization.Away.lift (auxDef_9520 S) h u = z := by
  set a := (IsLocalization.sec (nonZeroDivisors A) z).1
  set s := (IsLocalization.sec (nonZeroDivisors A) z).2
  have hdvd : a * (s : A) ∣ auxDef_9520 S := Finset.dvd_prod_of_mem _ hz
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := R) (auxDef_9520 (A := A) S)
  have ha : IsUnit (algebraMap A R a) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_right a _).trans hdvd)) hunit
  have hs : IsUnit (algebraMap A R s) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_left _ a).trans hdvd)) hunit
  refine ⟨algebraMap A R a * ↑hs.unit⁻¹, ha.mul (Units.isUnit _), ?_⟩
  rw [map_mul, map_units_inv, IsUnit.unit_spec, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← IsLocalization.sec_spec (nonZeroDivisors A) z, mul_inv_cancel_right₀]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.prop

theorem of_localization_lem_3 {u : R} (hu : IsLocalization.Away.lift (auxDef_9520 S) h u ∈ S) : IsUnit u := by
  obtain ⟨v, aux_sym_6589, hvu⟩ := localization_eq_lem_3 S R h hu
  rwa [← aux_injective_lem_7 S hS R h hvu]

end h_step_4113

theorem eval_eq_lem_131 {k K : Type} [Field k] [Field K] [Algebra k K] (μ : k[X]) (P : k[X][X]) (b : k[X]) {r : ℕ}
    (hr : μ.natDegree ≤ r) {t y x : K} (hx : P.eval₂ (aeval t).toRingHom y = aeval t b * x) :
    (aux_sym_5556 μ P b r).eval₂ (aeval t).toRingHom y = aeval t b ^ r * aeval x μ := by
  rw [aeval_eq_sum_range' (n := r + 1) (by omega) x, Finset.mul_sum]
  simp only [aux_sym_5556, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_C, hx]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ : ∃ m, r = i + m := ⟨r - i, by simp at hi; omega⟩
  rw [Nat.add_sub_cancel_left, Algebra.smul_def]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
  ring

theorem poly_ne_zero_lem_29 {k : Type} [Field k] {P : k[X][X]} {b : k[X]} (hb : b ≠ 0)
    (h : ∀ c, P ≠ C (C c * b)) : ∃ j i, auxDef_11137 P b j i b.natDegree ≠ 0 := by
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  have hi₀ : b.coeff b.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hb
  apply h ((P.coeff 0).coeff b.natDegree / b.coeff b.natDegree)
  ext j i
  have key := aux_sym_3246 j i
  rw [auxDef_11137, sub_eq_zero] at key
  have hC : ∀ c : k, (C (C c * b)).coeff j = C c * (C b).coeff j := by
    intro c
    simp only [coeff_C]
    split_ifs <;> simp
  rw [hC, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact key

end AuxNs980

open AuxNs980 in
theorem aux_lem_33199 : AuxNs980 := by
  classical
  intro n ℘ _ K _ _ t y hM hnc
  obtain ⟨x, h_step_10291, h_step_27470⟩ : ∃ x : K, IsAlgebraic (auxDef_4370 ℘) x ∧ ∀ c, algebraMap _ K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, aux_lem_142 hM⟩, hcon⟩
  obtain ⟨μ, hμ0, h_step_17567⟩ := h_step_10291
  obtain ⟨P, b, aux_sym_989, hPdeg, hPx⟩ := aux_lem_15144 hM x
  obtain ⟨E, Q, h_step_4308, h_step_4984⟩ := aux_lem_15105 hM (H := aux_sym_5556 μ P b μ.natDegree)
    (by rw [eval_eq_lem_131 μ P b le_rfl hPx, h_step_17567, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply h_step_27470 c
    have hb' := aeval_ne_zero_lem_27 hM.transcendental aux_sym_989
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := poly_ne_zero_lem_29 aux_sym_989 hPb
  set G₀ := mvpolyIdealAlgHomDef ℘ with hG₀
  set d := G₀.natDegree
  have hlc : (G₀.coeff d).coeff (G₀.coeff d).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hM.natDegree_pos))
  set S : Finset (auxDef_4370 ℘) := coeffDef_19 P ∪ coeffDef_19 (C b) ∪ coeffDef_19 (C μ) ∪ coeffDef_19 (C E) ∪
    coeffDef_19 Q ∪ {auxDef_11137 P b j i b.natDegree, (G₀.coeff d).coeff (G₀.coeff d).natDegree} with h_step_25761
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    simp only [h_step_25761, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (((((h | h) | h) | h) | h) | h | h)
    all_goals first
      | exact aux_sym_10008 h
      | (subst h; assumption)
  have aux_sym_706 := ne_zero_of_finset_lem_28 (A := mvpolyDef_291 n ⧸ ℘) hS
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S)
  refine ⟨f, fun h_step_6568 => aux_sym_706 ?_, ?_⟩
  · rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_step_6568
  have h_step_34749 : IsUnit (algebraMap (mvpolyDef_291 n ⧸ ℘) (auxDef_4370 ℘) (auxDef_9520 S)) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr aux_sym_706).isUnit
  have h_step_18950 := aux_injective_lem_7 S hS (Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S)) h_step_34749
  have hrange := fun {z : auxDef_4370 ℘} (hz : z ∈ S) =>
    localization_eq_lem_3 S (Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S)) h_step_34749 hz
  have hU := fun {u : Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S)} (hu : _ ∈ S) =>
    of_localization_lem_3 S hS (Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S)) h_step_34749 (u := u) hu
  have h_step_26977 := IsLocalization.Away.lift_eq (S := Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S))
    (auxDef_9520 S) h_step_34749
  set ι := IsLocalization.Away.lift (S := Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S))
    (auxDef_9520 S) h_step_34749
  have aux_sym_4352 : ∀ T : (auxDef_4370 ℘)[X][X], coeffDef_19 T ⊆ S → ∀ j i, (T.coeff j).coeff i ∈ Set.range ι := by
    intro T hT j i
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · obtain ⟨u, -, hu⟩ := hrange (hT (coeff_mem_lem_20 h0))
      exact ⟨u, hu⟩
  have hr1 : ∀ p : (auxDef_4370 ℘)[X], coeffDef_19 (C p) ⊆ S → ∀ i, p.coeff i ∈ Set.range ι := by
    intro p hp i
    simpa using aux_sym_4352 (C p) hp 0 i
  have h_step_49431 : coeffDef_19 P ⊆ S := fun z hz => by simp [h_step_25761, hz]
  have h_step_25192 : coeffDef_19 (C b) ⊆ S := fun z hz => by simp [h_step_25761, hz]
  have h_step_21775 : coeffDef_19 (C μ) ⊆ S := fun z hz => by simp [h_step_25761, hz]
  have h_step_48122 : coeffDef_19 (C E) ⊆ S := fun z hz => by simp [h_step_25761, hz]
  have h_step_47852 : coeffDef_19 Q ⊆ S := fun z hz => by simp [h_step_25761, hz]
  obtain ⟨P', hP'⟩ := poly_eq_lem_168 ι P (aux_sym_4352 P h_step_49431)
  obtain ⟨Q', hQ'⟩ := poly_eq_lem_168 ι Q (aux_sym_4352 Q h_step_47852)
  obtain ⟨b', hb'⟩ := aux_lem_477 ι b (hr1 b h_step_25192)
  obtain ⟨μ', hμ'⟩ := aux_lem_477 ι μ (hr1 μ h_step_21775)
  obtain ⟨E', h_step_42058⟩ := aux_lem_477 ι E (hr1 E h_step_48122)
  obtain ⟨G', h_step_36803⟩ : ∃ G' : (Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S))[X][X],
      G' = polySumDef_3 (fun p => algebraMap (mvpolyDef_291 n ⧸ ℘) _ (Ideal.Quotient.mk ℘ (MvPolynomial.X p))) := ⟨_, rfl⟩
  have hG' : G'.map (mapRingHom ι) = G₀ := by
    rw [h_step_36803, eq_of_ring_hom_lem_209, hG₀, mvpolyIdealAlgHomDef, polySumDef_3]
    simp only [h_step_26977]
  have h_step_30246 : Function.Injective (Polynomial.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ h_step_18950)
  have aux_sym_8526 : C E' * aux_sym_5556 μ' P' b' μ.natDegree = G' * Q' := by
    apply h_step_30246
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, eq_of_poly_lem_280, coe_mapRingHom, h_step_42058, hμ', hP', hb', hG', hQ',
      h_step_4984]
  have hUp : ∀ (p' : (Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S))[X]) (p : (auxDef_4370 ℘)[X]),
      p'.map ι = p → p ≠ 0 → coeffDef_19 (C p) ⊆ S → IsUnit (p'.coeff p.natDegree) := by
    rintro p' p rfl hp hsub
    apply hU
    rw [← coeff_map]
    have hmem := coeff_mem_lem_20 (P := C (p'.map ι)) (j := 0) (i := (p'.map ι).natDegree)
      (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
    rw [coeff_C_zero] at hmem
    exact hsub hmem
  have h_step_2323 := hUp E' E h_step_42058 h_step_4308 h_step_48122
  have h_step_5851 := hUp b' b hb' aux_sym_989 h_step_25192
  have hμU := hUp μ' μ hμ' hμ0 h_step_21775
  have h_step_34755 : IsUnit (auxDef_11137 P' b' j i b.natDegree) := by
    apply hU
    rw [← eq_of_poly_ring_hom_lem_28, hP', hb']
    simp [h_step_25761]
  have h_step_28286 : IsUnit ((G'.coeff d).coeff (G₀.coeff d).natDegree) := by
    apply hU
    rw [show ι ((G'.coeff d).coeff (G₀.coeff d).natDegree) =
      ((G'.map (mapRingHom ι)).coeff d).coeff (G₀.coeff d).natDegree by simp [coeff_map], hG']
    simp [h_step_25761]
  intro F _ _ K' _ _ G t' y' h_step_25907 hM' aux_sym_8921 h_step_33749
  let φ : mvpolyDef_291 n ⧸ ℘ →+* F :=
    Ideal.Quotient.lift ℘ (MvPolynomial.aeval (coeffDef_3 n G)).toRingHom (fun p hp => h_step_33749.1 p hp)
  have hφ : ∀ p, φ (Ideal.Quotient.mk ℘ p) = MvPolynomial.aeval (coeffDef_3 n G) p := fun p => rfl
  have h_step_16012 : IsUnit (φ (auxDef_9520 S)) := by
    rw [← hf, hφ]
    exact h_step_33749.2.isUnit
  have h_step_51863 := IsLocalization.Away.lift_eq (S := Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S))
    (auxDef_9520 S) h_step_16012
  set ψ := IsLocalization.Away.lift (S := Localization.Away (auxDef_9520 (A := mvpolyDef_291 n ⧸ ℘) S))
    (auxDef_9520 S) h_step_16012
  have h_step_53658 : G'.map (mapRingHom ψ) = G := by
    rw [h_step_36803, eq_of_ring_hom_lem_209]
    conv_rhs => rw [← eq_of_poly_coeff_lem_3 (G := G) aux_sym_8921]
    congr 1
    funext p
    rw [h_step_51863, hφ, MvPolynomial.aeval_X]
  have h_step_43943 : G.coeff d ≠ 0 := by
    intro h0
    apply (h_step_28286.map ψ).ne_zero
    rw [← coeff_map, ← coe_mapRingHom, ← coeff_map, h_step_53658, h0, coeff_zero]
  have h_step_36053 : C (E'.map ψ) * aux_sym_5556 (μ'.map ψ) (P'.map (mapRingHom ψ)) (b'.map ψ) μ.natDegree =
      G * Q'.map (mapRingHom ψ) := by
    have := congrArg (Polynomial.map (mapRingHom ψ)) aux_sym_8526
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, eq_of_poly_lem_280, h_step_53658, coe_mapRingHom] at this
  have h_step_35184 := ne_zero_of_poly_ring_hom_lem_4 ψ h_step_2323
  have h_step_9225 := ne_zero_of_poly_ring_hom_lem_4 ψ h_step_5851
  have h_step_10612 := ne_zero_of_poly_ring_hom_lem_4 ψ hμU
  have aux_sym_398 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') h_step_36053
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at aux_sym_398
  have hbt := aeval_ne_zero_lem_27 hM'.transcendental h_step_9225
  set x' := (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map ψ)
  have hx' : (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map ψ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have h_step_2636 : (μ'.map ψ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective h_step_18950])
  rw [eval_eq_lem_131 _ _ _ h_step_2636 hx'] at aux_sym_398
  have aux_sym_5102 : aeval x' (μ'.map ψ) = 0 := by
    rcases mul_eq_zero.mp aux_sym_398 with h | h
    · exact absurd h (aeval_ne_zero_lem_27 hM'.transcendental h_step_35184)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := h_step_25907.2 x' ⟨μ'.map ψ, h_step_10612, aux_sym_5102⟩
  have aux_sym_6647 : P'.map (mapRingHom ψ) - C (C c * b'.map ψ) = 0 := by
    apply eq_zero_of_eval_lem_2 hM'
    · calc (P'.map (mapRingHom ψ) - C (C c * b'.map ψ)).natDegree
          ≤ max (P'.map (mapRingHom ψ)).natDegree (C (C c * b'.map ψ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom ψ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective (Polynomial.map_injective _ h_step_18950)]
        _ < d := hPdeg
        _ ≤ G.natDegree := le_natDegree_of_ne_zero h_step_43943
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  apply (h_step_34755.map ψ).ne_zero
  rw [← eq_of_poly_ring_hom_lem_28, sub_eq_zero.mp aux_sym_6647, eq_zero_of_poly_lem_5]

end aux_sym_5167.aux_sym_9420
