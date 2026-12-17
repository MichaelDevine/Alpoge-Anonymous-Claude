import Proofs.Polynomial.PolyPrimeLt
import Proofs.Polynomial.PolyFinrankSubmodule2

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial Module
open aux_sym_5167.D hiding AuxNs838 aux_sym_10453 aux_sym_5336 aux_sym_6867 polyPrimeDef_8 polyPrimeDef_11 AuxNs506 polyPrimeDef polyPrimeEvalDef_2 polyPrimeDef_2 aux_lem_13827

theorem aux_lem_13827 (hS1 : AuxNs506) : polyPrimeDef := by
  intro K _ _ p _ _ a N G b c Δ hA hp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have ha := hA.a1
  have hN := hA.N2
  have aux_sym_6804 : N ≠ 0 := by omega
  have hδ : 0 < Δ.natDegree := by have := hA.poly_lt_lem_8; omega
  have h_step_36501 : Δ ≠ 0 := by
    intro h
    have h' := hA.poly_lt_lem_8
    rw [h, natDegree_zero] at h'
    omega
  obtain ⟨E, h_step_7437, h_step_41980, w, h_step_53491⟩ := poly_eq_lem_33 h_step_36501 p
  have hM : E.natDegree = p * Δ.natDegree := h_step_41980
  have aux_sym_4735 : E ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hM
    exact (Nat.mul_pos hp0 hδ).ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.aux_sym_4779)
  have h_step_7934 : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.hb
  have aux_sym_989 : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, h_step_7934, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 h_step_36501)
    rw [natDegree_C, hA.deg] at h2
    omega
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)} with hI
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := by
    intro z
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [h_step_53491, map_mul, map_pow, h_step_7934]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) := Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, polyLinearMapDef_4 G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, coeff_eq_of_poly_lem_66, ← degree_eq_natDegree h_step_7437.ne_zero]
    exact degree_modByMonic_lt _ h_step_7437
  have hlt : ∀ i x, (polyLinearMapDef_4 G E i x).natDegree < E.natDegree := fun i x => by
    rw [coeff_eq_of_poly_lem_66]
    exact natDegree_modByMonic_lt _ h_step_7437 aux_sym_4735
  have hsurj : LinearMap.range ((polyLinearMapIdealDef G I).comp (polyLinearMapSumDef N E.natDegree)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨polyLinearMapDef_4 G E i x, hmem i x⟩, ?_⟩
    have h1 : polyLinearMapSumDef N E.natDegree (fun i => ⟨polyLinearMapDef_4 G E i x, hmem i x⟩) = polyFinsetSumDef_13 G E N x := by
      rw [poly_sum_eq_lem_7, polyFinsetSumDef_13]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (polyLinearMapDef_4 G E i x)) N
    rw [LinearMap.comp_apply, h1, ideal_eq_of_poly_lem, Ideal.Quotient.eq, ← map_sub]
    have hx := eq_of_poly_lem_132 hA.monic hA.deg aux_sym_6804 E x
    have h2 : polyFinsetSumDef_13 G E N x - x = -(C E * polyFinsetCoeffDef_18 G E N x) - G * (x /ₘ G) := by linear_combination -hx
    rw [h2, map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  have hrank : p * (N + 1) ≤ finrank K (LinearMap.range
      ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (aux_decl_179 G ^ p)))).comp
        ((polyLinearMapIdealDef G I).comp (polyLinearMapSumDef N E.natDegree)))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact hS1 K p a N G b c Δ hA hp
  obtain ⟨k, hk⟩ : ∃ k, k = aux_sym_5336 p N + 2 * a * N := ⟨_, rfl⟩
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + aux_sym_165 p N + a * i))) <
      p * (N + 1) := by
    rw [card_lem_89]
    have aux_sym_6640 : aux_sym_5336 p N * (8 * N) + 1 ≤ p + 8 * N := by
      have h := Nat.div_mul_le_self (p + 8 * N - 1) (8 * N)
      change (p + 8 * N - 1) / (8 * N) * (8 * N) + 1 ≤ p + 8 * N
      generalize (p + 8 * N - 1) / (8 * N) * (8 * N) = Z at h ⊢
      omega
    have hT : a * (N * (N - 1)) ≤ a * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h_step_48693 : 2 * N ≤ a * (N * N) := by nlinarith
    have hp' : 30 * (a * (N * N)) < p := by nlinarith [hp]
    have hω := aux_sym_9560 p N aux_sym_6804
    subst hk
    nlinarith
  obtain ⟨v, aux_sym_6589, hφ⟩ := ne_zero_of_finrank_linear_map_lem
    (Sum.elim
      (fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((polyLinearMapDef_4 G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp (polyLinearMapSumDef N E.natDegree))))
      (fun j : Σ i : Fin N, Fin (k + aux_sym_165 p N + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((polyLinearMapDef_4 G E j.1).comp
          ((LinearMap.mulLeft K (-(b ^ p * aux_decl_179 G ^ p))).comp (polyLinearMapSumDef N E.natDegree)))))
    ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (aux_decl_179 G ^ p)))).comp
        ((polyLinearMapIdealDef G I).comp (polyLinearMapSumDef N E.natDegree)))
    (hcard.trans_le hrank)
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = polyLinearMapSumDef N E.natDegree v := ⟨_, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ideal_eq_of_poly_lem, ← hqs] at hφ
  have h_step_11529 : ∀ i (hi : i < N), ∀ m < k + a * i,
      (polyLinearMapDef_4 G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := aux_sym_6589 (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inl, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have h_step_12077 : ∀ i (hi : i < N), ∀ m < k + aux_sym_165 p N + a * i,
      (polyLinearMapDef_4 G E i (-(b ^ p * aux_decl_179 G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := aux_sym_6589 (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inr, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have hx1 := eq_of_poly_lem_132 hA.monic hA.deg aux_sym_6804 E (-(b ^ p * c) * qs)
  have hx2 := eq_of_poly_lem_132 hA.monic hA.deg aux_sym_6804 E (-(b ^ p * aux_decl_179 G ^ p) * qs)
  have h_step_50984 : C E = C (Δ ^ p) * C (C w) := by rw [h_step_53491, map_mul]
  rw [h_step_50984] at hx1 hx2
  obtain ⟨aux_sym_626, hqt⟩ : ∃ aux_sym_626, aux_sym_626 = -(C (C w) * polyFinsetCoeffDef_18 G E N (-(b ^ p * aux_decl_179 G ^ p) * qs)) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = polyFinsetSumDef_13 G E N (-(b ^ p * aux_decl_179 G ^ p) * qs) := ⟨_, rfl⟩
  have h_step_33615 : G ∣ C (Δ ^ p) * aux_sym_626 - b ^ p * aux_decl_179 G ^ p * qs - R' :=
    ⟨(-(b ^ p * aux_decl_179 G ^ p) * qs) /ₘ G, by rw [hqt, hR']; linear_combination hx2⟩
  refine ⟨-(C (C w) * polyFinsetCoeffDef_18 G E N (-(b ^ p * c) * qs)), qs, aux_sym_626, polyFinsetSumDef_13 G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, h_step_33615⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [coeff_lt_of_poly_lem] at hi ⊢
    split_ifs at hi ⊢ with aux_sym_11024
    · have h := poly_le_of_coeff_lem_4 (hlt _ _) (h_step_11529 i aux_sym_11024) hi
      rw [hM, hk] at h
      have h' : (((polyLinearMapDef_4 G E i (-(b ^ p * c) * qs)).natDegree + (aux_sym_5336 p N + 2 * a * N + a * i) : ℕ) : ℤ) ≤
          ((p * Δ.natDegree : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro i hi
    rw [hR', coeff_lt_of_poly_lem] at hi
    rw [hR', coeff_lt_of_poly_lem]
    split_ifs at hi ⊢ with aux_sym_11024
    · have h := poly_le_of_coeff_lem_4 (hlt _ _) (h_step_12077 i aux_sym_11024) hi
      rw [hM, hk] at h
      have h' : (((polyLinearMapDef_4 G E i (-(b ^ p * aux_decl_179 G ^ p) * qs)).natDegree + (aux_sym_5336 p N + 2 * a * N + aux_sym_165 p N + a * i) :
          ℕ) : ℤ) ≤ ((p * Δ.natDegree : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro hdvd
    apply hφ
    have h3 : G ∣ C (Δ ^ p) * aux_sym_626 - b ^ p * aux_decl_179 G ^ p * qs := by
      have h := dvd_add h_step_33615 hdvd
      rwa [sub_add_cancel] at h
    have h4 := AdjoinRoot.mk_eq_mk.mpr h3
    have h5 : AdjoinRoot.mk G (aux_decl_179 G ^ p * qs) = AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G aux_sym_626 := by
      apply mul_left_cancel₀ (pow_ne_zero p aux_sym_989)
      simp only [map_mul, map_pow, h_step_7934] at h4 ⊢
      linear_combination -h4
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end aux_sym_5167.AuxNs4750
