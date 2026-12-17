import Proofs.Polynomial.PolyFinrankLinearMap

noncomputable section
namespace aux_sym_5167.D
open Polynomial Module

section
variable {K : Type} [Field K]

def polyLinearMapDef_4 (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

theorem coeff_eq_of_poly_lem_66 (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    polyLinearMapDef_4 G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [polyLinearMapDef_4]

def polyFinsetSumDef_13 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (polyLinearMapDef_4 G E i x)

def polyFinsetCoeffDef_18 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

theorem eq_of_poly_lem_132 {G : K[X][X]} (hG : G.Monic) {N : ℕ} (hN : G.natDegree = N) (aux_sym_6804 : N ≠ 0)
    (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * polyFinsetCoeffDef_18 G E N x + polyFinsetSumDef_13 G E N x := by
  have aux_sym_4939 : G ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hN
    exact aux_sym_6804 hN.symm
  have h2 : x %ₘ G = ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i) :=
    as_sum_range' _ _ (by rw [← hN]; exact natDegree_modByMonic_lt x hG aux_sym_4939)
  have h4 : x %ₘ G = C E * polyFinsetCoeffDef_18 G E N x + polyFinsetSumDef_13 G E N x := by
    conv_lhs => rw [h2]
    rw [polyFinsetCoeffDef_18, polyFinsetSumDef_13, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_eq_of_poly_lem_66, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div ((x %ₘ G).coeff i) E]
  linear_combination -(modByMonic_add_div x G) + h4

theorem coeff_lt_of_poly_lem (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (polyFinsetSumDef_13 G E N x).coeff i = if i < N then polyLinearMapDef_4 G E i x else 0 := by
  simp [polyFinsetSumDef_13, coeff_monomial]

def polyLinearMapSumDef (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N, ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

theorem poly_sum_eq_lem_7 (N M : ℕ) (v : Fin N → degreeLT K M) :
    polyLinearMapSumDef N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [polyLinearMapSumDef, LinearMap.sum_apply]

def polyLinearMapIdealDef (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h, Ideal.Quotient.mk_algebraMap]

theorem ne_zero_of_finrank_linear_map_lem {ι D Q : Type} [Fintype ι] [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K) (φ : D →ₗ[K] Q)
    (h : Fintype.card ι < finrank K (LinearMap.range φ)) : ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := by
    intro v aux_sym_6589
    rw [LinearMap.mem_ker] at aux_sym_6589 ⊢
    by_contra aux_sym_8036
    exact hcon ⟨v, fun j => by simpa using congrFun aux_sym_6589 j, aux_sym_8036⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

theorem poly_le_of_coeff_lem_4 {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

theorem card_lem_89 (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring


theorem ideal_eq_of_poly_lem (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    polyLinearMapIdealDef G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

theorem poly_eq_lem_33 {Δ : K[X]} (h : Δ ≠ 0) (p : ℕ) :
    ∃ E : K[X], E.Monic ∧ E.natDegree = p * Δ.natDegree ∧ ∃ w : K, E = Δ ^ p * C w :=
  ⟨Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹, monic_mul_leadingCoeff_inv (pow_ne_zero _ h),
    by rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ h))), natDegree_pow], _, rfl⟩

end

theorem aux_lem_13827 (hS1 : AuxNs506) : polyPrimeDef := by
  intro K _ _ p _ _ a N G b c Δ hA hp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have ha := hA.a1
  have hN := hA.N2
  have aux_sym_6804 : N ≠ 0 := by omega
  have hδ : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  have h_step_36501 : Δ ≠ 0 := by
    intro h
    have h' := hA.aux_sym_3682
    rw [h, natDegree_zero] at h'
    omega
  obtain ⟨E, h_step_7437, h_step_41980, w, h_step_53491⟩ := poly_eq_lem_33 h_step_36501 p
  have hM : E.natDegree = p * (a * N * (N - 1)) := by rw [h_step_41980, hA.aux_sym_3682]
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
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range
      ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (aux_decl_179 G ^ p)))).comp
        ((polyLinearMapIdealDef G I).comp (polyLinearMapSumDef N E.natDegree)))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact hS1 K p a N G b c Δ hA hp
  obtain ⟨k, hk⟩ : ∃ k, k = aux_sym_5336 p N + 2 * a * N := ⟨_, rfl⟩
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + 2 * p + a * i))) <
      p * (2 * N + 1) := by
    rw [card_lem_89]
    have aux_sym_6640 : aux_sym_5336 p N * (4 * N) + 1 ≤ p + 4 * N := by
      have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
      change (p + 4 * N - 1) / (4 * N) * (4 * N) + 1 ≤ p + 4 * N
      generalize (p + 4 * N - 1) / (4 * N) * (4 * N) = Z at h ⊢
      omega
    have hT : a * (N * (N - 1)) ≤ a * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h_step_48693 : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
    have hp' : 12 * (a * (N * N)) < p := by nlinarith [hp]
    subst hk
    nlinarith
  obtain ⟨v, aux_sym_6589, hφ⟩ := ne_zero_of_finrank_linear_map_lem
    (Sum.elim
      (fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((polyLinearMapDef_4 G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp (polyLinearMapSumDef N E.natDegree))))
      (fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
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
  have h_step_12077 : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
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
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro i hi
    rw [hR', coeff_lt_of_poly_lem] at hi
    rw [hR', coeff_lt_of_poly_lem]
    split_ifs at hi ⊢ with aux_sym_11024
    · have h := poly_le_of_coeff_lem_4 (hlt _ _) (h_step_12077 i aux_sym_11024) hi
      rw [hM, hk] at h
      have h' : (((polyLinearMapDef_4 G E i (-(b ^ p * aux_decl_179 G ^ p) * qs)).natDegree + (aux_sym_5336 p N + 2 * a * N + 2 * p + a * i) :
          ℕ) : ℤ) ≤ ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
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

end aux_sym_5167.D
