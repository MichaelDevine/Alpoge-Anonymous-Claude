import Proofs.Polynomial.PolyFinrankSubmoduleEq2

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial Module

section
variable {K : Type} [Field K]

private def polyLinearMapDef_4 (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

private theorem coeff_eq_of_poly_lem_66 (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    polyLinearMapDef_4 G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [polyLinearMapDef_4]

private def polyFinsetSumDef_13 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (polyLinearMapDef_4 G E i x)

private def polyFinsetCoeffDef_18 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

private theorem eq_of_poly_lem_132 {G : K[X][X]} (hG : G.Monic) {N : ℕ}
    (hN : G.natDegree = N) (aux_sym_6804 : N ≠ 0) (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * polyFinsetCoeffDef_18 G E N x + polyFinsetSumDef_13 G E N x := by
  have aux_sym_4939 : G ≠ 1 := by
    rintro rfl
    exact aux_sym_6804 (by simpa using hN.symm)
  have h : x %ₘ G = C E * polyFinsetCoeffDef_18 G E N x + polyFinsetSumDef_13 G E N x := by
    rw [as_sum_range' (x %ₘ G) N (hN ▸ natDegree_modByMonic_lt x hG aux_sym_4939), polyFinsetCoeffDef_18, polyFinsetSumDef_13,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_eq_of_poly_lem_66, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div]
  linear_combination -(modByMonic_add_div x G) + h

private theorem coeff_lt_of_poly_lem (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (polyFinsetSumDef_13 G E N x).coeff i = if i < N then polyLinearMapDef_4 G E i x else 0 := by
  simp [polyFinsetSumDef_13, coeff_monomial]

private def polyLinearMapSumDef (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N,
    ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

private theorem poly_sum_eq_lem_7 (N M : ℕ) (v : Fin N → degreeLT K M) :
    polyLinearMapSumDef N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [polyLinearMapSumDef, LinearMap.sum_apply]

private def polyLinearMapIdealDef (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq',
        RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h,
      Ideal.Quotient.mk_algebraMap]

private theorem ideal_eq_of_poly_lem (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    polyLinearMapIdealDef G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

private theorem ne_zero_of_finrank_linear_map_lem {ι D Q : Type} [Fintype ι] [AddCommGroup D]
    [Module K D] [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K)
    (φ : D →ₗ[K] Q) (h : Fintype.card ι < finrank K (LinearMap.range φ)) :
    ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := fun v aux_sym_6589 => by
    rw [LinearMap.mem_ker] at aux_sym_6589 ⊢
    by_contra aux_sym_8036
    exact hcon ⟨v, fun j => by simpa using congrFun aux_sym_6589 j, aux_sym_8036⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

private theorem poly_le_of_coeff_lem_4 {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

private theorem card_lem_89 (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring

private theorem aux_lem_24756 {p a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hp : 12 * a * N ^ 2 < p) :
    2 * (N * (auxDef_12160 p N + 2 * a * N)) + N * (2 * p) + a * (N * (N - 1)) <
      p * (2 * N + 1) := by
  have hk : auxDef_12160 p N * (4 * N) + 1 ≤ p + 4 * N := by
    have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
    unfold auxDef_12160
    omega
  have hT : a * (N * (N - 1)) ≤ a * (N * N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h_step_48693 : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
  have hp' : 12 * (a * (N * N)) < p := by nlinarith
  nlinarith

end

theorem aux_lem_29846 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : PolyNormStruct p a N G b c Δ) (hp : 12 * a * N ^ 2 < p) :
    ∃ q qs aux_sym_626 R R' : K[X][X], AuxNs4748 p G b c Δ q qs aux_sym_626 R R' ∧
      polyDef_123 p a N ((auxDef_12160 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G
        ∣ R' := by
  have aux_sym_6804 : N ≠ 0 := by have := hA.two_le; omega
  have hδ : 0 < p * (a * N * (N - 1)) := Nat.mul_pos (Fact.out : p.Prime).pos
    (Nat.mul_pos (Nat.mul_pos hA.one_le (by omega)) (by have := hA.two_le; omega))
  have h_step_36501 : Δ ≠ 0 := by
    rintro rfl
    have h := hA.poly_fld_2
    rw [natDegree_zero] at h
    exact hδ.ne' (by rw [← h, mul_zero])
  set E := Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹ with hE
  set w := (leadingCoeff (Δ ^ p))⁻¹
  have h_step_7437 : E.Monic := monic_mul_leadingCoeff_inv (pow_ne_zero _ h_step_36501)
  have hM : E.natDegree = p * (a * N * (N - 1)) := by
    rw [hE, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ h_step_36501))),
      natDegree_pow, hA.poly_fld_2]
  have aux_sym_4735 : E ≠ 1 := by
    rintro h
    rw [h, natDegree_one] at hM
    exact hδ.ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      hA.irreducible)
  have h_step_7934 : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.fld_1742
  have aux_sym_989 : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, h_step_7934, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 h_step_36501)
    rw [natDegree_C, hA.natDegree_eq] at h2
    exact aux_sym_6804 (Nat.le_zero.1 h2)
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := fun z => by
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [hE, map_mul, map_pow, h_step_7934]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, polyLinearMapDef_4 G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, coeff_eq_of_poly_lem_66, ← degree_eq_natDegree h_step_7437.ne_zero]
    exact degree_modByMonic_lt _ h_step_7437
  have hlt : ∀ i x, (polyLinearMapDef_4 G E i x).natDegree < E.natDegree := fun i x => by
    rw [coeff_eq_of_poly_lem_66]
    exact natDegree_modByMonic_lt _ h_step_7437 aux_sym_4735
  set S := polyLinearMapSumDef N E.natDegree (K := K)
  have hsurj : LinearMap.range ((polyLinearMapIdealDef G I).comp S) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨polyLinearMapDef_4 G E i x, hmem i x⟩, ?_⟩
    have h1 : S (fun i => ⟨polyLinearMapDef_4 G E i x, hmem i x⟩) = polyFinsetSumDef_13 G E N x := by
      rw [poly_sum_eq_lem_7, polyFinsetSumDef_13]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (polyLinearMapDef_4 G E i x)) N
    have hx := eq_of_poly_lem_132 hA.monic hA.natDegree_eq aux_sym_6804 E x
    rw [LinearMap.comp_apply, h1, ideal_eq_of_poly_lem, Ideal.Quotient.eq, ← map_sub,
      show polyFinsetSumDef_13 G E N x - x = -(C E * polyFinsetCoeffDef_18 G E N x) - G * (x /ₘ G) by
        linear_combination -hx,
      map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  set φ := (LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (polySumDef_37 G ^ p)))).comp
    ((polyLinearMapIdealDef G I).comp S)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range φ) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact aux_lem_31553 K p a N G b c Δ hA hp
  set k := auxDef_12160 p N + 2 * a * N
  set h_step_35232 := fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
    ((polyLinearMapDef_4 G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp S))
  set h_step_39615 := fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) =>
    (lcoeff K (E.natDegree - 1 - j.2)).comp
      ((polyLinearMapDef_4 G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * polySumDef_37 G ^ p))).comp S))
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕
      (Σ i : Fin N, Fin (k + 2 * p + a * i))) < p * (2 * N + 1) := by
    rw [card_lem_89]
    exact aux_lem_24756 hA.one_le hA.two_le hp
  obtain ⟨v, aux_sym_6589, hφ⟩ :=
    ne_zero_of_finrank_linear_map_lem (Sum.elim h_step_35232 h_step_39615) φ (hcard.trans_le hrank)
  set qs := S v
  have h_step_11529 : ∀ i (hi : i < N), ∀ m < k + a * i,
      (polyLinearMapDef_4 G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => aux_sym_6589 (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have h_step_12077 : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (polyLinearMapDef_4 G E i (-(b ^ p * polySumDef_37 G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => aux_sym_6589 (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hx1 := eq_of_poly_lem_132 hA.monic hA.natDegree_eq aux_sym_6804 E (-(b ^ p * c) * qs)
  have hx2 := eq_of_poly_lem_132 hA.monic hA.natDegree_eq aux_sym_6804 E
    (-(b ^ p * polySumDef_37 G ^ p) * qs)
  have h_step_21183 : C E = C (Δ ^ p) * C (C w) := by rw [hE, map_mul]
  rw [h_step_21183] at hx1 hx2
  set aux_sym_626 := -(C (C w) * polyFinsetCoeffDef_18 G E N (-(b ^ p * polySumDef_37 G ^ p) * qs))
  set R' := polyFinsetSumDef_13 G E N (-(b ^ p * polySumDef_37 G ^ p) * qs)
  have h_step_33615 : G ∣ C (Δ ^ p) * aux_sym_626 - b ^ p * polySumDef_37 G ^ p * qs - R' :=
    ⟨(-(b ^ p * polySumDef_37 G ^ p) * qs) /ₘ G, by linear_combination hx2⟩
  have h_step_39268 : ∀ (x : K[X][X]) (j : ℕ),
      (∀ i (hi : i < N), ∀ m < k + j + a * i,
        (polyLinearMapDef_4 G E i x).coeff (E.natDegree - 1 - m) = 0) →
      aux_sym_5568 a ((p * (a * N * (N - 1)) : ℕ) - (k : ℤ) - j) (polyFinsetSumDef_13 G E N x) := by
    intro x j hc i hi
    rw [coeff_lt_of_poly_lem] at hi ⊢
    split_ifs at hi ⊢ with aux_sym_11024
    · have h := poly_le_of_coeff_lem_4 (hlt _ _) (hc i aux_sym_11024) hi
      rw [hM] at h
      have h' : ((polyLinearMapDef_4 G E i x).natDegree + (k + j + a * i) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    · exact absurd rfl hi
  refine ⟨-(C (C w) * polyFinsetCoeffDef_18 G E N (-(b ^ p * c) * qs)), qs, aux_sym_626,
    polyFinsetSumDef_13 G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, h_step_33615⟩,
    ⟨by simpa using h_step_39268 _ 0 (by simpa using h_step_11529),
      by simpa [R'] using h_step_39268 _ (2 * p) h_step_12077⟩, ?_⟩
  intro hdvd
  apply hφ
  have h4 := AdjoinRoot.mk_eq_mk.mpr (by simpa using dvd_add h_step_33615 hdvd :
    G ∣ C (Δ ^ p) * aux_sym_626 - b ^ p * polySumDef_37 G ^ p * qs)
  have h5 : AdjoinRoot.mk G (polySumDef_37 G ^ p * qs) =
      AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G aux_sym_626 := by
    apply mul_left_cancel₀ (pow_ne_zero p aux_sym_989)
    simp only [map_mul, map_pow, h_step_7934] at h4 ⊢
    linear_combination -h4
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, ideal_eq_of_poly_lem]
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end aux_sym_4781.AuxNs6255
