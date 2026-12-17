import Proofs.Polynomial.PolyFinsetCoeff10

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

private theorem poly_coeff_eq_lem_26 {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h),
    ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_, fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem of_poly_lem_118 {K : Type} [Field K] {a : ℕ} {n : ℤ} {x : K[X][X]}
    (hx : aux_sym_5568 a n x) (k : ℕ) : aux_sym_5568 a (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using aux_sym_5568.aux_sym_8920 (K := K) (a := a) 0 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hx

theorem poly_exists_of_prime_lem {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : PolyNormStruct p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {q qs aux_sym_626 R R' : K[X][X]}
    (h : AuxNs4748 p G b c Δ q qs aux_sym_626 R R') (hR : polyDef_123 p a N 0 R R') :
    ∃ q' h_step_52909 h_step_31508 : K[X][X], AuxNs4748 p G b c Δ q' h_step_52909 h_step_31508 R R' ∧
      aux_sym_5568 a (auxDef_3432 p a N : ℕ) q' ∧
      aux_sym_5568 a ((auxDef_3432 p a N : ℤ) - (a + 1) * p) h_step_52909 ∧
      aux_sym_5568 a ((auxDef_3432 p a N : ℤ) - 2 * p) h_step_31508 := by
  obtain ⟨r1, r2⟩ := h
  obtain ⟨h_step_54230, h_step_36845⟩ := hR
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have aux_sym_4153 := hA.one_le
  have hN2 := hA.two_le
  have aux_sym_4939 : G ≠ 1 := by
    rintro rfl; have := hA.natDegree_eq; rw [natDegree_one] at this; omega
  have h_step_12015 : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by
    rw [natDegree_pow, hA.poly_fld_2]
  have h_step_39519 : (Δ ^ p).natDegree ≠ 0 := by
    rw [h_step_12015]
    exact (Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))).ne'
  have aux_sym_8602 : Δ ^ p ≠ 0 := fun h => h_step_39519 (by rw [h, natDegree_zero])
  rw [← h_step_12015] at h_step_54230 h_step_36845
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have h_step_24842 : (1 : ℤ) ≤ a := by exact_mod_cast aux_sym_4153
  have h_step_10870 : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have h_step_17262 : (0 : ℤ) ≤ p * a * N := by positivity
  have h_step_32749 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have aux_sym_5957 : aux_sym_5568 a (a * N - a) (derivative G) := hA.fld_1079.aux_sym_3250
  have h_step_35377 : aux_sym_5568 a (a * N - 1) (polySumDef_37 G) := hA.fld_1079.aux_sym_4671
  have h_step_33700 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → aux_sym_5568 a n Y →
      aux_sym_5568 a (n - (Δ ^ p).natDegree) x := fun n x Y h_step_20570 hY =>
    (aux_sym_5568.aux_sym_691 aux_sym_8602).1 (by rw [sub_add_cancel, h_step_20570]; exact hY)
  have aux_sym_3024 : ∀ {n : ℤ} {u : K[X][X]}, aux_sym_5568 a n u → aux_sym_5568 a n (u %ₘ G) := fun hu =>
    (aux_sym_5568.aux_sym_10262 hG hA.natDegree_eq hA.fld_1079 hu).1
  obtain ⟨m, ρ, hu, hρ⟩ := poly_coeff_eq_lem_26 ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have h_step_755 : aux_sym_5568 a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ h_step_39519
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG aux_sym_4939
    rw [hA.natDegree_eq] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have aux_sym_1068 : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p =
      AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.fld_1742, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have aux_sym_538 := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, aux_sym_1068] at e1 e2 aux_sym_538
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul aux_sym_8602]; exact degree_modByMonic_lt _ hG
  have heq : ∀ x y : K[X][X], AdjoinRoot.mk G (C (Δ ^ p) * x - y) = 0 →
      C (Δ ^ p) * (x %ₘ G) = y %ₘ G := fun x y hxy => by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt ?_
      ((degree_sub_le _ _).trans_lt (max_lt (hlt x) (degree_modByMonic_lt _ hG))))
    rw [← AdjoinRoot.mk_eq_zero]; simpa only [map_sub, map_mul, aux_sym_1068] using hxy
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := heq _ _ (by
    simp only [map_sub, map_mul, map_pow, map_add]
    linear_combination e1 + AdjoinRoot.mk G c * aux_sym_538)
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow]
      linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * aux_sym_538)
  have ht : C (Δ ^ p) * ((aux_sym_626 - polySumDef_37 G ^ p * m) %ₘ G) = (R' + polySumDef_37 G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow, map_add]
      linear_combination e2 + AdjoinRoot.mk G (polySumDef_37 G) ^ p * aux_sym_538)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (aux_sym_626 - polySumDef_37 G ^ p * m) %ₘ G,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, aux_sym_1068]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, aux_sym_1068]
    linear_combination e2 - AdjoinRoot.mk G (polySumDef_37 G) ^ p * AdjoinRoot.mk G m * hD
  · have h_step_645 : aux_sym_5568 a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      h_step_54230.mono (by linarith)
    refine (h_step_33700 _ _ _ hq (aux_sym_3024 (h_step_645.add (hA.fld_1485.mul h_step_755)))).mono ?_
    unfold auxDef_3432; push_cast; nlinarith
  · refine (h_step_33700 _ _ _ hs (aux_sym_3024 ((of_poly_lem_118 aux_sym_5957 p).mul h_step_755))).mono ?_
    unfold auxDef_3432; push_cast; nlinarith
  · have h_step_645 : aux_sym_5568 a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      h_step_36845.mono (by nlinarith)
    refine (h_step_33700 _ _ _ ht (aux_sym_3024 (h_step_645.add ((of_poly_lem_118 h_step_35377 p).mul h_step_755)))).mono ?_
    unfold auxDef_3432; push_cast; nlinarith

end aux_sym_4781.AuxNs6255
