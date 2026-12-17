import Proofs.WittVector.WittNumberFieldPlace4

noncomputable section
namespace aux_sym_5167.D
open Polynomial

section AuxNs4363
variable {K : Type} [Field K]

theorem coeff_eq_of_poly_lem_43 (u : K[X][X]) (n : ℕ) : (aux_sym_3391 u).coeff n = derivative (u.coeff n) := by
  simp only [aux_sym_3391, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

theorem poly_eq_zero_lem_4 : aux_sym_3391 (0 : K[X][X]) = 0 :=
  Polynomial.ext fun n => by rw [coeff_eq_of_poly_lem_43, coeff_zero, derivative_zero]

theorem eq_of_poly_lem_262 (a b : K[X][X]) : aux_sym_3391 (a + b) = aux_sym_3391 a + aux_sym_3391 b :=
  Polynomial.ext fun n => by simp only [coeff_eq_of_poly_lem_43, coeff_add, derivative_add]

theorem eq_of_poly_lem_210 (a b : K[X][X]) : aux_sym_3391 (a * b) = aux_sym_3391 a * b + a * aux_sym_3391 b :=
  Polynomial.ext fun n => by
    simp only [coeff_eq_of_poly_lem_43, coeff_add, coeff_mul, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem eq_of_poly_lem_19 (q : K[X]) : aux_sym_3391 (C q) = C (derivative q) :=
  Polynomial.ext fun n => by
    rw [coeff_eq_of_poly_lem_43, coeff_C, coeff_C]
    split_ifs <;> simp

theorem poly_le_lem_64 (Q : K[X][X]) : (aux_sym_3391 Q).natDegree ≤ Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    rw [coeff_eq_of_poly_lem_43, coeff_eq_zero_of_natDegree_lt hN, derivative_zero]

variable (G : K[X][X])

theorem eq_of_poly_lem_306 (a b : K[X][X]) : aux_decl_696 G (a + b) = aux_decl_696 G a + aux_decl_696 G b := by
  simp only [aux_decl_696, eq_of_poly_lem_262, derivative_add]; ring

theorem sum_eq_of_poly_finset_lem_2 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    aux_decl_696 G (∑ i ∈ s, f i) = ∑ i ∈ s, aux_decl_696 G (f i) :=
  map_sum (AddMonoidHom.mk' (aux_decl_696 G) (eq_of_poly_lem_306 G)) f s

theorem eq_of_poly_lem_251 (a b : K[X][X]) : aux_decl_696 G (a * b) = aux_decl_696 G a * b + a * aux_decl_696 G b := by
  simp only [aux_decl_696, eq_of_poly_lem_210, derivative_mul]; ring

theorem eq_of_poly_lem_186 (q : K[X]) : aux_decl_696 G (C q) = derivative G * C (derivative q) := by
  simp only [aux_decl_696, eq_of_poly_lem_19, derivative_C]; ring

theorem aux_eq_zero_lem_1226 : aux_decl_696 G 1 = 0 := by
  simpa using eq_of_poly_lem_186 G 1

theorem aux_eq_zero_lem_1725 : aux_decl_696 G G = 0 := by
  simp only [aux_decl_696]; ring

variable {G}

theorem poly_lem_112 {x y : K[X][X]} {a b : ℕ}
    (hx : G ∣ derivative G * aux_decl_696 G x - (a : K[X][X]) * x * aux_decl_696 G (derivative G))
    (hy : G ∣ derivative G * aux_decl_696 G y - (b : K[X][X]) * y * aux_decl_696 G (derivative G)) :
    G ∣ derivative G * aux_decl_696 G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * aux_decl_696 G (derivative G) := by
  have h : derivative G * aux_decl_696 G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * aux_decl_696 G (derivative G) =
      (derivative G * aux_decl_696 G x - (a : K[X][X]) * x * aux_decl_696 G (derivative G)) * y +
        x * (derivative G * aux_decl_696 G y - (b : K[X][X]) * y * aux_decl_696 G (derivative G)) := by
    rw [eq_of_poly_lem_251]; push_cast; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x)

theorem poly_lem_166 {x : K[X][X]}
    (hx : G ∣ derivative G * aux_decl_696 G x - ((1 : ℕ) : K[X][X]) * x * aux_decl_696 G (derivative G)) (k : ℕ) :
    G ∣ derivative G * aux_decl_696 G (x ^ k) - (k : K[X][X]) * x ^ k * aux_decl_696 G (derivative G) := by
  induction k with
  | zero => simp [aux_eq_zero_lem_1226]
  | succ k ih => rw [pow_succ]; exact poly_lem_112 ih hx

end AuxNs4363

section Homogenize
variable {K : Type} [Field K]

def aux_decl_867 (N : ℕ) (u g Q : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (u ^ i * g ^ (N - i))

theorem of_poly_prime_lem {G u : K[X][X]} (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * aux_decl_696 G u - u * aux_decl_696 G (derivative G)) (N : ℕ) (Q : K[X][X])
    (hQ : G ∣ aux_decl_867 N u (derivative G) Q) :
    G ∣ aux_decl_867 N u (derivative G) (aux_sym_3391 Q) := by
  have hu : G ∣ derivative G * aux_decl_696 G u - ((1 : ℕ) : K[X][X]) * u * aux_decl_696 G (derivative G) := by
    simpa using hD
  have h_step_41195 : G ∣ derivative G * aux_decl_696 G (derivative G) -
      ((1 : ℕ) : K[X][X]) * derivative G * aux_decl_696 G (derivative G) := by simp
  have hy : ∀ i ∈ Finset.range (N + 1), G ∣ derivative G * aux_decl_696 G (u ^ i * derivative G ^ (N - i)) -
      (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * aux_decl_696 G (derivative G) := by
    intro i hi
    have h := poly_lem_112 (poly_lem_166 hu i) (poly_lem_166 h_step_41195 (N - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
  have hδ : G ∣ aux_decl_696 G (aux_decl_867 N u (derivative G) Q) := by
    obtain ⟨k, hk⟩ := hQ
    rw [hk, eq_of_poly_lem_251, aux_eq_zero_lem_1725, zero_mul, zero_add]
    exact dvd_mul_right G _
  have key : derivative G ^ 2 * aux_decl_867 N u (derivative G) (aux_sym_3391 Q) =
      derivative G * aux_decl_696 G (aux_decl_867 N u (derivative G) Q) -
        (N : K[X][X]) * aux_decl_867 N u (derivative G) Q * aux_decl_696 G (derivative G) -
        ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (derivative G * aux_decl_696 G (u ^ i * derivative G ^ (N - i)) -
          (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * aux_decl_696 G (derivative G)) := by
    simp only [aux_decl_867, sum_eq_of_poly_finset_lem_2, coeff_eq_of_poly_lem_43, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq_of_poly_lem_251 G (C (Q.coeff i)), eq_of_poly_lem_186]
    ring
  have h2 : G ∣ derivative G ^ 2 * aux_decl_867 N u (derivative G) (aux_sym_3391 Q) := by
    rw [key]
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right hδ _) ?_)
      (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hy i hi) _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _
  rcases hP.dvd_or_dvd h2 with h | h
  · exact absurd (hP.dvd_of_dvd_pow h) hg
  · exact h

theorem aux_eq_lem_3712 {L : Type} [Field L] {A B : L} (hB : B ≠ 0) {i n : ℕ} (h : i ≤ n) :
    (A / B) ^ i * B ^ n = A ^ i * B ^ (n - i) := by
  have hn : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hn, ← mul_assoc, ← mul_pow, div_mul_cancel₀ A hB]

theorem eval_eq_of_poly_ring_hom_lem_11 {L : Type} [Field L] (φ : K[X][X] →+* L) (u g Q : K[X][X]) (hg : φ g ≠ 0)
    (N : ℕ) (hN : Q.natDegree ≤ N) :
    φ (aux_decl_867 N u g Q) = φ g ^ N * Q.eval₂ (φ.comp C) (φ u / φ g) := by
  rw [aux_decl_867, map_sum, eval₂_eq_sum_range' (φ.comp C) (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [RingHom.comp_apply, map_mul, map_pow]
  rw [← aux_eq_lem_3712 (A := φ u) hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem eval_eq_zero_of_poly_ring_hom_lem_2 {L : Type} [Field L] (φ : K[X][X] →+* L) {G u : K[X][X]}
    (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * aux_decl_696 G u - u * aux_decl_696 G (derivative G)) (Q : K[X][X])
    (hQ : Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    (aux_sym_3391 Q).eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0 := by
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have h1 : G ∣ aux_decl_867 Q.natDegree u (derivative G) Q := by
    rw [← hφ, eval_eq_of_poly_ring_hom_lem_11 φ u _ Q hg0 _ le_rfl, hQ, mul_zero]
  have h2 := (hφ _).mpr (of_poly_prime_lem hP hg hD _ Q h1)
  rw [eval_eq_of_poly_ring_hom_lem_11 φ u _ (aux_sym_3391 Q) hg0 _ (poly_le_lem_64 Q)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hg0)

end Homogenize

section Kernel

theorem exists_of_poly_ring_hom_lem {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {L : Type} [Field L]
    (φ : K[X][X] →+* L) {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G)
    (hg : ¬ G ∣ derivative G) (hC : ∀ q : K[X], G ∣ C q → q = 0)
    (hD : G ∣ derivative G * aux_decl_696 G u - u * aux_decl_696 G (derivative G))
    (hex : ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    ∃ c : K, G ∣ u - C (C c) * derivative G := by
  classical
  set e := φ u / φ (derivative G) with he
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have hS : ∃ m, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ (φ.comp C) e = 0 := by
    obtain ⟨Q, hQ, aux_sym_6589⟩ := hex
    exact ⟨_, Q, hQ, rfl, aux_sym_6589⟩
  have aux_sym_2099 : ∀ Q : K[X][X], Q ≠ 0 → Q.eval₂ (φ.comp C) e = 0 → Nat.find hS ≤ Q.natDegree :=
    fun Q hQ aux_sym_6589 => Nat.find_min' hS ⟨Q, hQ, rfl, aux_sym_6589⟩
  have hT : ∃ k, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = Nat.find hS ∧ Q.eval₂ (φ.comp C) e = 0 ∧
      Q.leadingCoeff.natDegree = k := by
    obtain ⟨Q, hQ, hd, aux_sym_6589⟩ := Nat.find_spec hS
    exact ⟨_, Q, hQ, hd, aux_sym_6589, rfl⟩
  obtain ⟨Q, hQ, hd, aux_sym_6589, hk⟩ := Nat.find_spec hT
  have h_step_44195 : ∀ Q' : K[X][X], Q' ≠ 0 → Q'.natDegree = Nat.find hS → Q'.eval₂ (φ.comp C) e = 0 →
      Nat.find hT ≤ Q'.leadingCoeff.natDegree :=
    fun Q' h1 h2 h3 => Nat.find_min' hT ⟨Q', h1, h2, h3, rfl⟩
  have h_step_53920 : aux_sym_3391 Q = 0 := by
    by_contra h
    have hv' := eval_eq_zero_of_poly_ring_hom_lem_2 φ hφ hP hg hD Q aux_sym_6589
    have hd' : (aux_sym_3391 Q).natDegree = Nat.find hS :=
      le_antisymm ((poly_le_lem_64 Q).trans hd.le) (aux_sym_2099 _ h hv')
    have hlc : (aux_sym_3391 Q).leadingCoeff = derivative Q.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hd', hd, coeff_eq_of_poly_lem_43]
    have aux_sym_8036 : derivative Q.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr h
    have h0 : Q.leadingCoeff.natDegree ≠ 0 := fun h0 =>
      aux_sym_8036 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h3 := natDegree_derivative_lt h0
    have h4 := h_step_44195 _ h hd' hv'
    rw [hlc] at h4
    omega
  have hconst : ∀ i, Q.coeff i = C ((Q.coeff i).coeff 0) := fun i => by
    have h : derivative (Q.coeff i) = 0 := by rw [← coeff_eq_of_poly_lem_43, h_step_53920, coeff_zero]
    exact eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)
  obtain ⟨P0, hQP⟩ : ∃ P0 : K[X], Q = P0.map C :=
    ⟨Q.map constantCoeff, Polynomial.ext fun i => by
      rw [coeff_map, coeff_map, constantCoeff_apply, ← hconst]⟩
  have hP0 : P0 ≠ 0 := by
    rintro rfl
    exact hQ (by rw [hQP, Polynomial.map_zero])
  have aux_sym_8921 : P0.natDegree = Nat.find hS := by
    rw [← hd, hQP, natDegree_map_eq_of_injective C_injective]
  have aux_sym_10642 : P0.eval₂ ((φ.comp C).comp C) e = 0 := by
    rw [← eval₂_map, ← hQP]
    exact aux_sym_6589
  have hpos : 0 < Nat.find hS := by
    by_contra h0
    have h_step_44196 : Q.natDegree = 0 := by omega
    have hc := aux_sym_6589
    rw [eq_C_of_natDegree_eq_zero h_step_44196, eval₂_C] at hc
    exact hQ (by rw [eq_C_of_natDegree_eq_zero h_step_44196, hC _ ((hφ _).mp hc), map_zero])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P0 (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hfac : (X - C r) * (P0 /ₘ (X - C r)) = P0 := mul_divByMonic_eq_iff_isRoot.mpr hr
  set aux_sym_918 := P0 /ₘ (X - C r)
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at aux_sym_10642
  rcases mul_eq_zero.mp aux_sym_10642 with h | h
  · refine ⟨r, (hφ _).mp ?_⟩
    have aux_sym_7719 : e = φ (C (C r)) := sub_eq_zero.mp h
    rw [he, div_eq_iff hg0] at aux_sym_7719
    rw [map_sub, map_mul, sub_eq_zero]
    exact aux_sym_7719
  · exfalso
    have hP1 : aux_sym_918 ≠ 0 := fun h1 => hP0 (by rw [← hfac, h1, mul_zero])
    have h_step_8187 : aux_sym_918.map C ≠ 0 := fun h1 =>
      hP1 (Polynomial.map_injective _ C_injective (by rw [h1, Polynomial.map_zero]))
    have hv1 : (aux_sym_918.map C).eval₂ (φ.comp C) e = 0 := by
      rw [eval₂_map]
      exact h
    have h5 := aux_sym_2099 _ h_step_8187 hv1
    rw [natDegree_map_eq_of_injective C_injective] at h5
    have aux_sym_10106 : P0.natDegree = aux_sym_918.natDegree + 1 := by
      rw [← hfac, natDegree_mul (X_sub_C_ne_zero r) hP1, natDegree_X_sub_C]
      omega
    omega

theorem poly_eval_ne_zero_of_ring_hom_lem {K : Type} [Field K] {G : K[X][X]} (h_step_16576 : G.Monic) {L : Type} [Field L]
    (α : AdjoinRoot G →+* L) (a b : K[X][X]) (hb : α (AdjoinRoot.mk G b) ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ ((α.comp (AdjoinRoot.mk G)).comp C)
      ((α.comp (AdjoinRoot.mk G)) a / (α.comp (AdjoinRoot.mk G)) b) = 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' h_step_16576
  have : Module.Finite K[X] (AdjoinRoot G) := pb.finite
  let v : Fin (pb.dim + 1) → AdjoinRoot G := fun i => AdjoinRoot.mk G (a ^ (i : ℕ) * b ^ (pb.dim - i))
  have h_step_45328 : ¬ LinearIndependent K[X] v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, pb.finrank] at h1
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp h_step_45328
  refine ⟨∑ i : Fin (pb.dim + 1), monomial (i : ℕ) (c i), fun h => hi₀ ?_, ?_⟩
  · have h1 := congrArg (fun p : K[X][X] => p.coeff (i₀ : ℕ)) h
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using h1
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, RingHom.comp_apply]
    have h_step_12338 : ∀ i : Fin (pb.dim + 1), α (c i • v i) =
        α (AdjoinRoot.mk G (C (c i))) * (α (AdjoinRoot.mk G a) ^ (i : ℕ) *
          α (AdjoinRoot.mk G b) ^ (pb.dim - i)) := fun i => by
      simp only [v, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_pow, AdjoinRoot.mk_C]
    have hsum := congrArg α hc
    rw [map_sum, map_zero] at hsum
    simp only [h_step_12338] at hsum
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero pb.dim hb)
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, aux_eq_lem_3712 hb (Nat.lt_succ_iff.mp i.is_lt)]

theorem aux_lem_23543 : polyDef_212 := by
  intro K _ _ _ G u h_step_16576 hirr hD
  have hP : Prime G := hirr.prime
  have aux_sym_8921 : G.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero h, ← h, Polynomial.Monic.coeff_natDegree h_step_16576, C_1]
      exact isUnit_one)
  have hg : ¬ G ∣ derivative G := fun h => by
    have aux_sym_8036 : derivative G ≠ 0 := fun h0 => aux_sym_8921 (derivative_eq_zero.mp h0)
    have h1 := natDegree_le_of_dvd h aux_sym_8036
    have h2 := natDegree_derivative_lt aux_sym_8921
    omega
  have hC : ∀ q : K[X], G ∣ C q → q = 0 := fun q h => by
    by_contra hq
    have h1 := natDegree_le_of_dvd h (C_ne_zero.mpr hq)
    rw [natDegree_C] at h1
    omega
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hP
  let α : AdjoinRoot G →+* FractionRing (AdjoinRoot G) := algebraMap _ _
  have hφ : ∀ x, (α.comp (AdjoinRoot.mk G)) x = 0 ↔ G ∣ x := fun x => by
    rw [RingHom.comp_apply, map_eq_zero_iff α (IsFractionRing.injective _ _), AdjoinRoot.mk_eq_zero]
  have hg0 : α (AdjoinRoot.mk G (derivative G)) ≠ 0 := fun h => hg ((hφ _).mp h)
  exact exists_of_poly_ring_hom_lem _ hφ hP hg hC hD (poly_eval_ne_zero_of_ring_hom_lem h_step_16576 α u _ hg0)

end Kernel

end aux_sym_5167.D
