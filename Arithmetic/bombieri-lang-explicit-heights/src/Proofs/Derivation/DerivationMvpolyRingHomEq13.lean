import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs483

open MvPolynomial V.aux_sym_956

theorem aux_eq_lem_13763 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : AuxNs44) :
    p.val (φ ∘ x) = φ (p.val x) := by
  induction p with
  | nil => simp [AuxNs44.val]
  | cons m p ih =>
    simp only [AuxNs44.val, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih, map_mul, map_list_prod, List.map_map]
    split_ifs <;> simp

theorem aux_lem_172 (h : mvpolyCoeffMultisetDef) (f : MvPolynomial ℕ ℤ) :
    ∃ r : AuxNs44, ∀ (R : Type) [CommRing R] (x : ℕ → R), r.val x = aeval x f := by
  obtain ⟨r, hr, -⟩ := (h [] []).2.2.2.2.2.2 f
  exact ⟨r, fun R _ x => by rw [(h r []).2.2.2.2.2.1 R x, hr]⟩

theorem mvpoly_eq_lem_141 (h : mvpolyCoeffMultisetDef) (p : AuxNs44) (l : ℕ) {R : Type} [CommRing R] (x : ℕ → R) :
    (p.aux_decl_81 l).val x = aeval x (pderiv l (p.val (X : ℕ → MvPolynomial ℕ ℤ))) := by
  rw [(h _ []).2.2.2.2.2.1 R x, (h p []).2.2.2.1 l]

theorem aeval_eq_of_derivation_lem_3 {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra ℤ B] (δ : Derivation R B B) (x : ℕ → B)
    (S : Finset ℕ) (hS : ∀ k ∉ S, δ (x k) = 0) (P : MvPolynomial ℕ ℤ) :
    δ (aeval x P) = ∑ k ∈ S, aeval x (pderiv k P) * δ (x k) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ B a = algebraMap R B a by simp, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]
    by_cases hi : i ∈ S
    · simp [hi, Finset.mul_sum, mul_comm, mul_left_comm]
    · simp [hi, hS i hi, Finset.mul_sum, mul_comm, mul_left_comm]

theorem mvpoly_aeval_lt_lem {K ι : Type} [Field K] [CharZero K] (x : ι → K) {y : K}
    (hy : y ∈ Algebra.adjoin ℚ (Set.range x)) :
    ∃ (P : MvPolynomial ι ℤ) (d : ℕ), 0 < d ∧ (d : K) * y = aeval x P := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨X i, 1, one_pos, by simp⟩
  | algebraMap q =>
    refine ⟨C q.num, q.den, q.den_pos, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    have : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp
  | add y z _ _ hy hz =>
    obtain ⟨P, d, hd, h1⟩ := hy
    obtain ⟨Q, e, he, h2⟩ := hz
    refine ⟨C (e : ℤ) * P + C (d : ℤ) * Q, d * e, Nat.mul_pos hd he, ?_⟩
    simp [← h1, ← h2, map_natCast]
    ring
  | mul y z _ _ hy hz =>
    obtain ⟨P, d, hd, h1⟩ := hy
    obtain ⟨Q, e, he, h2⟩ := hz
    refine ⟨P * Q, d * e, Nat.mul_pos hd he, ?_⟩
    rw [map_mul, ← h1, ← h2]
    push_cast
    ring

@[simp] theorem aux_eq_lem_49 {R : Type} (a : R) (x : ℕ → R) : aux_decl_83 a x 0 = a := rfl

@[simp] theorem aux_eq_lem_70 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : aux_decl_83 a x (i + 1) = x i := rfl

theorem eq_of_list_lem_132 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : l < T.length) :
    aux_sym_357 T x l = x T[l] := by
  simp [aux_sym_357, List.getD_eq_getElem?_getD, h]

theorem eq_zero_of_list_lem_11 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : T.length ≤ l) :
    aux_sym_357 T x l = 0 := by
  simp [aux_sym_357, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]

theorem list_lem_14 {R : Type} [Zero R] (N : ℕ) (x : ℕ → R) {i : ℕ} (h : i < N) : aux_sym_357 (List.range N) x i = x i := by
  rw [eq_of_list_lem_132 _ _ (by simpa using h), List.getElem_range]

end aux_sym_5167.AuxNs5782.AuxNs483
