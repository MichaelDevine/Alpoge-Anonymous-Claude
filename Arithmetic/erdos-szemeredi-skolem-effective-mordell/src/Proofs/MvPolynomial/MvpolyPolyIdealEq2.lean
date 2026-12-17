module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly74
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6193

open MvPolynomial

variable {n : ℕ}

def shift (R : Type) [CommRing R] (c : Fin (n + 2) → ℤ) :
    MvPolynomial (Fin (n + 2)) R →ₐ[R] MvPolynomial (Fin (n + 2)) R :=
  aeval fun i => X i + C (c i : R) * X 0

def move {S : Type} [CommRing S] (c : Fin (n + 2) → ℤ) (t : Fin (n + 2) → S) : Fin (n + 2) → S :=
  fun i => t i - (c i : S) * t 0

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : Fin (n + 2) → ℤ)

theorem aeval_lem_64 (t : Fin (n + 2) → S) (P : MvPolynomial (Fin (n + 2)) R) :
    aeval t (shift R c P) = aeval (fun i => t i + (c i : S) * t 0) P := by
  have h : (aeval t).comp (shift R c) = aeval fun i => t i + (c i : S) * t 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shift]
  exact DFunLike.congr_fun h P

theorem aeval_eq_of_mvpoly_lem_37 (hc : c 0 = 0) (t : Fin (n + 2) → S) (P : MvPolynomial (Fin (n + 2)) R) :
    aeval (move c t) (shift R c P) = aeval t P := by
  rw [aeval_lem_64, show (fun i => move c t i + (c i : S) * move c t 0) = t from
    funext fun i => by simp [move, hc]]

theorem aeval_eq_of_mvpoly_lem_142 (t : Fin (n + 2) → S) (P : MvPolynomial (Fin (n + 2)) R) :
    aeval t (shift R (-c) P) = aeval (move c t) P := by
  rw [aeval_lem_64, show (fun i => t i + (((-c) i : ℤ) : S) * t 0) = move c t from
    funext fun i => by simp only [move, Pi.neg_apply, Int.cast_neg]; ring]

theorem alg_hom_eq_lem_53 (hc : c 0 = 0) : (shift R c).comp (shift R (-c)) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [shift, hc]

theorem alg_hom_eq_lem_184 (hc : c 0 = 0) : (shift R (-c)).comp (shift R c) = AlgHom.id R _ := by
  have h := alg_hom_eq_lem_53 (R := R) (-c) (by simp [hc])
  rwa [neg_neg] at h

theorem aux_injective_lem_318 (hc : c 0 = 0) : Function.Injective (shift R c) := fun P Q h => by
  have := congrArg (shift R (-c)) h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, alg_hom_eq_lem_184 c hc] at this

theorem of_mvpoly_lem_47 {P : MvPolynomial (Fin (n + 2)) R} {m : ℕ} (hP : P.IsHomogeneous m) :
    (shift R c P).IsHomogeneous m := by
  have h := hP.aeval _ fun i => (isHomogeneous_X R i).add (isHomogeneous_C_mul_X (c i : R) 0)
  rwa [one_mul] at h

theorem aeval_eval_of_mvpoly_lem_5 (hc : c 0 = 0) (t : Fin (n + 2) → S) (p : Polynomial (MvPolynomial (Fin (n + 2)) R))
    (y : S) : (p.map (shift R c).toRingHom).eval₂ (aeval (move c t)).toRingHom y =
      p.eval₂ (aeval t).toRingHom y := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun P => by simp [aeval_eq_of_mvpoly_lem_37 c hc]

end

theorem coeff_finsupp_eq_of_mvpoly_lem_35 {R : Type} [CommRing R] {G : MvPolynomial (Fin (n + 1)) R} {d : ℕ}
    (hG : G.IsHomogeneous d) : G.coeff (Finsupp.single 0 d) = eval (Pi.single (0 : Fin (n + 1)) (1 : R)) G := by
  classical
  conv_rhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_eq_single (Finsupp.single 0 d)]
  · rw [eval_monomial, Finsupp.prod_single_index (by simp)]
    simp
  · intro s hs aux_sym_8036
    rw [eval_monomial]
    obtain ⟨i, aux_sym_8999, hsi⟩ : ∃ i, i ≠ 0 ∧ s i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hs0 : s = Finsupp.single 0 (s 0) := by
        ext j
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Ne.symm hj, hcon j hj]
      have aux_sym_8921 : s.degree = d := by
        by_contra hne'
        exact mem_support_iff.mp hs (hG.coeff_eq_zero hne')
      rw [hs0, Finsupp.degree_single] at aux_sym_8921
      exact aux_sym_8036 (hs0.trans (by rw [aux_sym_8921]))
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsi) ?_)
    simp [aux_sym_8999, hsi]
  · intro h
    rw [notMem_support_iff.mp h, monomial_zero, map_zero]

theorem eval_lem_24 (c : Fin (n + 2) → ℤ) (x : Fin (n + 2) → ℤ) (P : MvPolynomial (Fin (n + 2)) ℤ) :
    eval x (shift ℤ c P) = eval (fun i => x i + c i * x 0) P := by
  have h : (eval x).comp (shift ℤ c).toRingHom = eval fun i => x i + c i * x 0 := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [shift]
    · intro i
      simp [shift]
      all_goals ring
  exact RingHom.congr_fun h P

theorem aux_lem_10760 {Δ : MvPolynomial (Fin (n + 2)) ℤ} {d : ℕ} (hΔ : Δ.IsHomogeneous d) (b : Fin (n + 1) → ℤ) :
    (shift ℤ (Fin.cons 0 b) Δ).coeff (Finsupp.single 0 d) = eval (Fin.cons 1 b) Δ := by
  rw [coeff_finsupp_eq_of_mvpoly_lem_35 (of_mvpoly_lem_47 _ hΔ), eval_lem_24]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Pi.single_apply, Fin.succ_ne_zero]

theorem eval_ne_zero_of_mvpoly_lem_5 {Δ : MvPolynomial (Fin (n + 2)) ℤ} {d : ℕ} (hΔ : Δ.IsHomogeneous d) (h0 : Δ ≠ 0) :
    ∃ b : Fin (n + 1) → ℕ, (∀ i, b i ≤ d) ∧ eval (Fin.cons 1 fun i => (b i : ℤ)) Δ ≠ 0 := by
  classical
  set Q := finSuccEquiv ℤ (n + 1) Δ with hQ
  have aux_sym_8921 : Δ.totalDegree = d := hΔ.totalDegree h0
  have hhom : ∀ i, (Q.coeff i).IsHomogeneous (d - i) := by
    intro i
    by_cases hi : i ≤ d
    · exact hΔ.finSuccEquiv_coeff_isHomogeneous i (d - i) (by omega)
    · have : Q.coeff i = 0 := by
        by_contra aux_sym_8036
        have := totalDegree_coeff_finSuccEquiv_add_le Δ i aux_sym_8036
        omega
      rw [this]
      exact isHomogeneous_zero _ _ _
  set D := Q.eval 1 with hD
  have h_step_4946 : D = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k := by
    rw [hD, Polynomial.eval_eq_sum_range]
    simp
  have hD0 : D ≠ 0 := by
    intro aux_sym_6647
    apply h0
    have h_step_17208 : Q = 0 := by
      ext1 i
      rw [Polynomial.coeff_zero]
      by_cases hi : i ≤ d
      · have h1 : homogeneousComponent (d - i) D = Q.coeff i := by
          rw [h_step_4946, map_sum, Finset.sum_eq_single i]
          · exact homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hhom i)) |>.trans
              (if_pos rfl)
          · intro k _ hki
            rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hhom k))]
            by_cases hk : k ≤ d
            · rw [if_neg (by omega)]
            · split_ifs
              · by_contra aux_sym_8036
                have := totalDegree_coeff_finSuccEquiv_add_le Δ k aux_sym_8036
                omega
              · rfl
          · intro hi'
            rw [Finset.mem_range, not_lt] at hi'
            exact homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hhom i)) |>.trans
              ((if_pos rfl).trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)))
        rw [← h1, aux_sym_6647, map_zero]
      · by_contra aux_sym_8036
        have := totalDegree_coeff_finSuccEquiv_add_le Δ i aux_sym_8036
        omega
    simpa [hQ] using h_step_17208
  have h_step_44953 : D.totalDegree ≤ d := by
    rw [h_step_4946]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    exact (hhom k).totalDegree_le.trans (Nat.sub_le d k)
  by_contra hcon
  push Not at hcon
  apply hD0
  refine eq_zero_of_eval_zero_at_prod_finset D (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → ℤ))
    (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree D i).trans h_step_44953)
  · have hx' := fun i => Finset.mem_image.mp (hx i)
    choose m hm h_step_54988 using hx'
    have hx'' : x = fun i => ((m i : ℕ) : ℤ) := funext fun i => (h_step_54988 i).symm
    have := hcon m (fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i)))
    rw [eval_eq_eval_mv_eval', Polynomial.eval_one_map] at this
    rw [hx'']
    exact this

section Extend
variable {L : Type} [Field L] [Algebra ℚ L] {N m : ℕ}

def aux_sym_383 (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) : Fin (N + m) → L :=
  Fin.addCases z fun j => aeval z (e j)

@[simp] theorem eq_of_mvpoly_lem_52 (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) (k : Fin N) :
    aux_sym_383 z e (Fin.castAdd m k) = z k := by
  simp [aux_sym_383]

@[simp] theorem aeval_eq_of_mvpoly_lem_15 (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) (j : Fin m) :
    aux_sym_383 z e (Fin.natAdd N j) = aeval z (e j) := by
  simp [aux_sym_383]

theorem eq_of_mvpoly_lem_56 (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) :
    aux_sym_383 z e ∘ Fin.castAdd m = z :=
  funext fun k => eq_of_mvpoly_lem_52 z e k

theorem eq_of_mvpoly_lem_209 (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) :
    Algebra.adjoin ℚ (Set.range (aux_sym_383 z e)) = Algebra.adjoin ℚ (Set.range z) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    induction k using Fin.addCases with
    | left k => rw [eq_of_mvpoly_lem_52]; exact Algebra.subset_adjoin ⟨k, rfl⟩
    | right j => rw [aeval_eq_of_mvpoly_lem_15, Algebra.adjoin_range_eq_range_aeval]; exact ⟨e j, rfl⟩
  · apply Algebra.adjoin_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨Fin.castAdd m k, eq_of_mvpoly_lem_52 z e k⟩

theorem ideal_ring_hom_eq_of_mvpoly_lem_3 (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) (rel : ℕ → MvPolynomial (Fin N) ℚ)
    (h : RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range rel))
    (aux_sym_7245 : ℕ → MvPolynomial (Fin (N + m)) ℚ)
    (aux_sym_8385 : ∀ j : Fin m, aux_sym_7245 j = X (Fin.natAdd N j) - rename (Fin.castAdd m) (e j))
    (aux_sym_6193 : ∀ i, aux_sym_7245 (m + i) = rename (Fin.castAdd m) (rel i)) :
    RingHom.ker (aeval (R := ℚ) (aux_sym_383 z e)) = Ideal.span (Set.range aux_sym_7245) := by
  set π : MvPolynomial (Fin (N + m)) ℚ →ₐ[ℚ] MvPolynomial (Fin N) ℚ := aeval (Fin.addCases X e) with h_step_19126
  have hπ : (aeval z).comp π = aeval (aux_sym_383 z e) := by
    apply MvPolynomial.algHom_ext
    intro k
    induction k using Fin.addCases with
    | left k => simp [π]
    | right j => simp [π]
  set J := Ideal.span (Set.range aux_sym_7245) with aux_sym_5952
  have hq : (Ideal.Quotient.mkₐ ℚ J).comp ((rename (Fin.castAdd m)).comp π) = Ideal.Quotient.mkₐ ℚ J := by
    apply MvPolynomial.algHom_ext
    intro k
    induction k using Fin.addCases with
    | left k => simp [π]
    | right j =>
      simp only [AlgHom.comp_apply, π, aeval_X, Fin.addCases_right, Ideal.Quotient.mkₐ_eq_mk]
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub, ← aux_sym_8385 j]
      exact J.neg_mem (Ideal.subset_span ⟨j, rfl⟩)
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have h1 : π p ∈ RingHom.ker (aeval (R := ℚ) z) := by
      rw [RingHom.mem_ker]
      rw [← AlgHom.comp_apply, hπ]
      exact hp
    rw [h] at h1
    have h2 : rename (Fin.castAdd m) (π p) ∈ J := by
      have := Ideal.mem_map_of_mem (rename (R := ℚ) (Fin.castAdd m)) h1
      rw [Ideal.map_span] at this
      refine Ideal.span_mono ?_ this
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨m + i, aux_sym_6193 i⟩
    have h3 : Ideal.Quotient.mk J p = Ideal.Quotient.mk J (rename (Fin.castAdd m) (π p)) := by
      have := DFunLike.congr_fun hq p
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
      exact this.symm
    rw [Ideal.Quotient.eq] at h3
    simpa using J.add_mem h3 h2
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases lt_or_ge i m with hi | hi
    · rw [show aux_sym_7245 i = _ from aux_sym_8385 ⟨i, hi⟩, map_sub, aeval_X, aeval_rename, eq_of_mvpoly_lem_56,
        aeval_eq_of_mvpoly_lem_15, sub_self]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [aux_sym_6193, aeval_rename, eq_of_mvpoly_lem_56]
      have : rel k ∈ RingHom.ker (aeval (R := ℚ) z) := h ▸ Ideal.subset_span ⟨k, rfl⟩
      exact this

end Extend

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6193
