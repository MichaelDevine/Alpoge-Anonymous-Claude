import Proofs.General.AuxLemmas912

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyPolyNs46
open AuxNs3968 AuxNs3968.AuxNs204

section Regular

variable {R : Type} [CommRing R]

private def aux_sym_2463 (l : Fin 3 → R) : AuxNs781 R := ∑ i, C (l i) * MvPolynomial.X i

private lemma aux_lem_15999 (l : Fin 3 → R) (m : ℕ) : (aux_sym_2463 l ^ m).IsHomogeneous m := by
  have h : (aux_sym_2463 l).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i
  simpa using h.pow m

private lemma aeval_lem_17 (l : Fin 3 → R) (X : Fin 3 → R⸨X⸩) :
    aeval X (aux_sym_2463 l) = ∑ i, l i • X i := by
  simp only [aux_sym_2463, map_sum, map_mul, aeval_C, aeval_X]
  exact Finset.sum_congr rfl fun i _ => (laurent_alg_hom_eq_lem_5 _ _).symm

private lemma of_laurent_lem_13 {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : AuxNs19 X y) (hz : AuxNs19 X z) :
    AuxNs19 X (y + z) := by
  intro l hl
  obtain ⟨n, H, hH, h_step_8828⟩ := hy l hl
  obtain ⟨m, K, hK, h_step_43403⟩ := hz l hl
  refine ⟨n + m, H * aux_sym_2463 l ^ m + K * aux_sym_2463 l ^ n, ?_, ?_⟩
  · refine (hH.mul (aux_lem_15999 l m)).add ?_
    rw [add_comm]
    exact hK.mul (aux_lem_15999 l n)
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_lem_17, ← h_step_8828, ← h_step_43403]
    ring

private lemma of_laurent_lem_39 {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : AuxNs19 X y) (hz : AuxNs19 X z) :
    AuxNs19 X (y * z) := by
  intro l hl
  obtain ⟨n, H, hH, h_step_8828⟩ := hy l hl
  obtain ⟨m, K, hK, h_step_43403⟩ := hz l hl
  refine ⟨n + m, H * K, hH.mul hK, ?_⟩
  rw [map_mul, ← h_step_8828, ← h_step_43403]
  ring

private lemma laurent_alg_hom_lem_6 (X : Fin 3 → R⸨X⸩) (r : R) : AuxNs19 X (algebraMap R R⸨X⸩ r) := by
  intro l _
  exact ⟨0, C r, isHomogeneous_C _ r, by simp⟩

private def subalgebraDef_28 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | AuxNs19 X y}
  mul_mem' := of_laurent_lem_39
  add_mem' := of_laurent_lem_13
  algebraMap_mem' := laurent_alg_hom_lem_6 X

private lemma of_laurent_lem_30 {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (h : y ∈ aux_decl_46 X) : AuxNs19 X y :=
  Algebra.adjoin_le (S := subalgebraDef_28 X) (fun _ h => h) h

end Regular


section AuxNs6470

variable {E : Type} [Field E]

private def AuxNs2422 (o : ℤ) (a : E) (y : E⸨X⸩) : Prop := y.coeff o = a ∧ ∀ n < o, y.coeff n = 0

private lemma AuxNs2422.eq {o : ℤ} {a : E} {y : E⸨X⸩} (h : AuxNs2422 o a y) (ha : a ≠ 0) :
    y ≠ 0 ∧ y.order = o ∧ y.leadingCoeff = a := by
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (h.1.symm ▸ ha)
  have hle : y.order ≤ o := HahnSeries.order_le_of_coeff_ne_zero (h.1.symm ▸ ha)
  have aux_sym_1561 : o ≤ y.order := by
    by_contra hlt
    exact hy (HahnSeries.coeff_order_eq_zero.1 (h.2 _ (lt_of_not_ge hlt)))
  have ho : y.order = o := le_antisymm hle aux_sym_1561
  exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩

private lemma of_laurent_lem_17 (y : E⸨X⸩) : AuxNs2422 y.order y.leadingCoeff y :=
  ⟨HahnSeries.leadingCoeff_eq.symm, fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

private lemma AuxNs2422.mul {o o' : ℤ} {a b : E} {y z : E⸨X⸩} (hy : AuxNs2422 o a y) (hz : AuxNs2422 o' b z) (ha : a ≠ 0)
    (hb : b ≠ 0) : AuxNs2422 (o + o') (a * b) (y * z) := by
  obtain ⟨hy0, hyo, aux_sym_4173⟩ := hy.eq ha
  obtain ⟨h_step_18726, h_step_49849, h_step_8231⟩ := hz.eq hb
  have h := of_laurent_lem_17 (y * z)
  rwa [HahnSeries.order_mul hy0 h_step_18726, HahnSeries.leadingCoeff_mul, hyo, h_step_49849, aux_sym_4173, h_step_8231] at h

private lemma AuxNs2422.pow {k : ℕ} {y : E⸨X⸩} (hy : AuxNs2422 (-(k : ℤ)) 1 y) (j : ℕ) :
    AuxNs2422 (-((k * j : ℕ) : ℤ)) 1 (y ^ j) := by
  induction j with
  | zero => exact ⟨by simp, fun n hn => by simp only [Nat.mul_zero, Nat.cast_zero, neg_zero] at hn; simp [HahnSeries.coeff_one, hn.ne]⟩
  | succ j ih =>
    have h := ih.mul hy one_ne_zero one_ne_zero
    have e : (-((k * (j + 1) : ℕ) : ℤ)) = -((k * j : ℕ) : ℤ) + -(k : ℤ) := by push_cast; ring
    rw [mul_one] at h
    rw [pow_succ, e]
    exact h

private lemma AuxNs2422.aux_lem_506 {o : ℤ} {a : E} {y w : E⸨X⸩} (h : AuxNs2422 o a y) (hw : ∀ n ≤ o, w.coeff n = 0) :
    AuxNs2422 o a (y + w) :=
  ⟨by rw [HahnSeries.coeff_add, h.1, hw o le_rfl, add_zero], fun n hn => by
    rw [HahnSeries.coeff_add, h.2 n hn, hw n hn.le, add_zero]⟩

private lemma of_laurent_lem_12 {k : ℕ} {y : E⸨X⸩} (hy : AuxNs2916 k y) : AuxNs2422 (-(k : ℤ)) 1 y := hy

private lemma poly_aeval_of_laurent_lem_2 {k : ℕ} (hk : 0 < k) {y : E⸨X⸩} (hy : AuxNs2916 k y) (P : Polynomial E) :
    AuxNs2422 (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (Polynomial.aeval y P) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
  simp only [← laurent_alg_hom_eq_lem_5]
  have htop : AuxNs2422 (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (P.coeff P.natDegree • y ^ P.natDegree) := by
    have h := (of_laurent_lem_12 hy).pow P.natDegree
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_smul, h.1, smul_eq_mul, mul_one, Polynomial.coeff_natDegree]
    · rw [HahnSeries.coeff_smul, h.2 n hn, smul_zero]
  refine htop.aux_lem_506 fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : k * j < k * P.natDegree := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) hk
  have : ((k * j : ℕ) : ℤ) < ((k * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hj'
  rw [HahnSeries.coeff_smul, ((of_laurent_lem_12 hy).pow j).2 n (by linarith), smul_zero]

private lemma aux_eq_lem_384 {K : ℕ} (hK : 0 < K) {i j : Fin K} {d d' : ℕ}
    (h : -((K * d : ℕ) : ℤ) + -(((K + 1) * (i : ℕ) : ℕ) : ℤ) = -((K * d' : ℕ) : ℤ) + -(((K + 1) * (j : ℕ) : ℕ) : ℤ)) :
    i = j := by
  push_cast at h
  have hij : ((i : ℕ) : ℤ) - (j : ℕ) = K * ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) := by linear_combination (-1 : ℤ) * h
  have hi : ((i : ℕ) : ℤ) < K := by exact_mod_cast i.2
  have hj : ((j : ℕ) : ℤ) < K := by exact_mod_cast j.2
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have hm : (d' : ℤ) - d - (i : ℕ) + (j : ℕ) = 0 := by
    rcases lt_trichotomy ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) 0 with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  rw [hm, mul_zero] at hij
  exact Fin.ext (by omega)

private lemma poly_aeval_ne_zero_of_laurent_lem {g : ℕ} (hg : 0 < g) {y z : E⸨X⸩} (hy : AuxNs2916 (2 * g) y)
    (hz : AuxNs2916 (2 * g + 1) z) (P : Fin (2 * g) → Polynomial E) (hP : ∃ i, P i ≠ 0) :
    ∑ i, Polynomial.aeval y (P i) * z ^ (i : ℕ) ≠ 0 := by
  classical
  set o : Fin (2 * g) → ℤ := fun i =>
    -((2 * g * (P i).natDegree : ℕ) : ℤ) + -(((2 * g + 1) * (i : ℕ) : ℕ) : ℤ) with ho
  have hlead : ∀ i, P i ≠ 0 → AuxNs2422 (o i) ((P i).leadingCoeff * 1) (Polynomial.aeval y (P i) * z ^ (i : ℕ)) :=
    fun i hi => (poly_aeval_of_laurent_lem_2 (by omega) hy (P i)).mul ((of_laurent_lem_12 hz).pow i)
      (Polynomial.leadingCoeff_ne_zero.2 hi) one_ne_zero
  set s := Finset.univ.filter fun i => P i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hP
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨i₀, h_step_36389, aux_sym_2099⟩ := s.exists_min_image o hs
  have hi₀ : P i₀ ≠ 0 := (Finset.mem_filter.1 h_step_36389).2
  intro hsum
  have hc := congrArg (fun w : E⸨X⸩ => w.coeff (o i₀)) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · rw [(hlead i₀ hi₀).1, mul_one] at hc
    exact Polynomial.leadingCoeff_ne_zero.2 hi₀ hc
  · intro i _ aux_sym_8036
    by_cases hi : P i = 0
    · simp [hi]
    · refine (hlead i hi).2 _ (lt_of_le_of_ne (aux_sym_2099 i (by simp [s, hi])) fun heq => aux_sym_8036 ?_)
      exact (aux_eq_lem_384 (by omega) heq).symm
  · intro h
    exact absurd (Finset.mem_univ i₀) h

end AuxNs6470

section Generators

variable {E : Type} [Field E]

private lemma ne_zero_of_laurent_subalgebra_lem_2 (cells : AuxNs66) {g : ℕ} (hg : 0 < g) (C : AuxStruct209 E g) (hC : C.AuxNs91)
    {A : Subalgebra E E⸨X⸩} (h_step_2826 : C.ring = A) {y z : E⸨X⸩} (hy : y ∈ A) (hz : z ∈ A) (h_step_50446 : AuxNs2916 (2 * g) y)
    (h_step_9658 : AuxNs2916 (2 * g + 1) z) {a : E⸨X⸩} (ha : a ∈ A) :
    ∃ r ∈ Algebra.adjoin E {y}, r ≠ 0 ∧ r * a ∈ Algebra.adjoin E {y, z} := by
  classical
  set y' : A := ⟨y, hy⟩
  set z' : A := ⟨z, hz⟩
  obtain ⟨hfin, hrank⟩ := ((cells.aux_sym_10313.aux_sym_9094 E g A).2 C hC h_step_2826).2.2 (2 * g) y' h_step_50446 (by omega)
  set S := Algebra.adjoin E {y'}
  let v : Fin (2 * g + 1) → A := Fin.cons ⟨a, ha⟩ (fun i : Fin (2 * g) => z' ^ (i : ℕ))
  have aux_sym_6589 : ¬ LinearIndependent S v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [hrank, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 aux_sym_6589
  rw [Fin.sum_univ_succ] at hc
  have aux_sym_1515 : ∀ (s : S) (w : A), ((s • w : A) : E⸨X⸩) = ((s : A) : E⸨X⸩) * w := fun s w => rfl
  have hc' := congrArg (fun w : A => (w : E⸨X⸩)) hc
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero, aux_sym_1515] at hc'
  have hmem : ∀ s : S, ((s : A) : E⸨X⸩) ∈ Algebra.adjoin E {y} := by
    intro s
    have aux_sym_5060 : S.map A.val = Algebra.adjoin E {y} := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← aux_sym_5060]
    exact ⟨s, s.2, rfl⟩
  have aux_sym_8036 : ∀ s : S, s ≠ 0 → ((s : A) : E⸨X⸩) ≠ 0 := fun s hs h =>
    hs (Subtype.ext (Subtype.ext h))
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have hz' : z ∈ Algebra.adjoin E {y, z} := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have h0 : c 0 ≠ 0 := by
    intro h0
    rw [h0] at hc'
    simp only [ZeroMemClass.coe_zero, zero_mul, zero_add] at hc'
    have hP : ∀ j : Fin (2 * g), ∃ P : Polynomial E, Polynomial.aeval y P = ((c j.succ : A) : E⸨X⸩) := by
      intro j
      have := hmem (c j.succ)
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      exact this
    choose P hP using hP
    refine poly_aeval_ne_zero_of_laurent_lem hg h_step_50446 h_step_9658 P ?_ ?_
    · induction i using Fin.cases with
      | zero => exact absurd h0 hi
      | succ j =>
        refine ⟨j, fun h_step_48230 => aux_sym_8036 _ hi ?_⟩
        rw [← hP j, h_step_48230, map_zero]
    · rw [← hc']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP j]
      simp [v, z']
  refine ⟨((c 0 : A) : E⸨X⸩), hmem _, aux_sym_8036 _ h0, ?_⟩
  have hra : ((c 0 : A) : E⸨X⸩) * a = -∑ j : Fin (2 * g), ((c j.succ : A) : E⸨X⸩) * z ^ (j : ℕ) := by
    rw [eq_neg_iff_add_eq_zero, ← hc']
    simp [v, z']
  rw [hra]
  exact neg_mem (Subalgebra.sum_mem _ fun j _ => mul_mem (hsub (hmem _)) (pow_mem hz' _))

theorem laurent_aeval_ne_zero_of_sum_lem (cells : AuxNs66) {g : ℕ} (hg : 0 < g) {G : AuxNs781 E} {x : Fin 3 → E}
    {X : Fin 3 → E⸨X⸩} {ρ : E⸨X⸩} (hX : laurentDef_15 G x X ρ) (C : AuxStruct209 E g) (hC : C.AuxNs91) (h_step_2826 : C.ring = aux_decl_46 X)
    (l : Fin 3 → E) (hl : ∑ i, l i * x i = 0) (h_step_43164 : ∑ i, l i • X i ≠ 0) (c : E⸨X⸩) (hc : c ≠ 0)
    (h_step_31711 : ∀ j, c * X j ∈ aux_decl_46 X) (y z : E⸨X⸩) (hy : y ∈ aux_decl_46 X) (hz : z ∈ aux_decl_46 X)
    (h_step_50446 : AuxNs2916 (2 * g) y) (h_step_9658 : AuxNs2916 (2 * g + 1) z) :
    ∃ (c' : E⸨X⸩) (n : ℕ) (H H' : AuxNs781 E), c' ≠ 0 ∧ (∀ j, c' * X j ∈ Algebra.adjoin E {y, z}) ∧
      H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X H' ≠ 0 ∧ y * aeval X H' = z * aeval X H := by
  classical
  have h_step_18726 : z ≠ 0 := fun h => by simp [h, AuxNs2916] at h_step_9658
  have hl' : ∑ i, l i * (X i).coeff 0 = 0 := by simpa [fun i => (hX.2.1 i).1] using hl
  obtain ⟨n, aux_sym_10496, h_step_26561, h_step_8828⟩ := of_laurent_lem_30 hy l hl'
  obtain ⟨m, aux_sym_1830, h_step_21811, h_step_44395⟩ := of_laurent_lem_30 hz l hl'
  choose r hr hr0 hra using fun j => ne_zero_of_laurent_subalgebra_lem_2 cells hg C hC h_step_2826 hy hz h_step_50446 h_step_9658 (h_step_31711 j)
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  refine ⟨(∏ k, r k) * c, n + m, aux_sym_10496 * aux_sym_2463 l ^ m, aux_sym_1830 * aux_sym_2463 l ^ n,
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hr0 k) hc, fun j => ?_,
    h_step_26561.mul (aux_lem_15999 l m), ?_, ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have e : r j * (∏ k ∈ Finset.univ.erase j, r k) * c * X j =
        (∏ k ∈ Finset.univ.erase j, r k) * (r j * (c * X j)) := by ring
    rw [e]
    exact mul_mem (Subalgebra.prod_mem _ fun k _ => hsub (hr k)) (hra j)
  · rw [add_comm]
    exact h_step_21811.mul (aux_lem_15999 l n)
  · rw [map_mul, map_pow, aeval_lem_17, ← h_step_44395]
    exact mul_ne_zero (mul_ne_zero h_step_18726 (pow_ne_zero _ h_step_43164)) (pow_ne_zero _ h_step_43164)
  · rw [map_mul, map_pow, map_mul, map_pow, aeval_lem_17, ← h_step_8828, ← h_step_44395]
    ring

end Generators

end aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyPolyNs46
