import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.MatrixLinearRegularNs2
open Genus Genus.PolynomialRingsNs50

section Regular

variable {R : Type} [CommRing R]

private def mvpolyPolyDef_320 (l : Fin 3 → R) : PolynomialRingsNs232 R := ∑ i, C (l i) * MvPolynomial.X i

private lemma matrix_linear_eq_lem_6828 (l : Fin 3 → R) (m : ℕ) : (mvpolyPolyDef_320 l ^ m).IsHomogeneous m := by
  have h : (mvpolyPolyDef_320 l).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i
  simpa using h.pow m

private lemma sum_eq_lem_678 (l : Fin 3 → R) (X : Fin 3 → R⸨X⸩) :
    aeval X (mvpolyPolyDef_320 l) = ∑ i, l i • X i := by
  simp only [mvpolyPolyDef_320, map_sum, map_mul, aeval_C, aeval_X]
  exact Finset.sum_congr rfl fun i _ => (polynomial_rings_eq_lem_646 _ _).symm

private lemma matrix_linear_prop_lem_880 {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : LinearRecurrenceNs X y) (hz : LinearRecurrenceNs X z) :
    LinearRecurrenceNs X (y + z) := by
  intro l hl
  obtain ⟨n, H, hH, h_eq_hyp_1518⟩ := hy l hl
  obtain ⟨m, K, hK, h_mem_hyp_3330⟩ := hz l hl
  refine ⟨n + m, H * mvpolyPolyDef_320 l ^ m + K * mvpolyPolyDef_320 l ^ n, ?_, ?_⟩
  · refine (hH.mul (matrix_linear_eq_lem_6828 l m)).add ?_
    rw [add_comm]
    exact hK.mul (matrix_linear_eq_lem_6828 l n)
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, sum_eq_lem_678, ← h_eq_hyp_1518, ← h_mem_hyp_3330]
    ring

private lemma matrix_linear_prop_lem_2500 {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : LinearRecurrenceNs X y) (hz : LinearRecurrenceNs X z) :
    LinearRecurrenceNs X (y * z) := by
  intro l hl
  obtain ⟨n, H, hH, h_eq_hyp_1518⟩ := hy l hl
  obtain ⟨m, K, hK, h_mem_hyp_3330⟩ := hz l hl
  refine ⟨n + m, H * K, hH.mul hK, ?_⟩
  rw [map_mul, ← h_eq_hyp_1518, ← h_mem_hyp_3330]
  ring

private lemma matrix_linear_eq_lem_12226 (X : Fin 3 → R⸨X⸩) (r : R) : LinearRecurrenceNs X (algebraMap R R⸨X⸩ r) := by
  intro l _
  exact ⟨0, C r, isHomogeneous_C _ r, by simp⟩

private def polynomialRingsDef_1004 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | LinearRecurrenceNs X y}
  mul_mem' := matrix_linear_prop_lem_2500
  add_mem' := matrix_linear_prop_lem_880
  algebraMap_mem' := matrix_linear_eq_lem_12226 X

private lemma matrix_linear_eq_lem_10800 {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (h : y ∈ lin_indep_eq_lem X) : LinearRecurrenceNs X y :=
  Algebra.adjoin_le (S := polynomialRingsDef_1004 X) (fun _ h => h) h

end Regular


section WittSubspaceNs1140

variable {E : Type} [Field E]

private def MatrixLinearRegularNs (o : ℤ) (a : E) (y : E⸨X⸩) : Prop := y.coeff o = a ∧ ∀ n < o, y.coeff n = 0

private lemma MatrixLinearRegularNs.eq {o : ℤ} {a : E} {y : E⸨X⸩} (h : MatrixLinearRegularNs o a y) (ha : a ≠ 0) :
    y ≠ 0 ∧ y.order = o ∧ y.leadingCoeff = a := by
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (h.1.symm ▸ ha)
  have hle : y.order ≤ o := HahnSeries.order_le_of_coeff_ne_zero (h.1.symm ▸ ha)
  have IsSumExistsPred28 : o ≤ y.order := by
    by_contra hlt
    exact hy (HahnSeries.coeff_order_eq_zero.1 (h.2 _ (lt_of_not_ge hlt)))
  have ho : y.order = o := le_antisymm hle IsSumExistsPred28
  exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩

private lemma coeff_ne_zero_lem_32 (y : E⸨X⸩) : MatrixLinearRegularNs y.order y.leadingCoeff y :=
  ⟨HahnSeries.leadingCoeff_eq.symm, fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

private lemma MatrixLinearRegularNs.mul {o o' : ℤ} {a b : E} {y z : E⸨X⸩} (hy : MatrixLinearRegularNs o a y) (hz : MatrixLinearRegularNs o' b z) (ha : a ≠ 0)
    (hb : b ≠ 0) : MatrixLinearRegularNs (o + o') (a * b) (y * z) := by
  obtain ⟨hy0, hyo, artin_galois_eq_lem_3756⟩ := hy.eq ha
  obtain ⟨h_step_hyp_21172, h_coeff_ne_hyp, h_log_height_finrank_le_hyp⟩ := hz.eq hb
  have h := coeff_ne_zero_lem_32 (y * z)
  rwa [HahnSeries.order_mul hy0 h_step_hyp_21172, HahnSeries.leadingCoeff_mul, hyo, h_coeff_ne_hyp, artin_galois_eq_lem_3756, h_log_height_finrank_le_hyp] at h

private lemma MatrixLinearRegularNs.pow {k : ℕ} {y : E⸨X⸩} (hy : MatrixLinearRegularNs (-(k : ℤ)) 1 y) (j : ℕ) :
    MatrixLinearRegularNs (-((k * j : ℕ) : ℤ)) 1 (y ^ j) := by
  induction j with
  | zero => exact ⟨by simp, fun n hn => by simp only [Nat.mul_zero, Nat.cast_zero, neg_zero] at hn; simp [HahnSeries.coeff_one, hn.ne]⟩
  | succ j ih =>
    have h := ih.mul hy one_ne_zero one_ne_zero
    have e : (-((k * (j + 1) : ℕ) : ℤ)) = -((k * j : ℕ) : ℤ) + -(k : ℤ) := by push_cast; ring
    rw [mul_one] at h
    rw [pow_succ, e]
    exact h

private lemma MatrixLinearRegularNs.core_arithmetic_eq_lem_238 {o : ℤ} {a : E} {y w : E⸨X⸩} (h : MatrixLinearRegularNs o a y) (hw : ∀ n ≤ o, w.coeff n = 0) :
    MatrixLinearRegularNs o a (y + w) :=
  ⟨by rw [HahnSeries.coeff_add, h.1, hw o le_rfl, add_zero], fun n hn => by
    rw [HahnSeries.coeff_add, h.2 n hn, hw n hn.le, add_zero]⟩

private lemma poly_nat_deg_lt_lem_4 {k : ℕ} {y : E⸨X⸩} (hy : CoreArithmeticEchelonNs2 k y) : MatrixLinearRegularNs (-(k : ℤ)) 1 y := hy

private lemma poly_nat_deg_prop_lem {k : ℕ} (hk : 0 < k) {y : E⸨X⸩} (hy : CoreArithmeticEchelonNs2 k y) (P : Polynomial E) :
    MatrixLinearRegularNs (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (Polynomial.aeval y P) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
  simp only [← polynomial_rings_eq_lem_646]
  have htop : MatrixLinearRegularNs (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (P.coeff P.natDegree • y ^ P.natDegree) := by
    have h := (poly_nat_deg_lt_lem_4 hy).pow P.natDegree
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_smul, h.1, smul_eq_mul, mul_one, Polynomial.coeff_natDegree]
    · rw [HahnSeries.coeff_smul, h.2 n hn, smul_zero]
  refine htop.core_arithmetic_eq_lem_238 fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : k * j < k * P.natDegree := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) hk
  have : ((k * j : ℕ) : ℤ) < ((k * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hj'
  rw [HahnSeries.coeff_smul, ((poly_nat_deg_lt_lem_4 hy).pow j).2 n (by linarith), smul_zero]

private lemma matrix_linear_eq_lem_318 {K : ℕ} (hK : 0 < K) {i j : Fin K} {d d' : ℕ}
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

private lemma poly_sum_ne_zero_lem {g : ℕ} (hg : 0 < g) {y z : E⸨X⸩} (hy : CoreArithmeticEchelonNs2 (2 * g) y)
    (hz : CoreArithmeticEchelonNs2 (2 * g + 1) z) (P : Fin (2 * g) → Polynomial E) (hP : ∃ i, P i ≠ 0) :
    ∑ i, Polynomial.aeval y (P i) * z ^ (i : ℕ) ≠ 0 := by
  classical
  set o : Fin (2 * g) → ℤ := fun i =>
    -((2 * g * (P i).natDegree : ℕ) : ℤ) + -(((2 * g + 1) * (i : ℕ) : ℕ) : ℤ) with ho
  have hlead : ∀ i, P i ≠ 0 → MatrixLinearRegularNs (o i) ((P i).leadingCoeff * 1) (Polynomial.aeval y (P i) * z ^ (i : ℕ)) :=
    fun i hi => (poly_nat_deg_prop_lem (by omega) hy (P i)).mul ((poly_nat_deg_lt_lem_4 hz).pow i)
      (Polynomial.leadingCoeff_ne_zero.2 hi) one_ne_zero
  set s := Finset.univ.filter fun i => P i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hP
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨i₀, h_mem_hyp_2810, artin_galois_exists_of_submodule_matrix_lem⟩ := s.exists_min_image o hs
  have hi₀ : P i₀ ≠ 0 := (Finset.mem_filter.1 h_mem_hyp_2810).2
  intro hsum
  have hc := congrArg (fun w : E⸨X⸩ => w.coeff (o i₀)) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · rw [(hlead i₀ hi₀).1, mul_one] at hc
    exact Polynomial.leadingCoeff_ne_zero.2 hi₀ hc
  · intro i _ coeff_ne_zero_of_val_lem
    by_cases hi : P i = 0
    · simp [hi]
    · refine (hlead i hi).2 _ (lt_of_le_of_ne (artin_galois_exists_of_submodule_matrix_lem i (by simp [s, hi])) fun heq => coeff_ne_zero_of_val_lem ?_)
      exact (matrix_linear_eq_lem_318 (by omega) heq).symm
  · intro h
    exact absurd (Finset.mem_univ i₀) h

end WittSubspaceNs1140

section Generators

variable {E : Type} [Field E]

private lemma matrix_linear_exists_lem_338 (cells : ConvexMeasureNs20) {g : ℕ} (hg : 0 < g) (C : CoreArithmeticNs2430 E g) (hC : C.CoreArithmeticModelNs)
    {A : Subalgebra E E⸨X⸩} (h_mem_hyp_258 : C.ring = A) {y z : E⸨X⸩} (hy : y ∈ A) (hz : z ∈ A) (h_step_hyp_56996 : CoreArithmeticEchelonNs2 (2 * g) y)
    (h_norm_sum_le_hyp_2 : CoreArithmeticEchelonNs2 (2 * g + 1) z) {a : E⸨X⸩} (ha : a ∈ A) :
    ∃ r ∈ Algebra.adjoin E {y}, r ≠ 0 ∧ r * a ∈ Algebra.adjoin E {y, z} := by
  classical
  set y' : A := ⟨y, hy⟩
  set z' : A := ⟨z, hz⟩
  obtain ⟨hfin, hrank⟩ := ((cells.core_arithmetic_eq_lem_24118.val_fld_5536 E g A).2 C hC h_mem_hyp_258).2.2 (2 * g) y' h_step_hyp_56996 (by omega)
  set S := Algebra.adjoin E {y'}
  let v : Fin (2 * g + 1) → A := Fin.cons ⟨a, ha⟩ (fun i : Fin (2 * g) => z' ^ (i : ℕ))
  have core_arithmetic_eq_lem_15176 : ¬ LinearIndependent S v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [hrank, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 core_arithmetic_eq_lem_15176
  rw [Fin.sum_univ_succ] at hc
  have zmodDef_48 : ∀ (s : S) (w : A), ((s • w : A) : E⸨X⸩) = ((s : A) : E⸨X⸩) * w := fun s w => rfl
  have hc' := congrArg (fun w : A => (w : E⸨X⸩)) hc
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero, zmodDef_48] at hc'
  have hmem : ∀ s : S, ((s : A) : E⸨X⸩) ∈ Algebra.adjoin E {y} := by
    intro s
    have mvpoly_poly_coeff_eq_lem_106 : S.map A.val = Algebra.adjoin E {y} := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← mvpoly_poly_coeff_eq_lem_106]
    exact ⟨s, s.2, rfl⟩
  have coeff_ne_zero_of_val_lem : ∀ s : S, s ≠ 0 → ((s : A) : E⸨X⸩) ≠ 0 := fun s hs h =>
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
    refine poly_sum_ne_zero_lem hg h_step_hyp_56996 h_norm_sum_le_hyp_2 P ?_ ?_
    · induction i using Fin.cases with
      | zero => exact absurd h0 hi
      | succ j =>
        refine ⟨j, fun h_step_hyp_54458 => coeff_ne_zero_of_val_lem _ hi ?_⟩
        rw [← hP j, h_step_hyp_54458, map_zero]
    · rw [← hc']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP j]
      simp [v, z']
  refine ⟨((c 0 : A) : E⸨X⸩), hmem _, coeff_ne_zero_of_val_lem _ h0, ?_⟩
  have hra : ((c 0 : A) : E⸨X⸩) * a = -∑ j : Fin (2 * g), ((c j.succ : A) : E⸨X⸩) * z ^ (j : ℕ) := by
    rw [eq_neg_iff_add_eq_zero, ← hc']
    simp [v, z']
  rw [hra]
  exact neg_mem (Subalgebra.sum_mem _ fun j _ => mul_mem (hsub (hmem _)) (pow_mem hz' _))

theorem matrix_linear_exists_of_sum_lem_4 (cells : ConvexMeasureNs20) {g : ℕ} (hg : 0 < g) {G : PolynomialRingsNs232 E} {x : Fin 3 → E}
    {X : Fin 3 → E⸨X⸩} {ρ : E⸨X⸩} (hX : IsDerivCoeffEqZeroPred G x X ρ) (C : CoreArithmeticNs2430 E g) (hC : C.CoreArithmeticModelNs) (h_mem_hyp_258 : C.ring = lin_indep_eq_lem X)
    (l : Fin 3 → E) (hl : ∑ i, l i * x i = 0) (h_diff_on_diff_hyp_36 : ∑ i, l i • X i ≠ 0) (c : E⸨X⸩) (hc : c ≠ 0)
    (h_subset_hyp_160 : ∀ j, c * X j ∈ lin_indep_eq_lem X) (y z : E⸨X⸩) (hy : y ∈ lin_indep_eq_lem X) (hz : z ∈ lin_indep_eq_lem X)
    (h_step_hyp_56996 : CoreArithmeticEchelonNs2 (2 * g) y) (h_norm_sum_le_hyp_2 : CoreArithmeticEchelonNs2 (2 * g + 1) z) :
    ∃ (c' : E⸨X⸩) (n : ℕ) (H H' : PolynomialRingsNs232 E), c' ≠ 0 ∧ (∀ j, c' * X j ∈ Algebra.adjoin E {y, z}) ∧
      H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X H' ≠ 0 ∧ y * aeval X H' = z * aeval X H := by
  classical
  have h_step_hyp_21172 : z ≠ 0 := fun h => by simp [h, CoreArithmeticEchelonNs2] at h_norm_sum_le_hyp_2
  have hl' : ∑ i, l i * (X i).coeff 0 = 0 := by simpa [fun i => (hX.2.1 i).1] using hl
  obtain ⟨n, PolynomialRingsNs2228, h_matrix_mem_hyp_2, h_eq_hyp_1518⟩ := matrix_linear_eq_lem_10800 hy l hl'
  obtain ⟨m, CombinatoricsGraphNs186, h_step_hyp_24646, h_mem_hyp_3410⟩ := matrix_linear_eq_lem_10800 hz l hl'
  choose r hr hr0 hra using fun j => matrix_linear_exists_lem_338 cells hg C hC h_mem_hyp_258 hy hz h_step_hyp_56996 h_norm_sum_le_hyp_2 (h_subset_hyp_160 j)
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  refine ⟨(∏ k, r k) * c, n + m, PolynomialRingsNs2228 * mvpolyPolyDef_320 l ^ m, CombinatoricsGraphNs186 * mvpolyPolyDef_320 l ^ n,
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hr0 k) hc, fun j => ?_,
    h_matrix_mem_hyp_2.mul (matrix_linear_eq_lem_6828 l m), ?_, ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have e : r j * (∏ k ∈ Finset.univ.erase j, r k) * c * X j =
        (∏ k ∈ Finset.univ.erase j, r k) * (r j * (c * X j)) := by ring
    rw [e]
    exact mul_mem (Subalgebra.prod_mem _ fun k _ => hsub (hr k)) (hra j)
  · rw [add_comm]
    exact h_step_hyp_24646.mul (matrix_linear_eq_lem_6828 l n)
  · rw [map_mul, map_pow, sum_eq_lem_678, ← h_mem_hyp_3410]
    exact mul_ne_zero (mul_ne_zero h_step_hyp_21172 (pow_ne_zero _ h_diff_on_diff_hyp_36)) (pow_ne_zero _ h_diff_on_diff_hyp_36)
  · rw [map_mul, map_pow, map_mul, map_pow, sum_eq_lem_678, ← h_eq_hyp_1518, ← h_mem_hyp_3410]
    ring

end Generators

end Arithmetic2.MilnorWood.PolynomialRingsNs482.MatrixLinearRegularNs2
