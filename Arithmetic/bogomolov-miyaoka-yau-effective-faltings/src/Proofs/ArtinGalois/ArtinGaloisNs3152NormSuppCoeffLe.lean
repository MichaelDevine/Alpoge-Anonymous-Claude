import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Norm

variable {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0)

private lemma supp_coeff_le_of_poly_lem_2 (p : Polynomial Ω) (k : ℕ) : b (p.coeff k) ≤ mvpolyPolySuppDef_90 b p := by
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [notMem_support_iff.mp hk, map_zero]
    exact zero_le

private lemma poly_coeff_iff_lem (p : Polynomial Ω) (s : ℝ≥0) : mvpolyPolySuppDef_90 b p ≤ s ↔ ∀ k, b (p.coeff k) ≤ s :=
  ⟨fun h k => (supp_coeff_le_of_poly_lem_2 b p k).trans h, fun h => Finset.sup_le fun k _ => h k⟩

private lemma supp_coeff_exists_of_poly_lem_2 (p : Polynomial Ω) : ∃ k, mvpolyPolySuppDef_90 b p = b (p.coeff k) := by
  rcases p.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, ?_⟩
    simp [mvpolyPolySuppDef_90, support_eq_empty.mp h]
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ h (fun k => b (p.coeff k))
    exact ⟨k, hk⟩

private lemma poly_coeff_iff_lem_2 (p : Polynomial Ω) : mvpolyPolySuppDef_90 b p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext k
    rw [coeff_zero]
    exact b.zero_iff.mp (le_antisymm ((poly_coeff_iff_lem b p 0).mp h.le k) (zero_le))
  · rintro rfl
    simp [mvpolyPolySuppDef_90]

private lemma coeff_le_of_poly_lem_8 (p q : Polynomial Ω) : mvpolyPolySuppDef_90 b (p + q) ≤ max (mvpolyPolySuppDef_90 b p) (mvpolyPolySuppDef_90 b q) :=
  (poly_coeff_iff_lem b _ _).mpr fun k => by
    rw [coeff_add]
    exact (b.map_add _ _).trans (max_le_max (supp_coeff_le_of_poly_lem_2 b p k) (supp_coeff_le_of_poly_lem_2 b q k))

private lemma supp_eq_zero_lem_16 (c : Ω) : mvpolyPolySuppDef_90 b (C c) = b c := by
  by_cases hc : c = 0
  · simp [mvpolyPolySuppDef_90, hc]
  · simp [mvpolyPolySuppDef_90, support_C hc]

private lemma poly_coeff_eq_lem_12 (c : Ω) : mvpolyPolySuppDef_90 b (X - C c) = max 1 (b c) := by
  have h0 : (X - C c : Polynomial Ω).coeff 0 = -c := by simp
  have h1 : (X - C c : Polynomial Ω).coeff 1 = 1 := by simp
  apply le_antisymm
  · refine (poly_coeff_iff_lem b _ _).mpr fun k => ?_
    rcases k with _ | _ | k
    · rw [h0, Valuation.map_neg]
      exact le_max_right _ _
    · rw [h1, map_one]
      exact le_max_left _ _
    · have : (X - C c : Polynomial Ω).coeff (k + 2) = 0 := by simp [coeff_X]
      rw [this, map_zero]
      exact zero_le
  · refine max_le ?_ ?_
    · have h := supp_coeff_le_of_poly_lem_2 b (X - C c) 1
      rwa [h1, map_one] at h
    · have h := supp_coeff_le_of_poly_lem_2 b (X - C c) 0
      rwa [h0, Valuation.map_neg] at h

private lemma coeff_le_of_poly_lem_14 (p : Polynomial Ω) (c : Ω) (hc : b c ≤ 1) : b (p.eval c) ≤ mvpolyPolySuppDef_90 b p := by
  rw [eval_eq_sum_range]
  refine b.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow]
  calc b (p.coeff k) * b c ^ k ≤ mvpolyPolySuppDef_90 b p * 1 :=
        mul_le_mul' (supp_coeff_le_of_poly_lem_2 b p k) (pow_le_one₀ (zero_le) hc)
    _ = mvpolyPolySuppDef_90 b p := mul_one _

private lemma poly_coeff_exists_lem_4 (p q : Polynomial Ω) : mvpolyPolySuppDef_90 b (p * q) ≤ mvpolyPolySuppDef_90 b p * mvpolyPolySuppDef_90 b q :=
  (poly_coeff_iff_lem b _ _).mpr fun n => by
    rw [coeff_mul]
    refine b.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul' (supp_coeff_le_of_poly_lem_2 b p _) (supp_coeff_le_of_poly_lem_2 b q _)

private lemma coeff_exists_of_poly_lem (p : Polynomial Ω) :
    ∃ i, b (p.coeff i) = mvpolyPolySuppDef_90 b p ∧ ∀ k < i, b (p.coeff k) < mvpolyPolySuppDef_90 b p := by
  have h : ∃ i, b (p.coeff i) = mvpolyPolySuppDef_90 b p := (supp_coeff_exists_of_poly_lem_2 b p).imp fun _ h => h.symm
  exact ⟨Nat.find h, Nat.find_spec h,
    fun k hk => lt_of_le_of_ne (supp_coeff_le_of_poly_lem_2 b p k) (Nat.find_min h hk)⟩

private lemma abs_lt_of_poly_lem (p q : Polynomial Ω) : mvpolyPolySuppDef_90 b (p * q) = mvpolyPolySuppDef_90 b p * mvpolyPolySuppDef_90 b q := by
  refine le_antisymm (poly_coeff_exists_lem_4 b p q) ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp [mvpolyPolySuppDef_90]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [mvpolyPolySuppDef_90]
  have hp' : 0 < mvpolyPolySuppDef_90 b p := pos_iff_ne_zero.mpr fun h => hp ((poly_coeff_iff_lem_2 b p).mp h)
  have hq' : 0 < mvpolyPolySuppDef_90 b q := pos_iff_ne_zero.mpr fun h => hq ((poly_coeff_iff_lem_2 b q).mp h)
  obtain ⟨i, hi, hi'⟩ := coeff_exists_of_poly_lem b p
  obtain ⟨j, hj, hj'⟩ := coeff_exists_of_poly_lem b q
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  have h_prod_mem_hyp_4 : b (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), p.coeff x.1 * q.coeff x.2) <
      mvpolyPolySuppDef_90 b p * mvpolyPolySuppDef_90 b q := by
    refine b.map_sum_lt (mul_pos hp' hq').ne' fun x hx => ?_
    obtain ⟨coeff_ne_zero_of_val_lem, hx⟩ := Finset.mem_erase.mp hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    rcases lt_or_ge x.1 i with h | h
    · calc b (p.coeff x.1) * b (q.coeff x.2) ≤ b (p.coeff x.1) * mvpolyPolySuppDef_90 b q :=
            mul_le_mul_of_nonneg_left (supp_coeff_le_of_poly_lem_2 b q _) zero_le
        _ < mvpolyPolySuppDef_90 b p * mvpolyPolySuppDef_90 b q := mul_lt_mul_of_pos_right (hi' _ h) hq'
    · have h2 : x.2 < j := by
        rcases h.lt_or_eq with h | h
        · omega
        · exact absurd (Prod.ext h.symm (by simp; omega)) coeff_ne_zero_of_val_lem
      calc b (p.coeff x.1) * b (q.coeff x.2) ≤ mvpolyPolySuppDef_90 b p * b (q.coeff x.2) :=
            mul_le_mul_of_nonneg_right (supp_coeff_le_of_poly_lem_2 b p _) zero_le
        _ < mvpolyPolySuppDef_90 b p * mvpolyPolySuppDef_90 b q := mul_lt_mul_of_pos_left (hj' _ h2) hp'
  have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i + j))
    (fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2) hmem
  calc mvpolyPolySuppDef_90 b p * mvpolyPolySuppDef_90 b q = b (p.coeff i * q.coeff j) := by rw [map_mul, hi, hj]
    _ = b ((p * q).coeff (i + j)) := by
        rw [coeff_mul, ← hsplit]
        exact (Valuation.map_add_eq_of_lt_left b (by rwa [map_mul,  hi, hj])).symm
    _ ≤ mvpolyPolySuppDef_90 b (p * q) := supp_coeff_le_of_poly_lem_2 b _ _

end Norm

section Red

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0)

private lemma artin_galois_eq_zero_lem_232 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (core_arithmetic_eq_lem_15176.const l hl).le

private lemma artin_galois_eq_zero_lem_608 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (l : L) (h : b (algebraMap L Ω l) < 1) :
    l = 0 := by
  by_contra hl
  exact h.ne (core_arithmetic_eq_lem_15176.const l hl)

private lemma artin_galois_le_lem_2568 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) {x : Ω} {l : L}
    (h : b (x - algebraMap L Ω l) < 1) : b x ≤ 1 := by
  have e : x = (x - algebraMap L Ω l) + algebraMap L Ω l := by ring
  rw [e]
  exact (b.map_add _ _).trans (max_le h.le (artin_galois_eq_zero_lem_232 b core_arithmetic_eq_lem_15176 l))

private lemma artin_galois_lt_lem_376 {x y : Ω} {l m : L} (h : b (x - algebraMap L Ω l) < 1)
    (h' : b (y - algebraMap L Ω m) < 1) : b (x + y - algebraMap L Ω (l + m)) < 1 := by
  have e : x + y - algebraMap L Ω (l + m) = (x - algebraMap L Ω l) + (y - algebraMap L Ω m) := by
    rw [map_add]; ring
  rw [e]
  exact (b.map_add _ _).trans_lt (max_lt h h')

private lemma artin_galois_lt_lem_598 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) {x y : Ω} {l m : L}
    (h : b (x - algebraMap L Ω l) < 1) (h' : b (y - algebraMap L Ω m) < 1) :
    b (x * y - algebraMap L Ω (l * m)) < 1 := by
  have e : x * y - algebraMap L Ω (l * m) =
      (x - algebraMap L Ω l) * y + algebraMap L Ω l * (y - algebraMap L Ω m) := by
    rw [map_mul]; ring
  rw [e]
  refine (b.map_add _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_of_le_one_right zero_le (artin_galois_le_lem_2568 b core_arithmetic_eq_lem_15176 h')).trans_lt h
  · exact (mul_le_of_le_one_left zero_le (artin_galois_eq_zero_lem_232 b core_arithmetic_eq_lem_15176 l)).trans_lt h'

variable (L) in
private def polyDef_28 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) : Subring (Polynomial Ω × Polynomial L) where
  carrier := {x | IsPrimeExistsPred196 b x.1 x.2}
  mul_mem' {x y} hx hy k := by
    have hx : IsPrimeExistsPred196 b x.1 x.2 := hx
    have hy : IsPrimeExistsPred196 b y.1 y.2 := hy
    show b ((x.1 * y.1).coeff k - algebraMap L Ω ((x.2 * y.2).coeff k)) < 1
    rw [coeff_mul, coeff_mul, map_sum, ← Finset.sum_sub_distrib]
    exact b.map_sum_lt one_ne_zero fun z _ => artin_galois_lt_lem_598 b core_arithmetic_eq_lem_15176 (hx z.1) (hy z.2)
  one_mem' k := by
    show b ((1 : Polynomial Ω).coeff k - algebraMap L Ω ((1 : Polynomial L).coeff k)) < 1
    rw [coeff_one, coeff_one]
    split_ifs <;> simp
  add_mem' {x y} hx hy k := by
    have hx : IsPrimeExistsPred196 b x.1 x.2 := hx
    have hy : IsPrimeExistsPred196 b y.1 y.2 := hy
    show b ((x.1 + y.1).coeff k - algebraMap L Ω ((x.2 + y.2).coeff k)) < 1
    rw [coeff_add, coeff_add]
    exact artin_galois_lt_lem_376 b (hx k) (hy k)
  zero_mem' k := by
    show b ((0 : Polynomial Ω).coeff k - algebraMap L Ω ((0 : Polynomial L).coeff k)) < 1
    simp
  neg_mem' {x} hx k := by
    have hx : IsPrimeExistsPred196 b x.1 x.2 := hx
    show b ((-x.1).coeff k - algebraMap L Ω ((-x.2).coeff k)) < 1
    rw [coeff_neg, coeff_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact hx k

private lemma poly_prop_lem_18 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (p : Polynomial Ω) (hp : mvpolyPolySuppDef_90 b p ≤ 1) :
    ∃ p' : Polynomial L, IsPrimeExistsPred196 b p p' := by
  have hc : ∀ k, ∃ l : L, b (p.coeff k - algebraMap L Ω l) < 1 :=
    fun k => core_arithmetic_eq_lem_15176.residue _ ((supp_coeff_le_of_poly_lem_2 b p k).trans hp)
  choose f hf using hc
  refine ⟨∑ k ∈ p.support, monomial k (f k), fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hk
  · exact hf k
  · rw [notMem_support_iff.mp hk]
    simp

private lemma artin_galois_eq_of_poly_lem_18 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (p : Polynomial Ω) (p' p'' : Polynomial L) (h' : IsPrimeExistsPred196 b p p')
    (h'' : IsPrimeExistsPred196 b p p'') : p' = p'' := by
  ext k
  have hlt : b (algebraMap L Ω (p'.coeff k - p''.coeff k)) < 1 := by
    have e : algebraMap L Ω (p'.coeff k - p''.coeff k) =
        (p.coeff k - algebraMap L Ω (p''.coeff k)) - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      rw [map_sub]; ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt (h'' k) (h' k))
  exact sub_eq_zero.mp (artin_galois_eq_zero_lem_608 b core_arithmetic_eq_lem_15176 _ hlt)

private lemma artin_galois_iff_of_poly_lem (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (p : Polynomial Ω) (p' : Polynomial L) (h : IsPrimeExistsPred196 b p p') :
    mvpolyPolySuppDef_90 b p ≤ 1 ∧ (p' = 0 ↔ mvpolyPolySuppDef_90 b p < 1) := by
  refine ⟨(poly_coeff_iff_lem b p 1).mpr fun k => artin_galois_le_lem_2568 b core_arithmetic_eq_lem_15176 (h k), ?_, ?_⟩
  · rintro rfl
    obtain ⟨k, hk⟩ := supp_coeff_exists_of_poly_lem_2 b p
    rw [hk]
    simpa using h k
  · intro hlt
    ext k
    rw [coeff_zero]
    refine artin_galois_eq_zero_lem_608 b core_arithmetic_eq_lem_15176 _ ?_
    have e : algebraMap L Ω (p'.coeff k) = p.coeff k - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt ((supp_coeff_le_of_poly_lem_2 b p k).trans_lt hlt) (h k))

private lemma poly_eq_lem_230 (p' : Polynomial L) : IsPrimeExistsPred196 b (p'.map (algebraMap L Ω)) p' :=
  fun k => by simp

private lemma artin_galois_prop_of_poly_lem (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : IsPrimeExistsPred196 b p p')
    (hq : IsPrimeExistsPred196 b q q') : IsPrimeExistsPred196 b (p + q) (p' + q') :=
  (polyDef_28 L b core_arithmetic_eq_lem_15176).add_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma artin_galois_prop_of_poly_lem_2 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : IsPrimeExistsPred196 b p p')
    (hq : IsPrimeExistsPred196 b q q') : IsPrimeExistsPred196 b (p * q) (p' * q') :=
  (polyDef_28 L b core_arithmetic_eq_lem_15176).mul_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma det_prop_of_poly_matrix_lem (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω))
    (m' : Matrix (Fin d) (Fin d) (Polynomial L)) (h : ∀ i j, IsPrimeExistsPred196 b (m i j) (m' i j)) :
    IsPrimeExistsPred196 b m.det m'.det := by
  let S := polyDef_28 L b core_arithmetic_eq_lem_15176
  let M : Matrix (Fin d) (Fin d) S := fun i j => ⟨(m i j, m' i j), h i j⟩
  have h1 : ((RingHom.fst _ _).comp S.subtype).mapMatrix M = m := by
    ext i j
    rfl
  have h2 : ((RingHom.snd _ _).comp S.subtype).mapMatrix M = m' := by
    ext i j
    rfl
  have e1 := RingHom.map_det ((RingHom.fst _ _).comp S.subtype) M
  have e2 := RingHom.map_det ((RingHom.snd _ _).comp S.subtype) M
  rw [h1] at e1
  rw [h2] at e2
  rw [← e1, ← e2]
  exact M.det.2

private lemma artin_galois_exists_lem_404 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (c c' : Ω) (h : b c < b c') :
    ∃ e, b c < b e ∧ b e < b c' := by
  have hc' : c' ≠ 0 := fun h0 => by simp [h0] at h
  have h_lt_hyp_2214 : 0 < b c' := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc')
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨s, hs0, hs1⟩ := core_arithmetic_eq_lem_15176.small
    refine ⟨c' * s, ?_, ?_⟩
    · rw [map_zero, map_mul]
      exact mul_pos h_lt_hyp_2214 (pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hs0))
    · rw [map_mul]
      exact mul_lt_of_lt_one_right h_lt_hyp_2214 hs1
  · have := core_arithmetic_eq_lem_15176.closed
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (c * c') (n := 2) (by norm_num)
    have hb : b e ^ 2 = b c * b c' := by rw [← map_pow, he, map_mul]
    have hcp : 0 < b c := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc)
    refine ⟨e, ?_, ?_⟩
    · have hsq : b c ^ 2 < b e ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_left h hcp
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq
    · have hsq : b e ^ 2 < b c' ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_right h h_lt_hyp_2214
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq

private lemma artin_galois_exists_lem_766 (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (s : ℝ≥0) (hs : 0 < s) : ∃ c, c ≠ 0 ∧ b c < s := by
  obtain ⟨t, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284⟩ := core_arithmetic_eq_lem_15176.small
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs core_arithmetic_eq_lem_1284
  exact ⟨t ^ n, pow_ne_zero _ matrix_linear_exists_lem_1318, by rwa [map_pow]⟩

end Red

theorem coeff_eq_lem_680 : IsArtinGaloisEqPred164 := by
  unfold IsArtinGaloisEqPred164 ArtinGaloisStruct524
  intro L Ω _ _ _ b core_arithmetic_eq_lem_15176
  exact
    { coeff := supp_coeff_le_of_poly_lem_2 b
      core_arithmetic_le_of_exp_norm_lem := supp_coeff_exists_of_poly_lem_2 b
      zero := poly_coeff_iff_lem_2 b
      add := coeff_le_of_poly_lem_8 b
      mul := abs_lt_of_poly_lem b
      const := supp_eq_zero_lem_16 b
      lin := poly_coeff_eq_lem_12 b
      eval := coeff_le_of_poly_lem_14 b
      red := poly_prop_lem_18 b core_arithmetic_eq_lem_15176
      uniq := artin_galois_eq_of_poly_lem_18 b core_arithmetic_eq_lem_15176
      size := artin_galois_iff_of_poly_lem b core_arithmetic_eq_lem_15176
      lift := poly_eq_lem_230 b
      zmod_le_lem_42 := artin_galois_prop_of_poly_lem b core_arithmetic_eq_lem_15176
      zmod_le_lem_74 := artin_galois_prop_of_poly_lem_2 b core_arithmetic_eq_lem_15176
      det_zmod_eq_lem := det_prop_of_poly_matrix_lem b core_arithmetic_eq_lem_15176
      between := artin_galois_exists_lem_404 b core_arithmetic_eq_lem_15176
      polynomial_rings_exists_lem_300 := artin_galois_exists_lem_766 b core_arithmetic_eq_lem_15176 }

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
