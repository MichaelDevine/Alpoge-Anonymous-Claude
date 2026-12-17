import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Norm

variable {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0)

private lemma coeff_le_of_poly_lem_15 (p : Polynomial Ω) (k : ℕ) : b (p.coeff k) ≤ aux_sym_10007 b p := by
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [notMem_support_iff.mp hk, map_zero]
    exact zero_le

private lemma coeff_iff_of_poly_nnreal_lem (p : Polynomial Ω) (s : ℝ≥0) : aux_sym_10007 b p ≤ s ↔ ∀ k, b (p.coeff k) ≤ s :=
  ⟨fun h k => (coeff_le_of_poly_lem_15 b p k).trans h, fun h => Finset.sup_le fun k _ => h k⟩

private lemma coeff_eq_of_poly_lem_68 (p : Polynomial Ω) : ∃ k, aux_sym_10007 b p = b (p.coeff k) := by
  rcases p.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, ?_⟩
    simp [aux_sym_10007, support_eq_empty.mp h]
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ h (fun k => b (p.coeff k))
    exact ⟨k, hk⟩

private lemma iff_of_poly_lem_21 (p : Polynomial Ω) : aux_sym_10007 b p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext k
    rw [coeff_zero]
    exact b.zero_iff.mp (le_antisymm ((coeff_iff_of_poly_nnreal_lem b p 0).mp h.le k) (zero_le))
  · rintro rfl
    simp [aux_sym_10007]

private lemma le_of_poly_lem_56 (p q : Polynomial Ω) : aux_sym_10007 b (p + q) ≤ max (aux_sym_10007 b p) (aux_sym_10007 b q) :=
  (coeff_iff_of_poly_nnreal_lem b _ _).mpr fun k => by
    rw [coeff_add]
    exact (b.map_add _ _).trans (max_le_max (coeff_le_of_poly_lem_15 b p k) (coeff_le_of_poly_lem_15 b q k))

private lemma aux_eq_lem_13538 (c : Ω) : aux_sym_10007 b (C c) = b c := by
  by_cases hc : c = 0
  · simp [aux_sym_10007, hc]
  · simp [aux_sym_10007, support_C hc]

private lemma aux_eq_lem_3717 (c : Ω) : aux_sym_10007 b (X - C c) = max 1 (b c) := by
  have h0 : (X - C c : Polynomial Ω).coeff 0 = -c := by simp
  have h1 : (X - C c : Polynomial Ω).coeff 1 = 1 := by simp
  apply le_antisymm
  · refine (coeff_iff_of_poly_nnreal_lem b _ _).mpr fun k => ?_
    rcases k with _ | _ | k
    · rw [h0, Valuation.map_neg]
      exact le_max_right _ _
    · rw [h1, map_one]
      exact le_max_left _ _
    · have : (X - C c : Polynomial Ω).coeff (k + 2) = 0 := by simp [coeff_X]
      rw [this, map_zero]
      exact zero_le
  · refine max_le ?_ ?_
    · have h := coeff_le_of_poly_lem_15 b (X - C c) 1
      rwa [h1, map_one] at h
    · have h := coeff_le_of_poly_lem_15 b (X - C c) 0
      rwa [h0, Valuation.map_neg] at h

private lemma eval_le_of_poly_lem_11 (p : Polynomial Ω) (c : Ω) (hc : b c ≤ 1) : b (p.eval c) ≤ aux_sym_10007 b p := by
  rw [eval_eq_sum_range]
  refine b.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow]
  calc b (p.coeff k) * b c ^ k ≤ aux_sym_10007 b p * 1 :=
        mul_le_mul' (coeff_le_of_poly_lem_15 b p k) (pow_le_one₀ (zero_le) hc)
    _ = aux_sym_10007 b p := mul_one _

private lemma le_of_poly_lem_20 (p q : Polynomial Ω) : aux_sym_10007 b (p * q) ≤ aux_sym_10007 b p * aux_sym_10007 b q :=
  (coeff_iff_of_poly_nnreal_lem b _ _).mpr fun n => by
    rw [coeff_mul]
    refine b.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul' (coeff_le_of_poly_lem_15 b p _) (coeff_le_of_poly_lem_15 b q _)

private lemma coeff_lt_of_poly_lem_2 (p : Polynomial Ω) :
    ∃ i, b (p.coeff i) = aux_sym_10007 b p ∧ ∀ k < i, b (p.coeff k) < aux_sym_10007 b p := by
  have h : ∃ i, b (p.coeff i) = aux_sym_10007 b p := (coeff_eq_of_poly_lem_68 b p).imp fun _ h => h.symm
  exact ⟨Nat.find h, Nat.find_spec h,
    fun k hk => lt_of_le_of_ne (coeff_le_of_poly_lem_15 b p k) (Nat.find_min h hk)⟩

private lemma eq_of_poly_lem_6 (p q : Polynomial Ω) : aux_sym_10007 b (p * q) = aux_sym_10007 b p * aux_sym_10007 b q := by
  refine le_antisymm (le_of_poly_lem_20 b p q) ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp [aux_sym_10007]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [aux_sym_10007]
  have hp' : 0 < aux_sym_10007 b p := pos_iff_ne_zero.mpr fun h => hp ((iff_of_poly_lem_21 b p).mp h)
  have hq' : 0 < aux_sym_10007 b q := pos_iff_ne_zero.mpr fun h => hq ((iff_of_poly_lem_21 b q).mp h)
  obtain ⟨i, hi, hi'⟩ := coeff_lt_of_poly_lem_2 b p
  obtain ⟨j, hj, hj'⟩ := coeff_lt_of_poly_lem_2 b q
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  have h_step_12352 : b (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), p.coeff x.1 * q.coeff x.2) <
      aux_sym_10007 b p * aux_sym_10007 b q := by
    refine b.map_sum_lt (mul_pos hp' hq').ne' fun x hx => ?_
    obtain ⟨aux_sym_8036, hx⟩ := Finset.mem_erase.mp hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    rcases lt_or_ge x.1 i with h | h
    · calc b (p.coeff x.1) * b (q.coeff x.2) ≤ b (p.coeff x.1) * aux_sym_10007 b q :=
            mul_le_mul_of_nonneg_left (coeff_le_of_poly_lem_15 b q _) zero_le
        _ < aux_sym_10007 b p * aux_sym_10007 b q := mul_lt_mul_of_pos_right (hi' _ h) hq'
    · have h2 : x.2 < j := by
        rcases h.lt_or_eq with h | h
        · omega
        · exact absurd (Prod.ext h.symm (by simp; omega)) aux_sym_8036
      calc b (p.coeff x.1) * b (q.coeff x.2) ≤ aux_sym_10007 b p * b (q.coeff x.2) :=
            mul_le_mul_of_nonneg_right (coeff_le_of_poly_lem_15 b p _) zero_le
        _ < aux_sym_10007 b p * aux_sym_10007 b q := mul_lt_mul_of_pos_left (hj' _ h2) hp'
  have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i + j))
    (fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2) hmem
  calc aux_sym_10007 b p * aux_sym_10007 b q = b (p.coeff i * q.coeff j) := by rw [map_mul, hi, hj]
    _ = b ((p * q).coeff (i + j)) := by
        rw [coeff_mul, ← hsplit]
        exact (Valuation.map_add_eq_of_lt_left b (by rwa [map_mul,  hi, hj])).symm
    _ ≤ aux_sym_10007 b (p * q) := coeff_le_of_poly_lem_15 b _ _

end Norm

section Red

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0)

private lemma alg_hom_le_lem_13 (aux_sym_6589 : AuxNs2722 L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (aux_sym_6589.const l hl).le

private lemma eq_zero_of_alg_hom_lem_33 (aux_sym_6589 : AuxNs2722 L b) (l : L) (h : b (algebraMap L Ω l) < 1) :
    l = 0 := by
  by_contra hl
  exact h.ne (aux_sym_6589.const l hl)

private lemma le_of_alg_hom_lem_71 (aux_sym_6589 : AuxNs2722 L b) {x : Ω} {l : L}
    (h : b (x - algebraMap L Ω l) < 1) : b x ≤ 1 := by
  have e : x = (x - algebraMap L Ω l) + algebraMap L Ω l := by ring
  rw [e]
  exact (b.map_add _ _).trans (max_le h.le (alg_hom_le_lem_13 b aux_sym_6589 l))

private lemma alg_hom_lt_lem_7 {x y : Ω} {l m : L} (h : b (x - algebraMap L Ω l) < 1)
    (h' : b (y - algebraMap L Ω m) < 1) : b (x + y - algebraMap L Ω (l + m)) < 1 := by
  have e : x + y - algebraMap L Ω (l + m) = (x - algebraMap L Ω l) + (y - algebraMap L Ω m) := by
    rw [map_add]; ring
  rw [e]
  exact (b.map_add _ _).trans_lt (max_lt h h')

private lemma alg_hom_lt_lem_14 (aux_sym_6589 : AuxNs2722 L b) {x y : Ω} {l m : L}
    (h : b (x - algebraMap L Ω l) < 1) (h' : b (y - algebraMap L Ω m) < 1) :
    b (x * y - algebraMap L Ω (l * m)) < 1 := by
  have e : x * y - algebraMap L Ω (l * m) =
      (x - algebraMap L Ω l) * y + algebraMap L Ω l * (y - algebraMap L Ω m) := by
    rw [map_mul]; ring
  rw [e]
  refine (b.map_add _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_of_le_one_right zero_le (le_of_alg_hom_lem_71 b aux_sym_6589 h')).trans_lt h
  · exact (mul_le_of_le_one_left zero_le (alg_hom_le_lem_13 b aux_sym_6589 l)).trans_lt h'

variable (L) in
private def valuationPolyAlgHomDef_2 (aux_sym_6589 : AuxNs2722 L b) : Subring (Polynomial Ω × Polynomial L) where
  carrier := {x | aux_decl_898 b x.1 x.2}
  mul_mem' {x y} hx hy k := by
    have hx : aux_decl_898 b x.1 x.2 := hx
    have hy : aux_decl_898 b y.1 y.2 := hy
    show b ((x.1 * y.1).coeff k - algebraMap L Ω ((x.2 * y.2).coeff k)) < 1
    rw [coeff_mul, coeff_mul, map_sum, ← Finset.sum_sub_distrib]
    exact b.map_sum_lt one_ne_zero fun z _ => alg_hom_lt_lem_14 b aux_sym_6589 (hx z.1) (hy z.2)
  one_mem' k := by
    show b ((1 : Polynomial Ω).coeff k - algebraMap L Ω ((1 : Polynomial L).coeff k)) < 1
    rw [coeff_one, coeff_one]
    split_ifs <;> simp
  add_mem' {x y} hx hy k := by
    have hx : aux_decl_898 b x.1 x.2 := hx
    have hy : aux_decl_898 b y.1 y.2 := hy
    show b ((x.1 + y.1).coeff k - algebraMap L Ω ((x.2 + y.2).coeff k)) < 1
    rw [coeff_add, coeff_add]
    exact alg_hom_lt_lem_7 b (hx k) (hy k)
  zero_mem' k := by
    show b ((0 : Polynomial Ω).coeff k - algebraMap L Ω ((0 : Polynomial L).coeff k)) < 1
    simp
  neg_mem' {x} hx k := by
    have hx : aux_decl_898 b x.1 x.2 := hx
    show b ((-x.1).coeff k - algebraMap L Ω ((-x.2).coeff k)) < 1
    rw [coeff_neg, coeff_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact hx k

private lemma poly_exists_lem_8 (aux_sym_6589 : AuxNs2722 L b) (p : Polynomial Ω) (hp : aux_sym_10007 b p ≤ 1) :
    ∃ p' : Polynomial L, aux_decl_898 b p p' := by
  have hc : ∀ k, ∃ l : L, b (p.coeff k - algebraMap L Ω l) < 1 :=
    fun k => aux_sym_6589.residue _ ((coeff_le_of_poly_lem_15 b p k).trans hp)
  choose f hf using hc
  refine ⟨∑ k ∈ p.support, monomial k (f k), fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hk
  · exact hf k
  · rw [notMem_support_iff.mp hk]
    simp

private lemma eq_of_poly_lem_246 (aux_sym_6589 : AuxNs2722 L b) (p : Polynomial Ω) (p' p'' : Polynomial L) (h' : aux_decl_898 b p p')
    (h'' : aux_decl_898 b p p'') : p' = p'' := by
  ext k
  have hlt : b (algebraMap L Ω (p'.coeff k - p''.coeff k)) < 1 := by
    have e : algebraMap L Ω (p'.coeff k - p''.coeff k) =
        (p.coeff k - algebraMap L Ω (p''.coeff k)) - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      rw [map_sub]; ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt (h'' k) (h' k))
  exact sub_eq_zero.mp (eq_zero_of_alg_hom_lem_33 b aux_sym_6589 _ hlt)

private lemma iff_of_poly_lem_3 (aux_sym_6589 : AuxNs2722 L b) (p : Polynomial Ω) (p' : Polynomial L) (h : aux_decl_898 b p p') :
    aux_sym_10007 b p ≤ 1 ∧ (p' = 0 ↔ aux_sym_10007 b p < 1) := by
  refine ⟨(coeff_iff_of_poly_nnreal_lem b p 1).mpr fun k => le_of_alg_hom_lem_71 b aux_sym_6589 (h k), ?_, ?_⟩
  · rintro rfl
    obtain ⟨k, hk⟩ := coeff_eq_of_poly_lem_68 b p
    rw [hk]
    simpa using h k
  · intro hlt
    ext k
    rw [coeff_zero]
    refine eq_zero_of_alg_hom_lem_33 b aux_sym_6589 _ ?_
    have e : algebraMap L Ω (p'.coeff k) = p.coeff k - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt ((coeff_le_of_poly_lem_15 b p k).trans_lt hlt) (h k))

private lemma alg_hom_of_poly_lem_6 (p' : Polynomial L) : aux_decl_898 b (p'.map (algebraMap L Ω)) p' :=
  fun k => by simp

private lemma of_poly_lem_28 (aux_sym_6589 : AuxNs2722 L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : aux_decl_898 b p p')
    (hq : aux_decl_898 b q q') : aux_decl_898 b (p + q) (p' + q') :=
  (valuationPolyAlgHomDef_2 L b aux_sym_6589).add_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma of_poly_lem_218 (aux_sym_6589 : AuxNs2722 L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : aux_decl_898 b p p')
    (hq : aux_decl_898 b q q') : aux_decl_898 b (p * q) (p' * q') :=
  (valuationPolyAlgHomDef_2 L b aux_sym_6589).mul_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma det_of_poly_matrix_lem (aux_sym_6589 : AuxNs2722 L b) (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω))
    (m' : Matrix (Fin d) (Fin d) (Polynomial L)) (h : ∀ i j, aux_decl_898 b (m i j) (m' i j)) :
    aux_decl_898 b m.det m'.det := by
  let S := valuationPolyAlgHomDef_2 L b aux_sym_6589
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

private lemma aux_lt_lem_565 (aux_sym_6589 : AuxNs2722 L b) (c c' : Ω) (h : b c < b c') :
    ∃ e, b c < b e ∧ b e < b c' := by
  have hc' : c' ≠ 0 := fun h0 => by simp [h0] at h
  have h_step_54105 : 0 < b c' := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc')
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨s, hs0, hs1⟩ := aux_sym_6589.small
    refine ⟨c' * s, ?_, ?_⟩
    · rw [map_zero, map_mul]
      exact mul_pos h_step_54105 (pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hs0))
    · rw [map_mul]
      exact mul_lt_of_lt_one_right h_step_54105 hs1
  · have := aux_sym_6589.closed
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
        exact mul_lt_mul_of_pos_right h h_step_54105
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq

private lemma ne_zero_of_nnreal_lem_5 (aux_sym_6589 : AuxNs2722 L b) (s : ℝ≥0) (hs : 0 < s) : ∃ c, c ≠ 0 ∧ b c < s := by
  obtain ⟨t, aux_sym_9449, aux_sym_799⟩ := aux_sym_6589.small
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs aux_sym_799
  exact ⟨t ^ n, pow_ne_zero _ aux_sym_9449, by rwa [map_pow]⟩

end Red

theorem aux_lem_22347 : auxDef_1312 := by
  unfold auxDef_1312 valuationNnrealDef_22
  intro L Ω _ _ _ b aux_sym_6589
  exact
    { coeff := coeff_le_of_poly_lem_15 b
      aux_sym_6565 := coeff_eq_of_poly_lem_68 b
      zero := iff_of_poly_lem_21 b
      add := le_of_poly_lem_56 b
      mul := eq_of_poly_lem_6 b
      const := aux_eq_lem_13538 b
      lin := aux_eq_lem_3717 b
      eval := eval_le_of_poly_lem_11 b
      red := poly_exists_lem_8 b aux_sym_6589
      uniq := eq_of_poly_lem_246 b aux_sym_6589
      size := iff_of_poly_lem_3 b aux_sym_6589
      lift := alg_hom_of_poly_lem_6 b
      aux_sym_3771 := of_poly_lem_28 b aux_sym_6589
      aux_sym_6601 := of_poly_lem_218 b aux_sym_6589
      aux_sym_615 := det_of_poly_matrix_lem b aux_sym_6589
      between := aux_lt_lem_565 b aux_sym_6589
      aux_sym_4140 := ne_zero_of_nnreal_lem_5 b aux_sym_6589 }

end aux_sym_5167.AuxNs6291.AuxNs6813
