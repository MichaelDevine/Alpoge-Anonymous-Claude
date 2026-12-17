import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs3

open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 Complex

private lemma eq_of_complex_prod_lem_3 {d : ℕ} {u v : Fin d → ℂ}
    (h : ∏ i, (X - C (u i)) = ∏ i, (X - C (v i))) (p : Fin d) : ∃ i, u p = v i := by
  have h1 : (∏ i, (X - C (v i))).eval (u p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

private lemma aux_le_lem_45 {d : ℕ} (R : AuxNs141 d) (b : AuxNs46 d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re :=
  (Prod.Lex.toLex_le_toLex'.1 ((R.sorted b).monotone h)).1

private lemma list_le_lem_4 {d : ℕ} : ∀ (L : List (Fin d)) (p : Fin d), L.Pairwise (· < ·) →
    p ∈ L → L.filter (fun q => decide (q ≤ p)) = L.filter (fun q => decide (q < p)) ++ [p]
  | [], p, _, hp => by simp at hp
  | a :: L, p, hL, hp => by
    rw [List.pairwise_cons] at hL
    rcases lt_trichotomy a p with h | h | h
    · have hp' : p ∈ L := by
        rcases List.mem_cons.1 hp with h' | h'
        · exact absurd h' (ne_of_gt h)
        · exact h'
      simp [h.le, h, list_le_lem_4 L p hL.2 hp']
    · subst h
      have h1 : L.filter (fun q => decide (q ≤ a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using hL.1 q hq
      have h2 : L.filter (fun q => decide (q < a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using (hL.1 q hq).le
      simp [h1, h2]
    · exfalso
      rcases List.mem_cons.1 hp with h' | h'
      · exact (ne_of_gt h) h'.symm
      · exact lt_asymm (hL.1 p h') h

private lemma finset_le_lem_24 {d : ℕ} (p : Fin d) :
    aux_sym_160 (Finset.univ.filter (· ≤ p)) = aux_sym_160 (Finset.univ.filter (· < p)) * gen p := by
  unfold aux_sym_160 aux_sym_133
  have e1 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· ≤ p))) =
      (List.finRange d).filter (fun q => decide (q ≤ p)) := by
    apply List.filter_congr; intro q _; simp
  have e2 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· < p))) =
      (List.finRange d).filter (fun q => decide (q < p)) := by
    apply List.filter_congr; intro q _; simp
  rw [e1, e2, list_le_lem_4 _ p (List.pairwise_lt_finRange d) (List.mem_finRange p)]
  simp

theorem eq_of_complex_continuous_lem_14 (hC : AuxNs4590) {d : ℕ} (R : AuxNs141 d) (x : ℝ → AuxNs46 d)
    (Z : ℝ → Fin d → ℂ) (c : Fin d → ℂ) (ρ : Fin d → ℝ) (g : MulAut (Order.aux_sym_348 d)) (hx : Continuous x)
    (aux_sym_5944 : ∀ θ, aux_decl_332 (x θ).1 = ∏ i, (X - C (Z θ i))) (hρ : ∀ θ i, ‖Z θ i - c i‖ ≤ ρ i)
    (hsep : ∀ i j, i ≠ j → (c i).re + ρ i < (c j).re - ρ j ∨ (c j).re + ρ j < (c i).re - ρ i)
    (hg : aux_sym_8435 R.K x g) : g = 1 := by
  have aux_sym_7472 : ∀ θ p, ∃ i, R.y (x θ) p = Z θ i := fun θ p =>
    eq_of_complex_prod_lem_3 ((R.prod (x θ)).symm.trans (aux_sym_5944 θ)) p
  have h_step_13266 : ∀ θ k, (c k).re - ρ k ≤ (Z θ k).re ∧ (Z θ k).re ≤ (c k).re + ρ k := by
    intro θ k
    have h1 := (abs_re_le_norm (Z θ k - c k)).trans (hρ θ k)
    rw [sub_re] at h1
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have h_step_22640 : ∀ k, 0 ≤ ρ k := fun k => (norm_nonneg _).trans (hρ 0 k)
  choose τ hτ using aux_sym_7472 0
  have h_step_35740 : Function.Injective τ := fun p q h =>
    (R.sorted (x 0)).injective (by simp only [hτ, h])
  have h_step_14643 := Finite.injective_iff_surjective.1 h_step_35740
  have h_step_34892 : ∃ a : ℝ, ∀ θ q, (R.y (x θ) q).re ≠ a := by
    refine ⟨1 + ∑ k, (|(c k).re| + |ρ k|), fun θ q hq => ?_⟩
    obtain ⟨k, hk⟩ := aux_sym_7472 θ q
    have h1 := (h_step_13266 θ k).2
    have h2 : |(c k).re| + |ρ k| ≤ ∑ k, (|(c k).re| + |ρ k|) :=
      Finset.single_le_sum (f := fun k => |(c k).re| + |ρ k|) (fun k _ => by positivity)
        (Finset.mem_univ k)
    rw [hk] at hq
    linarith [le_abs_self (c k).re, le_abs_self (ρ k)]
  have hfix : ∀ p : Fin d, g (aux_sym_160 (Finset.univ.filter (· ≤ p))) =
      aux_sym_160 (Finset.univ.filter (· ≤ p)) := by
    intro p
    by_cases hp : (p : ℕ) + 1 < d
    · set p' : Fin d := ⟨p + 1, hp⟩ with h_step_34005
      have hpp' : p < p' := Fin.lt_def.2 (by simp [p'])
      have aux_sym_8036 : τ p ≠ τ p' := h_step_35740.ne (ne_of_lt hpp')
      have hle := aux_le_lem_45 R (x 0) hpp'.le
      have aux_sym_8753 := h_step_13266 0 (τ p)
      have aux_sym_10939 := h_step_13266 0 (τ p')
      rw [← hτ] at aux_sym_8753 aux_sym_10939
      have h_step_49333 : (c (τ p)).re + ρ (τ p) < (c (τ p')).re - ρ (τ p') := by
        rcases hsep _ _ aux_sym_8036 with h | h
        · exact h
        · exfalso; linarith
      set a := ((c (τ p)).re + ρ (τ p) + ((c (τ p')).re - ρ (τ p'))) / 2 with ha
      have h_step_9400 : ∀ θ q, (R.y (x θ) q).re ≠ a := by
        intro θ q hq
        obtain ⟨k, hk⟩ := aux_sym_7472 θ q
        rw [hk] at hq
        have aux_sym_6640 := h_step_13266 θ k
        obtain ⟨q', rfl⟩ := h_step_14643 k
        have h_step_39867 : τ q' ≠ τ p := by
          intro h; rw [h] at aux_sym_6640 hq; linarith
        have h_step_31451 : τ q' ≠ τ p' := by
          intro h; rw [h] at aux_sym_6640 hq; linarith
        have h1 : (c (τ p)).re + ρ (τ p) < (c (τ q')).re - ρ (τ q') := by
          rcases hsep _ _ h_step_39867 with h | h
          · exfalso; linarith [h_step_22640 (τ p)]
          · exact h
        have h2 : (c (τ q')).re + ρ (τ q') < (c (τ p')).re - ρ (τ p') := by
          rcases hsep _ _ h_step_31451 with h | h
          · exact h
          · exfalso; linarith [h_step_22640 (τ p')]
        have u1 := h_step_13266 0 (τ q')
        rw [← hτ] at u1
        have aux_sym_1386 : p < q' := by
          by_contra hh; have := aux_le_lem_45 R (x 0) (not_lt.1 hh); linarith
        have aux_sym_5010 : q' < p' := by
          by_contra hh; have := aux_le_lem_45 R (x 0) (not_lt.1 hh); linarith
        rw [Fin.lt_def] at aux_sym_1386 aux_sym_5010
        simp only [p'] at aux_sym_5010
        omega
      have h_step_10179 : (Finset.univ.filter fun i => (R.y (x 0) i).re < a) =
          Finset.univ.filter (· ≤ p) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hq
          by_contra hh
          have h3 : p' ≤ q := Fin.le_def.2 (by have := Fin.lt_def.1 (not_le.1 hh); simp only [p']; omega)
          have := aux_le_lem_45 R (x 0) h3
          linarith
        · intro hq
          have := aux_le_lem_45 R (x 0) hq
          linarith
      have h := (hC d R x a g hx h_step_9400 hg).2
      rw [h_step_10179] at h
      exact h
    · have hu : Finset.univ.filter (· ≤ p) = Finset.univ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [Fin.le_def]; omega
      obtain ⟨a, ha⟩ := h_step_34892
      rw [hu]
      exact (hC d R x a g hx ha hg).1
  have hgen : ∀ p : Fin d, g (gen p) = gen p := by
    intro p
    have hlt : g (aux_sym_160 (Finset.univ.filter (· < p))) = aux_sym_160 (Finset.univ.filter (· < p)) := by
      by_cases h0 : (p : ℕ) = 0
      · have he : Finset.univ.filter (· < p) = (∅ : Finset (Fin d)) := by
          ext q; simp [Fin.lt_def, h0]
        have h1 : aux_sym_160 (∅ : Finset (Fin d)) = 1 := by simp [aux_sym_160, aux_sym_133]
        rw [he, h1, map_one]
      · have he : Finset.univ.filter (· < p) =
            Finset.univ.filter (· ≤ (⟨p - 1, by omega⟩ : Fin d)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.lt_def, Fin.le_def]; omega
        rw [he]
        exact hfix _
    have h := hfix p
    rw [finset_le_lem_24, map_mul, hlt] at h
    exact mul_left_cancel h
  have hm : g.toMonoidHom = (1 : MulAut (Order.aux_sym_348 d)).toMonoidHom :=
    PresentedGroup.ext fun i => by simpa [gen] using hgen i
  ext z
  exact DFunLike.congr_fun hm z

end aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs3
