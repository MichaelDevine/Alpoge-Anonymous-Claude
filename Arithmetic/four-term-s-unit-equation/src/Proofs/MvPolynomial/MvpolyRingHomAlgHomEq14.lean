module

public import Proofs.NumberField.NumberFieldMvpolyFinrank48

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs279
open MvPolynomial

namespace AuxNs200

private lemma sum_eq_lem_190 {σ : Type} (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private lemma mvpoly_lem_282 {σ R : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    rw [← sum_eq_lem_190]
    exact le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  have hpos : 1 ≤ p.totalDegree := le_trans (Nat.le_add_left 1 _) (key m hm)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  omega

private lemma mvpoly_ne_zero_lem_16 {σ F : Type} [Field F] [CharZero F] (p : MvPolynomial σ F)
    (h : p.totalDegree ≠ 0) : ∃ i, pderiv i p ≠ 0 := by
  classical
  have aux_sym_8036 : ¬ ∀ m ∈ p.support, (m.sum fun _ e => e) = 0 :=
    fun H => h (Finset.sup_eq_bot_iff _ _ |>.2 H)
  push Not at aux_sym_8036
  obtain ⟨m, hm, hm0⟩ := aux_sym_8036
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! H
    exact hm0 (Finset.sum_eq_zero fun i _ => H i)
  refine ⟨i, fun h0 => ?_⟩
  have hc := congrArg (fun q : MvPolynomial σ F => q.coeff (m - Finsupp.single i 1)) h0
  rw [coeff_pderiv,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))] at hc
  exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) (hc.trans (by simp))

private lemma mvpoly_ne_zero_of_eval_lem {σ F : Type} [Field F] (y : σ → F) (p : MvPolynomial σ F) (hp : p ≠ 0)
    (hy : eval y p = 0) : p.totalDegree ≠ 0 := by
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, eval_C] at hy
  exact hp (by rw [h0, hy, C_0])

private lemma aux_lem_292 {σ F : Type} [Field F] [CharZero F] (y : σ → F) (n : ℕ) :
    ∀ p : MvPolynomial σ F, p.totalDegree ≤ n → p ≠ 0 → eval y p = 0 →
      ∃ (ℓ : List σ) (j : σ), ℓ.length + 1 ≤ p.totalDegree ∧ eval y (ℓ.foldr (fun i P => pderiv i P) p) = 0 ∧
        eval y (pderiv j (ℓ.foldr (fun i P => pderiv i P) p)) ≠ 0 := by
  induction n with
  | zero =>
    intro p hn hp hy
    exact absurd (Nat.le_zero.1 hn) (mvpoly_ne_zero_of_eval_lem y p hp hy)
  | succ n ih =>
    intro p hn hp hy
    have aux_sym_8921 := mvpoly_ne_zero_of_eval_lem y p hp hy
    by_cases hj : ∃ j, eval y (pderiv j p) ≠ 0
    · obtain ⟨j, hj⟩ := hj
      exact ⟨[], j, by simpa using Nat.one_le_iff_ne_zero.2 aux_sym_8921, hy, hj⟩
    · push Not at hj
      obtain ⟨i, hi⟩ := mvpoly_ne_zero_lem_16 p aux_sym_8921
      have hlt := mvpoly_lem_282 p i hi
      obtain ⟨ℓ, j, hl, h1, h2⟩ := ih (pderiv i p) (by omega) hi (hj i)
      refine ⟨ℓ ++ [i], j, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · simpa [List.foldr_append] using h1
      · simpa [List.foldr_append] using h2

private lemma mvpoly_eq_of_ring_hom_list_lem {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (ℓ : List σ)
    (p : MvPolynomial σ R) :
    map φ (ℓ.foldr (fun i P => pderiv i P) p) = ℓ.foldr (fun i P => pderiv i P) (map φ p) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [List.foldr_cons, List.foldr_cons, ← ih, pderiv_map]

private lemma mvpoly_aeval_lem_67 {ι R F : Type} [CommRing R] [CommRing F] [Algebra R F] [DecidableEq ι]
    {T : Finset ι} (P : MvPolynomial T R) (x : ι → F) (l : ι) :
    aeval x (pderiv l (rename Subtype.val P)) =
      if h : l ∈ T then aeval (fun t : T => x t) (pderiv ⟨l, h⟩ P) else 0 := by
  split_ifs with h
  · rw [show pderiv l (rename Subtype.val P) = rename Subtype.val (pderiv ⟨l, h⟩ P) from
      pderiv_rename Subtype.val_injective ⟨l, h⟩ P, aeval_rename]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero]
    intro aux_sym_6589
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ aux_sym_6589)
    exact h t.2

end AuxNs200

open AuxNs200 in
theorem aux_sym_23 : AuxNs200 := by
  intro ι R F _ _ _ _ _ _ T ρ x μ hρ hμ hx
  have hy : eval (fun t : T => x t) (map (algebraMap R F) μ) = 0 := by rwa [eval_map, ← aeval_def]
  obtain ⟨ℓ, j, hl, h1, h2⟩ := aux_lem_292 (fun t : T => x t) _ (map (algebraMap R F) μ) le_rfl hμ hy
  refine ⟨ℓ, j, ?_, ?_⟩
  · have : (map (algebraMap R F) μ).totalDegree ≤ μ.totalDegree := Finset.sup_mono (support_map_subset _ μ)
    omega
  have hP : aeval (fun t : T => x t) (ℓ.foldr (fun i P => pderiv i P) μ) = 0 := by
    rw [aeval_def, ← eval_map, mvpoly_eq_of_ring_hom_list_lem]
    exact h1
  have hdP : aeval (fun t : T => x t) (pderiv j (ℓ.foldr (fun i P => pderiv i P) μ)) ≠ 0 := by
    rw [aeval_def, ← eval_map, ← pderiv_map, mvpoly_eq_of_ring_hom_list_lem]
    exact h2
  obtain ⟨h_step_36804, h_step_18911⟩ := hρ
  constructor
  · intro i hi
    by_cases hij : i = j
    · rw [hij, Function.update_self, aeval_rename]
      exact hP
    · rw [Function.update_of_ne hij]
      exact h_step_36804 i fun h => hi (Finset.mem_erase.2 ⟨hij, h⟩)
  · intro v aux_sym_6589 hsum
    have h_step_20349 : v j = 0 := by
      have hj := hsum j (Finset.notMem_erase _ _)
      rw [Function.update_self, Finset.sum_eq_single (j : ι)] at hj
      · simp only [mvpoly_aeval_lem_67, j.2, ↓reduceDIte] at hj
        exact (mul_eq_zero.1 hj).resolve_right hdP
      · intro l _ hl
        rw [mvpoly_aeval_lem_67]
        split_ifs with h_step_10141
        · rw [aux_sym_6589 l (Finset.mem_erase.2 ⟨hl, h_step_10141⟩), zero_mul]
        · rw [mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have h_step_37996 : ∀ l ∈ T, v l = 0 := fun l hl => by
      by_cases hlj : l = j
      · rw [hlj]
        exact h_step_20349
      · exact aux_sym_6589 l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    refine h_step_18911 v h_step_37996 fun i hi => ?_
    have hij : i ≠ j := fun h => hi (h ▸ j.2)
    have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
    rwa [Function.update_of_ne hij] at this

end aux_sym_5167.V.aux_sym_7037.AuxNs279
