module

public import Proofs.ArtinGalois.PolynomialRingsNs14Subst

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1760

private lemma polynomial_rings_eq_lem_1582 {σ : Type} (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private lemma deriv_tot_deg_lt_of_mvpoly_poly_lem_2 {σ R : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    rw [← polynomial_rings_eq_lem_1582]
    exact le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  have hpos : 1 ≤ p.totalDegree := le_trans (Nat.le_add_left 1 _) (key m hm)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  omega

private lemma deriv_exists_of_mvpoly_poly_lem_8 {σ F : Type} [Field F] [CharZero F] (p : MvPolynomial σ F)
    (h : p.totalDegree ≠ 0) : ∃ i, pderiv i p ≠ 0 := by
  classical
  have coeff_ne_zero_of_val_lem : ¬ ∀ m ∈ p.support, (m.sum fun _ e => e) = 0 :=
    fun H => h (Finset.sup_eq_bot_iff _ _ |>.2 H)
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨m, hm, hm0⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! H
    exact hm0 (Finset.sum_eq_zero fun i _ => H i)
  refine ⟨i, fun h0 => ?_⟩
  have hc := congrArg (fun q : MvPolynomial σ F => q.coeff (m - Finsupp.single i 1)) h0
  rw [coeff_pderiv,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))] at hc
  exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) (hc.trans (by simp))

private lemma tot_deg_ne_zero_of_mvpoly_poly_lem_4 {σ F : Type} [Field F] (y : σ → F) (p : MvPolynomial σ F) (hp : p ≠ 0)
    (hy : eval y p = 0) : p.totalDegree ≠ 0 := by
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, eval_C] at hy
  exact hp (by rw [h0, hy, C_0])

private def mvpolyPolyDef_634 {ι F : Type} [DecidableEq ι] [Field F] (T₀ : Finset ι) {T : Finset ι} (y : T → F) :
    MvPolynomial T F →ₐ[F] MvPolynomial T F :=
  aeval fun t => if (t : ι) ∈ T₀ then C (y t) else X t

private lemma deriv_mem_lem_2 {ι F : Type} [DecidableEq ι] [Field F] (T₀ : Finset ι) {T : Finset ι} (y : T → F)
    (k i : T) : pderiv k (mvpolyPolyDef_634 T₀ y (X i)) = if (k : ι) ∈ T₀ then 0 else mvpolyPolyDef_634 T₀ y (pderiv k (X i)) := by
  by_cases hik : i = k
  · subst hik
    by_cases hi : (i : ι) ∈ T₀
    · simp [mvpolyPolyDef_634, hi]
    · simp [mvpolyPolyDef_634, hi]
  · have coeff_ne_zero_of_val_lem : pderiv k (X i : MvPolynomial T F) = 0 := pderiv_X_of_ne hik
    by_cases hi : (i : ι) ∈ T₀
    · simp [mvpolyPolyDef_634, hi, coeff_ne_zero_of_val_lem]
    · simp [mvpolyPolyDef_634, hi, coeff_ne_zero_of_val_lem]

private lemma deriv_mem_of_mvpoly_poly_lem_4 {ι F : Type} [DecidableEq ι] [Field F] (T₀ : Finset ι) {T : Finset ι} (y : T → F)
    (k : T) (p : MvPolynomial T F) :
    pderiv k (mvpolyPolyDef_634 T₀ y p) = if (k : ι) ∈ T₀ then 0 else mvpolyPolyDef_634 T₀ y (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => split_ifs <;> simp [mvpolyPolyDef_634]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]; split_ifs <;> simp
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, hp, deriv_mem_lem_2, pderiv_mul, map_add, map_mul, map_mul]
    split_ifs <;> simp

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_508 {ι F : Type} [DecidableEq ι] [Field F] (T₀ : Finset ι) {T : Finset ι} (y z : T → F)
    (hz : ∀ t : T, (t : ι) ∈ T₀ → z t = y t) (p : MvPolynomial T F) : eval z (mvpolyPolyDef_634 T₀ y p) = eval z p := by
  rw [← coe_aeval_eq_eval]
  change (aeval z).comp (mvpolyPolyDef_634 T₀ y) p = aeval z p
  refine DFunLike.congr_fun (algHom_ext fun t => ?_) p
  by_cases ht : (t : ι) ∈ T₀
  · simp [mvpolyPolyDef_634, ht, hz t ht]
  · simp [mvpolyPolyDef_634, ht]

private lemma mvpoly_poly_deriv_exists_lem_2 {ι F : Type} [DecidableEq ι] [Field F] [CharZero F] (T₀ : Finset ι) {T : Finset ι}
    (y : T → F) (n : ℕ) :
    ∀ p : MvPolynomial T F, p.totalDegree ≤ n → mvpolyPolyDef_634 T₀ y p ≠ 0 → eval y p = 0 →
      ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length + 1 ≤ p.totalDegree ∧
        eval y (ℓ.foldr (fun i P => pderiv i P) p) = 0 ∧
        eval y (pderiv j (ℓ.foldr (fun i P => pderiv i P) p)) ≠ 0 := by
  induction n with
  | zero =>
    intro p hn hp hy
    have hp0 : p ≠ 0 := fun h => hp (by rw [h, map_zero])
    exact absurd (Nat.le_zero.1 hn) (tot_deg_ne_zero_of_mvpoly_poly_lem_4 y p hp0 hy)
  | succ n ih =>
    intro p hn hp hy
    have hp0 : p ≠ 0 := fun h => hp (by rw [h, map_zero])
    have IsPolyCoeffNatDegLePred6 := tot_deg_ne_zero_of_mvpoly_poly_lem_4 y p hp0 hy
    by_cases hj : ∃ j : T, (j : ι) ∉ T₀ ∧ eval y (pderiv j p) ≠ 0
    · obtain ⟨j, h_step_hyp_26426, hj⟩ := hj
      exact ⟨[], j, h_step_hyp_26426, by simpa using Nat.one_le_iff_ne_zero.2 IsPolyCoeffNatDegLePred6, hy, hj⟩
    · push Not at hj
      have h_step_hyp_36240 : eval y (mvpolyPolyDef_634 T₀ y p) = 0 := by rw [polynomial_rings_eq_of_mvpoly_poly_lem_508 T₀ y y (fun _ _ => rfl)]; exact hy
      obtain ⟨i, hi⟩ := deriv_exists_of_mvpoly_poly_lem_8 _ (tot_deg_ne_zero_of_mvpoly_poly_lem_4 y _ hp h_step_hyp_36240)
      rw [deriv_mem_of_mvpoly_poly_lem_4] at hi
      split_ifs at hi with h_mem_hyp_4128
      · exact absurd rfl hi
      have matrix_linear_eq_zero_lem_1390 : pderiv i p ≠ 0 := fun h => hi (by rw [h, map_zero])
      have hlt := deriv_tot_deg_lt_of_mvpoly_poly_lem_2 p i matrix_linear_eq_zero_lem_1390
      obtain ⟨ℓ, j, h_step_hyp_26426, hl, h1, h2⟩ := ih (pderiv i p) (by omega) hi (hj i h_mem_hyp_4128)
      refine ⟨ℓ ++ [i], j, h_step_hyp_26426, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · simpa [List.foldr_append] using h1
      · simpa [List.foldr_append] using h2

private lemma deriv_eq_of_mvpoly_poly_lem_86 {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (ℓ : List σ)
    (p : MvPolynomial σ R) :
    map φ (ℓ.foldr (fun i P => pderiv i P) p) = ℓ.foldr (fun i P => pderiv i P) (map φ p) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [List.foldr_cons, List.foldr_cons, ← ih, pderiv_map]

private lemma deriv_eq_of_mvpoly_poly_lem_190 {ι R F : Type} [CommRing R] [CommRing F] [Algebra R F] [DecidableEq ι]
    {T : Finset ι} (P : MvPolynomial T R) (x : ι → F) (l : ι) :
    aeval x (pderiv l (rename Subtype.val P)) =
      if h : l ∈ T then aeval (fun t : T => x t) (pderiv ⟨l, h⟩ P) else 0 := by
  split_ifs with h
  · rw [show pderiv l (rename Subtype.val P) = rename Subtype.val (pderiv ⟨l, h⟩ P) from
      pderiv_rename Subtype.val_injective ⟨l, h⟩ P, aeval_rename]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero]
    intro core_arithmetic_eq_lem_15176
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ core_arithmetic_eq_lem_15176)
    exact h t.2

end PolynomialRingsNs1760

open PolynomialRingsNs1760 in
theorem polynomial_rings_eq_lem_2628 : PolynomialRingsNs1760 := by
  intro ι R F _ _ _ _ _ _ T T₀ ρ x μ hρ hμ hx
  obtain ⟨x', h_step_hyp_28410, hx'⟩ := hμ
  have hy : eval (fun t : T => x t) (map (algebraMap R F) μ) = 0 := by rwa [eval_map, ← aeval_def]
  have hfz : mvpolyPolyDef_634 T₀ (fun t : T => x t) (map (algebraMap R F) μ) ≠ 0 := by
    intro h
    apply hx'
    have := congrArg (eval x') h
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_508 T₀ _ x' h_step_hyp_28410, map_zero, eval_map, ← aeval_def] at this
  obtain ⟨ℓ, j, h_step_hyp_26426, hl, h1, h2⟩ :=
    mvpoly_poly_deriv_exists_lem_2 T₀ (fun t : T => x t) _ (map (algebraMap R F) μ) le_rfl hfz hy
  refine ⟨ℓ, j, h_step_hyp_26426, ?_, ?_⟩
  · have : (map (algebraMap R F) μ).totalDegree ≤ μ.totalDegree := Finset.sup_mono (support_map_subset _ μ)
    omega
  have hP : aeval (fun t : T => x t) (ℓ.foldr (fun i P => pderiv i P) μ) = 0 := by
    rw [aeval_def, ← eval_map, deriv_eq_of_mvpoly_poly_lem_86]
    exact h1
  have hdP : aeval (fun t : T => x t) (pderiv j (ℓ.foldr (fun i P => pderiv i P) μ)) ≠ 0 := by
    rw [aeval_def, ← eval_map, ← pderiv_map, deriv_eq_of_mvpoly_poly_lem_86]
    exact h2
  obtain ⟨h_le_hyp_10326, h_le_hyp_5268⟩ := hρ
  constructor
  · intro i hi
    by_cases hij : i = j
    · rw [hij, Function.update_self, aeval_rename]
      exact hP
    · rw [Function.update_of_ne hij]
      exact h_le_hyp_10326 i fun h => hi (Finset.mem_erase.2 ⟨hij, h⟩)
  · intro v core_arithmetic_eq_lem_15176 hsum
    have h_eq_zero_hyp_56 : v j = 0 := by
      have hj := hsum j (Finset.notMem_erase _ _)
      rw [Function.update_self, Finset.sum_eq_single (j : ι)] at hj
      · simp only [deriv_eq_of_mvpoly_poly_lem_190, j.2, ↓reduceDIte] at hj
        exact (mul_eq_zero.1 hj).resolve_right hdP
      · intro l _ hl
        rw [deriv_eq_of_mvpoly_poly_lem_190]
        split_ifs with h_norm_hyp_30
        · rw [core_arithmetic_eq_lem_15176 l (Finset.mem_erase.2 ⟨hl, h_norm_hyp_30⟩), zero_mul]
        · rw [mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have h_step_hyp_43026 : ∀ l ∈ T, v l = 0 := fun l hl => by
      by_cases hlj : l = j
      · rw [hlj]
        exact h_eq_zero_hyp_56
      · exact core_arithmetic_eq_lem_15176 l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    refine h_le_hyp_5268 v h_step_hyp_43026 fun i hi => ?_
    have hij : i ≠ j := fun h => hi (h ▸ j.2)
    have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
    rwa [Function.update_of_ne hij] at this

end Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
