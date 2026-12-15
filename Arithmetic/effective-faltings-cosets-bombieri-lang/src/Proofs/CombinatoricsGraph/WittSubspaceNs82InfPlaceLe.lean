import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module

namespace CombinatoricsGraphNs912

variable {F : Type} [Field F]

private theorem inf_place_le_lem (w : InfinitePlace F) (a b : F) : w (a + b) ≤ w a + w b := by
  simpa only [InfinitePlace.coe_apply] using w.1.add_le a b

private theorem inf_place_sum_le_lem (w : InfinitePlace F) (a b : F) : w (a - b) ≤ w a + w b := by
  have h := w.1.add_le a (-b)
  rw [AbsoluteValue.map_neg] at h
  simpa only [InfinitePlace.coe_apply, sub_eq_add_neg] using h

private theorem inf_place_le_lem_16 (w : InfinitePlace F) (k : ℕ) (a : F) : w (k * a) = k * w a := by
  rw [map_mul, InfinitePlace.map_natCast]

private theorem mvpoly_poly_le_of_inf_place_lem (w : InfinitePlace F) (j : ℕ) (x y : F) : w (x + j * y) ≤ w x + j * w y :=
  (inf_place_le_lem w x _).trans_eq (by rw [inf_place_le_lem_16])

def mvpolyPolySuppDef_30 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0)

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_90 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (c : R) :
    (mvpolyPolySuppDef_30 G).eval c = coeffSumDef_4 G c 1 := by
  simp [mvpolyPolySuppDef_30, coeffSumDef_4, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two]

theorem mvpoly_poly_coeff_ne_zero_lem_14 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_50 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {m : Fin 2 →₀ ℕ} (hm : G.coeff m ≠ 0) : m 0 + m 1 = q := by
  rw [← mvpoly_poly_coeff_ne_zero_lem_14]
  by_contra h
  exact hm (hG.coeff_eq_zero h)

theorem nat_deg_le_of_mvpoly_poly_lem_52 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : (mvpolyPolySuppDef_30 G).natDegree ≤ q := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have h := combinatorics_graph_eq_of_mvpoly_poly_lem_50 hG (MvPolynomial.mem_support_iff.mp hm)
  omega

theorem supp_coeff_mem_of_mvpoly_poly_lem_168 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mvpolyPolySuppDef_30 G).coeff k = ∑ m ∈ G.support, if k = m 0 then G.coeff m else 0 := by
  simp [mvpolyPolySuppDef_30]

theorem combinatorics_graph_ne_zero_of_mvpoly_poly_lem_2 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0) : mvpolyPolySuppDef_30 G ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  intro hP
  have hc := congrArg (fun P => Polynomial.coeff P (m₀ 0)) hP
  simp only [supp_coeff_mem_of_mvpoly_poly_lem_168, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    exact hm₀ hc
  · intro m hm coeff_ne_zero_of_val_lem
    rw [ite_eq_right_iff]
    intro heq
    have h1 := combinatorics_graph_eq_of_mvpoly_poly_lem_50 hG (MvPolynomial.mem_support_iff.mp hm)
    have h2 := combinatorics_graph_eq_of_mvpoly_poly_lem_50 hG hm₀
    refine absurd ?_ coeff_ne_zero_of_val_lem
    ext i
    fin_cases i
    · exact heq.symm
    · simp only [Fin.mk_one]
      omega
  · intro hm
    exact absurd (MvPolynomial.mem_support_iff.mpr hm₀) hm

open Classical in
theorem card_eq_zero_of_mvpoly_poly_lem [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) (h0 : G ≠ 0)
    (s : Finset ℕ) : (s.filter fun j : ℕ => coeffSumDef_4 G (-(j : 𝓞 F)) 1 = 0).card ≤ q := by
  classical
  have hP := combinatorics_graph_ne_zero_of_mvpoly_poly_lem_2 hG h0
  calc _ ≤ (mvpolyPolySuppDef_30 G).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : 𝓞 F)) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          simp [Polynomial.mem_roots hP, combinatorics_graph_eq_of_mvpoly_poly_lem_90, hj.2]
        · intro a _ b _ hab
          simpa using hab
    _ ≤ (mvpolyPolySuppDef_30 G).roots.card := Multiset.toFinset_card_le _
    _ ≤ (mvpolyPolySuppDef_30 G).natDegree := Polynomial.card_roots' _
    _ ≤ q := nat_deg_le_of_mvpoly_poly_lem_52 hG

theorem inf_place_finrank_card_le_lem_6 [NumberField F] : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos

theorem combinatorics_graph_not_of_inf_place_lem (w : InfinitePlace F) (x y : F) {n j j' : ℕ} (hj' : j' < n + 1) (hlt : j < j')
    (h : 2 * (n + 1) * w (x + j * y) < max (w x) (w y))
    (h' : 2 * (n + 1) * w (x + j' * y) < max (w x) (w y)) : False := by
  have hy : w y ≤ w (x + j' * y) + w (x + j * y) := by
    have e : (((j' - j : ℕ) : F)) * y = (x + j' * y) - (x + j * y) := by
      push_cast [Nat.cast_sub hlt.le]
      ring
    have h1 := inf_place_sum_le_lem w (x + j' * y) (x + j * y)
    rw [← e, inf_place_le_lem_16] at h1
    have h2 : (1 : ℝ) ≤ ((j' - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j' - j)
    nlinarith [apply_nonneg w y]
  have hx : w x ≤ w (x + j * y) + j * w y := by
    have h1 := inf_place_sum_le_lem w (x + j * y) (j * y)
    rwa [add_sub_cancel_right, inf_place_le_lem_16] at h1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have hA := apply_nonneg w (x + j * y)
  have hB := apply_nonneg w (x + j' * y)
  have hM : max (w x) (w y) ≤ (n + 1) * (w (x + j * y) + w (x + j' * y)) := by
    refine max_le ?_ ?_
    · nlinarith [apply_nonneg w y]
    · nlinarith
  nlinarith

theorem card_le_of_inf_place_lem_4 (w : InfinitePlace F) (x y : F) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun j : ℕ => 2 * (n + 1) * w (x + j * y) < max (w x) (w y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hab | hab
  · exact combinatorics_graph_not_of_inf_place_lem w x y hb.1 hab ha.2 hb.2
  · exact combinatorics_graph_not_of_inf_place_lem w x y ha.1 hab hb.2 ha.2

theorem log_le_lem_258 {H M A c : ℝ} (prop_fld_1538 : 0 ≤ M) (hA : M = 0 → A = 0) (h_ne_zero_hyp_806 : M ≤ c * A) (hc : 1 ≤ c)
    (hH : H ≤ Real.log M) : H - Real.log c ≤ Real.log A := by
  rcases eq_or_lt_of_le prop_fld_1538 with h0 | hpos
  · rw [hA h0.symm, Real.log_zero]
    rw [← h0, Real.log_zero] at hH
    linarith [Real.log_nonneg hc]
  · have h_ne_zero_hyp_1938 : 0 < A := by
      by_contra hle
      nlinarith
    have := Real.log_le_log hpos h_ne_zero_hyp_806
    rw [Real.log_mul (by positivity) h_ne_zero_hyp_1938.ne'] at this
    linarith

end CombinatoricsGraphNs912

open CombinatoricsGraphNs912 in
theorem combinatorics_graph_eq_lem_1314 : CombinatoricsGraphNs912 := by
  intro F _ _ q G h_ne_zero_hyp_1506 hG x y H hH
  classical
  let n := finrank ℚ F + q
  let small : InfinitePlace F → Finset ℕ := fun w =>
    (Finset.range (n + 1)).filter fun j : ℕ => 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F))
  let zeros : Finset ℕ := (Finset.range (n + 1)).filter fun j : ℕ => coeffSumDef_4 G (-(j : 𝓞 F)) 1 = 0
  have hcard : (zeros ∪ Finset.univ.biUnion small).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    have h1 : (Finset.univ.biUnion small).card ≤ finrank ℚ F :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun w _ => card_le_of_inf_place_lem_4 w _ _ n).trans
        (by simpa using inf_place_finrank_card_le_lem_6 (F := F)))
    have h2 : zeros.card ≤ q := card_eq_zero_of_mvpoly_poly_lem hG h_ne_zero_hyp_1506 _
    have := Finset.card_union_le zeros (Finset.univ.biUnion small)
    omega
  obtain ⟨j, hj, h_step_hyp_24662⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists] at h_step_hyp_24662
  have hjn : j < n + 1 := Finset.mem_range.mp hj
  refine ⟨j, by omega, fun hz => h_step_hyp_24662.1 (Finset.mem_filter.mpr ⟨hj, hz⟩), fun w => ?_⟩
  have hw : ¬ 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F)) :=
    fun hlt => h_step_hyp_24662.2 w (Finset.mem_filter.mpr ⟨hj, hlt⟩)
  have hcast : ((n : ℕ) : ℝ) + 1 = (finrank ℚ F : ℝ) + q + 1 := by push_cast [n]; ring
  refine log_le_lem_258 (le_max_of_le_left (apply_nonneg w _)) (fun h0 => ?_) ?_ ?_ (hH w)
  · have hx : w (x : F) = 0 := le_antisymm (h0 ▸ le_max_left _ _) (apply_nonneg w _)
    have hy : w (y : F) = 0 := le_antisymm (h0 ▸ le_max_right _ _) (apply_nonneg w _)
    have := mvpoly_poly_le_of_inf_place_lem w j x y
    rw [hx, hy, mul_zero, add_zero] at this
    exact le_antisymm this (apply_nonneg w _)
  · rw [← hcast]
    exact not_lt.mp hw
  · rw [← hcast]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

end Arithmetic2.WittSubspaceNs82
