import Proofs.NumberField.NumberFieldPlaceMvpoly147

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField Module

namespace AuxNs5858

variable {F : Type} [Field F]

private theorem le_of_place_lem_5 (w : InfinitePlace F) (a b : F) : w (a + b) ≤ w a + w b := by
  simpa only [InfinitePlace.coe_apply] using w.1.add_le a b

private theorem le_of_place_lem_71 (w : InfinitePlace F) (a b : F) : w (a - b) ≤ w a + w b := by
  have h := w.1.add_le a (-b)
  rw [AbsoluteValue.map_neg] at h
  simpa only [InfinitePlace.coe_apply, sub_eq_add_neg] using h

private theorem eq_of_place_lem_62 (w : InfinitePlace F) (k : ℕ) (a : F) : w (k * a) = k * w a := by
  rw [map_mul, InfinitePlace.map_natCast]

private theorem le_of_place_lem_49 (w : InfinitePlace F) (j : ℕ) (x y : F) : w (x + j * y) ≤
    w x + j * w y :=
  (le_of_place_lem_5 w x _).trans_eq (by rw [eq_of_place_lem_62])

def mvpolyPolyCoeffDef_7 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0)

theorem eval_eq_of_mvpoly_lem_56 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (c : R) :
    (mvpolyPolyCoeffDef_7 G).eval c = auxDef_426 G c 1 := by
  simp [mvpolyPolyCoeffDef_7, auxDef_426, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two]

theorem aux_eq_lem_5630 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem eq_of_mvpoly_coeff_lem_8 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    {m : Fin 2 →₀ ℕ} (hm : G.coeff m ≠ 0) : m 0 + m 1 = q := by
  rw [← aux_eq_lem_5630]
  by_contra h
  exact hm (hG.coeff_eq_zero h)

theorem poly_le_of_mvpoly_lem_23 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : (mvpolyPolyCoeffDef_7 G).natDegree ≤ q := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have h := eq_of_mvpoly_coeff_lem_8 hG (MvPolynomial.mem_support_iff.mp hm)
  omega

theorem coeff_sum_eq_of_mvpoly_lem_80 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mvpolyPolyCoeffDef_7 G).coeff k = ∑ m ∈ G.support, if k = m 0 then G.coeff m else 0 := by
  simp [mvpolyPolyCoeffDef_7]

theorem ne_zero_of_mvpoly_lem_7 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0) : mvpolyPolyCoeffDef_7 G ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  intro hP
  have hc := congrArg (fun P => Polynomial.coeff P (m₀ 0)) hP
  simp only [coeff_sum_eq_of_mvpoly_lem_80, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    exact hm₀ hc
  · intro m hm aux_sym_8036
    rw [ite_eq_right_iff]
    intro heq
    have h1 := eq_of_mvpoly_coeff_lem_8 hG (MvPolynomial.mem_support_iff.mp hm)
    have h2 := eq_of_mvpoly_coeff_lem_8 hG hm₀
    refine absurd ?_ aux_sym_8036
    ext i
    fin_cases i
    · exact heq.symm
    · simp only [Fin.mk_one]
      omega
  · intro hm
    exact absurd (MvPolynomial.mem_support_iff.mpr hm₀) hm

open Classical in
theorem card_eq_zero_lem_4 [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0)
    (s : Finset ℕ) : (s.filter fun j : ℕ => auxDef_426 G (-(j : 𝓞 F)) 1 = 0).card ≤ q := by
  classical
  have hP := ne_zero_of_mvpoly_lem_7 hG h0
  calc _ ≤ (mvpolyPolyCoeffDef_7 G).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : 𝓞 F)) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          simp [Polynomial.mem_roots hP, eval_eq_of_mvpoly_lem_56, hj.2]
        · intro a _ b _ hab
          simpa using hab
    _ ≤ (mvpolyPolyCoeffDef_7 G).roots.card := Multiset.toFinset_card_le _
    _ ≤ (mvpolyPolyCoeffDef_7 G).natDegree := Polynomial.card_roots' _
    _ ≤ q := poly_le_of_mvpoly_lem_23 hG

theorem place_finrank_le_lem_13 [NumberField F] : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos

theorem of_place_lem_13 (w : InfinitePlace F) (x y : F) {n j j' : ℕ} (hj' : j' < n + 1) (hlt : j < j')
    (h : 2 * (n + 1) * w (x + j * y) < max (w x) (w y))
    (h' : 2 * (n + 1) * w (x + j' * y) < max (w x) (w y)) : False := by
  have hy : w y ≤ w (x + j' * y) + w (x + j * y) := by
    have e : (((j' - j : ℕ) : F)) * y = (x + j' * y) - (x + j * y) := by
      push_cast [Nat.cast_sub hlt.le]
      ring
    have h1 := le_of_place_lem_71 w (x + j' * y) (x + j * y)
    rw [← e, eq_of_place_lem_62] at h1
    have h2 : (1 : ℝ) ≤ ((j' - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j' - j)
    nlinarith [apply_nonneg w y]
  have hx : w x ≤ w (x + j * y) + j * w y := by
    have h1 := le_of_place_lem_71 w (x + j * y) (j * y)
    rwa [add_sub_cancel_right, eq_of_place_lem_62] at h1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have hA := apply_nonneg w (x + j * y)
  have hB := apply_nonneg w (x + j' * y)
  have hM : max (w x) (w y) ≤ (n + 1) * (w (x + j * y) + w (x + j' * y)) := by
    refine max_le ?_ ?_
    · nlinarith [apply_nonneg w y]
    · nlinarith
  nlinarith

theorem finset_card_le_of_place_lem (w : InfinitePlace F) (x y : F) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w (x + j * y) < max (w x) (w y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with hab | hab
  · exact of_place_lem_13 w x y hb.1 hab ha.2 hb.2
  · exact of_place_lem_13 w x y ha.1 hab hb.2 ha.2

theorem log_le_lem_132 {H M A c : ℝ} (aux_sym_7333 : 0 ≤ M) (hA : M = 0 → A = 0) (h_step_22929 : M ≤ c * A) (hc : 1 ≤ c)
    (hH : H ≤ Real.log M) : H - Real.log c ≤ Real.log A := by
  rcases eq_or_lt_of_le aux_sym_7333 with h0 | hpos
  · rw [hA h0.symm, Real.log_zero]
    rw [← h0, Real.log_zero] at hH
    linarith [Real.log_nonneg hc]
  · have h_step_51935 : 0 < A := by
      by_contra hle
      nlinarith
    have := Real.log_le_log hpos h_step_22929
    rw [Real.log_mul (by positivity) h_step_51935.ne'] at this
    linarith

end AuxNs5858

open AuxNs5858 in
theorem aux_lem_7622 : AuxNs5858 := by
  intro F _ _ q G h_step_41509 hG x y H hH
  classical
  let n := finrank ℚ F + q
  let small : InfinitePlace F → Finset ℕ := fun w =>
    (Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F))
  let zeros : Finset ℕ := (Finset.range (n + 1)).filter fun j : ℕ => auxDef_426 G (-(j : 𝓞 F)) 1 = 0
  have hcard : (zeros ∪ Finset.univ.biUnion small).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    have h1 : (Finset.univ.biUnion small).card ≤ finrank ℚ F :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun w _ => finset_card_le_of_place_lem w _ _ n).trans
        (by simpa using place_finrank_le_lem_13 (F := F)))
    have h2 : zeros.card ≤ q := card_eq_zero_lem_4 hG h_step_41509 _
    have := Finset.card_union_le zeros (Finset.univ.biUnion small)
    omega
  obtain ⟨j, hj, h_step_21825⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists] at h_step_21825
  have hjn : j < n + 1 := Finset.mem_range.mp hj
  refine ⟨j, by omega, fun hz => h_step_21825.1 (Finset.mem_filter.mpr ⟨hj, hz⟩), fun w => ?_⟩
  have hw : ¬ 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F)) :=
    fun hlt => h_step_21825.2 w (Finset.mem_filter.mpr ⟨hj, hlt⟩)
  have hcast : ((n : ℕ) : ℝ) + 1 = (finrank ℚ F : ℝ) + q + 1 := by push_cast [n]; ring
  refine log_le_lem_132 (le_max_of_le_left (apply_nonneg w _)) (fun h0 => ?_) ?_ ?_ (hH w)
  · have hx : w (x : F) = 0 := le_antisymm (h0 ▸ le_max_left _ _) (apply_nonneg w _)
    have hy : w (y : F) = 0 := le_antisymm (h0 ▸ le_max_right _ _) (apply_nonneg w _)
    have := le_of_place_lem_49 w j x y
    rw [hx, hy, mul_zero, add_zero] at this
    exact le_antisymm this (apply_nonneg w _)
  · rw [← hcast]
    exact not_lt.mp hw
  · rw [← hcast]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

end aux_sym_5167.AuxNs477

end

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField aux_sym_5167.aux_sym_349

variable {F : Type} [Field F] [NumberField F]

private theorem aux_eq_zero_lem_1736 : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def coeffSumDef_2 (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem aux_le_lem_2046 (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ coeffSumDef_2 P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem coeff_sum_eq_of_mvpoly_lem_58 (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : coeffSumDef_2 P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact aux_eq_zero_lem_1736

private theorem coeff_le_lem_19 (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ coeffSumDef_2 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, aux_eq_zero_lem_1736]
    exact aux_le_lem_2046 P

private theorem aux_le_lem_2549 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    coeffSumDef_2 (P + Q) ≤ coeffSumDef_2 P + coeffSumDef_2 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_58 (P + Q) (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_mvpoly_lem_58 P Finset.subset_union_left,
        coeff_sum_eq_of_mvpoly_lem_58 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem aux_sym_7141 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    coeffSumDef_2 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, coeffSumDef_2 (P i) :=
  Finset.le_sum_of_subadditive coeffSumDef_2 (by simp [coeffSumDef_2]) aux_le_lem_2549 s P

private theorem aux_le_lem_6299 (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    coeffSumDef_2 (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_58 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem aux_le_lem_5221 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    coeffSumDef_2 (P * Q) ≤ coeffSumDef_2 P * coeffSumDef_2 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : coeffSumDef_2 P * coeffSumDef_2 Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold coeffSumDef_2
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (aux_sym_7141 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (aux_sym_7141 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (aux_le_lem_6299 _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem aux_le_lem_8068 : coeffSumDef_2 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (aux_le_lem_6299 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem aux_le_lem_3822 (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    coeffSumDef_2 (P ^ n) ≤ coeffSumDef_2 P ^ n := by
  induction n with
  | zero => simpa using aux_le_lem_8068
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (aux_le_lem_5221 _ _).trans
      (mul_le_mul_of_nonneg_right ih (aux_le_lem_2046 P))

private theorem aux_eq_lem_3464 (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem mvpoly_le_lem_8 : coeffSumDef_2 (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (aux_le_lem_6299 _ 1).trans ?_
  have := aux_eq_lem_3464 (F := F) 1
  push_cast at this
  simp [this]

private theorem mvpoly_le_lem_323 (j : ℕ) :
    coeffSumDef_2 (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1)
          ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (aux_le_lem_2549 _ _).trans ?_
  refine (add_le_add (aux_le_lem_6299 _ _) (aux_le_lem_6299 _ _)).trans ?_
  rw [aux_eq_lem_3464, aux_eq_lem_3464]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem coeff_sum_eq_lem_17 (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    aux_sym_4519 j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [aux_sym_4519, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem aux_sym_7882 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem aux_le_lem_8643 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_)
            (fun d hd e he hde => ?_)
        · have := aux_sym_7882 hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := aux_sym_7882 hG hd
          have h2 := aux_sym_7882 hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem exp_le_lem_292 (c : 𝓞 F) {B : ℝ} (h : aux_sym_2211 c ≤ B) : house ((c : 𝓞 F) : F) ≤
    Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (aux_sym_2211 c) := by
    unfold aux_sym_2211
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (aux_sym_2211 c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem le_of_mvpoly_coeff_lem_11 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, aux_sym_2211 (G.coeff i) ≤ B) :
    coeffSumDef_2 (aux_sym_4519 (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [coeff_sum_eq_lem_17]
  refine (aux_sym_7141 _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h_step_12338 : ∀ d ∈ G.support, coeffSumDef_2
      (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := aux_sym_7882 hG hd; omega
    calc _ ≤ coeffSumDef_2 (C (G.coeff d)) * coeffSumDef_2 ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          aux_le_lem_5221 _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (aux_le_lem_2046 _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (aux_le_lem_6299 0 _).trans (exp_le_lem_292 _ (hc d))
          · refine (aux_le_lem_5221 _ _).trans
                (mul_le_mul ?_ ?_ (aux_le_lem_2046 _) (by positivity))
            · exact (aux_le_lem_3822 _ _).trans
                  (pow_le_pow_left₀ (aux_le_lem_2046 _) (mvpoly_le_lem_323 j) _)
            · exact (aux_le_lem_3822 _ _).trans (pow_le_one₀ (aux_le_lem_2046 _) mvpoly_le_lem_8)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, coeffSumDef_2 (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum h_step_12338
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast aux_le_lem_8643 hG) (by positivity)

theorem aux_decl_885 : numberFieldMvpolyLogDef_3 := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have aux_sym_9572 : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB)
        (one_le_pow₀ hj))
  have h_step_6378 : house ((((aux_sym_4519 (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤
      (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (coeff_le_lem_19 _ _).trans (le_of_mvpoly_coeff_lem_11 j hG hc)
  have aux_sym_5417 : aux_sym_2211 ((aux_sym_4519 (j : 𝓞 F) G).coeff i) ≤
      Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold aux_sym_2211
    exact Real.log_le_log (by positivity) (max_le aux_sym_9572 h_step_6378)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end aux_sym_5167.AuxNs477

end
