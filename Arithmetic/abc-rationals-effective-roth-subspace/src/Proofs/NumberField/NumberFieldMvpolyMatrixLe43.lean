import Proofs.NumberField.NumberFieldPlaceMatrix50
section

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs3117
open aux_sym_5167
open _root_.NumberField aux_sym_5167 MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_3442 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem aux_eq_zero_lem_1736 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem aux_le_lem_5814 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem aux_sym_7307 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y :
    F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem aux_le_lem_9513 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y :
    F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem aux_eq_lem_6054 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

theorem aux_le_lem_4833 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]

theorem aux_le_lem_7142 (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := aux_le_lem_4833 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h

section Poly
variable {σ : Type}

def mvpolyCoeffSumDef_12 (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem le_of_mvpoly_lem_5 (p : MvPolynomial σ (𝓞 F)) : 0 ≤ mvpolyCoeffSumDef_12 p :=
  Finset.sum_nonneg fun _ _ => aux_le_lem_3442 _

theorem coeff_sum_eq_of_mvpoly_lem_56 (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆
    s) :
    mvpolyCoeffSumDef_12 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold mvpolyCoeffSumDef_12
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, aux_eq_zero_lem_1736]

theorem coeff_le_of_mvpoly_lem_23 (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ mvpolyCoeffSumDef_12 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => aux_le_lem_3442 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, aux_eq_zero_lem_1736]
    exact le_of_mvpoly_lem_5 p

theorem mvpoly_eq_zero_lem_59 : mvpolyCoeffSumDef_12 (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [mvpolyCoeffSumDef_12]

theorem mvpoly_eq_lem_215 (m : σ →₀ ℕ) (c : 𝓞 F) : mvpolyCoeffSumDef_12 (MvPolynomial.monomial m
    c) = house (c : F) := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_56 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem mvpoly_eq_lem_209 (c : 𝓞 F) : mvpolyCoeffSumDef_12 (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, mvpoly_eq_lem_215]

theorem mvpoly_le_lem_200 : mvpolyCoeffSumDef_12 (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, mvpoly_eq_lem_209]
  exact aux_le_lem_5814

theorem mvpoly_le_lem_346 (v : σ) : mvpolyCoeffSumDef_12 (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, mvpoly_eq_lem_215]
  exact aux_le_lem_5814

theorem le_of_mvpoly_lem_2 (p q : MvPolynomial σ (𝓞 F)) : mvpolyCoeffSumDef_12 (p +
    q) ≤ mvpolyCoeffSumDef_12 p + mvpolyCoeffSumDef_12 q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_56 (p + q) MvPolynomial.support_add,
    coeff_sum_eq_of_mvpoly_lem_56 p Finset.subset_union_left, coeff_sum_eq_of_mvpoly_lem_56 q
        Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact aux_sym_7307 _ _

theorem eq_of_mvpoly_lem_61 (p : MvPolynomial σ (𝓞 F)) : mvpolyCoeffSumDef_12 (-p) = mvpolyCoeffSumDef_12 p := by
  unfold mvpolyCoeffSumDef_12
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, aux_eq_lem_6054]

theorem le_of_mvpoly_lem_112 (p q : MvPolynomial σ (𝓞 F)) : mvpolyCoeffSumDef_12 (p -
    q) ≤ mvpolyCoeffSumDef_12 p + mvpolyCoeffSumDef_12 q := by
  rw [sub_eq_add_neg, ← eq_of_mvpoly_lem_61 q]
  exact le_of_mvpoly_lem_2 _ _

theorem sum_le_of_mvpoly_finset_lem_11 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    mvpolyCoeffSumDef_12 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_12 (f i) :=
  Finset.le_sum_of_subadditive mvpolyCoeffSumDef_12 mvpoly_eq_zero_lem_59.le le_of_mvpoly_lem_2 s f

theorem le_of_mvpoly_lem_54 (p q : MvPolynomial σ (𝓞 F)) : mvpolyCoeffSumDef_12 (p *
    q) ≤ mvpolyCoeffSumDef_12 p * mvpolyCoeffSumDef_12 q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc mvpolyCoeffSumDef_12 (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
         q.coeff b))
      ≤ ∑ a ∈ p.support, mvpolyCoeffSumDef_12 (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
          q.coeff b)) :=
        sum_le_of_mvpoly_finset_lem_11 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F)
        : F) := by
        refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_11 _ _).trans (Finset.sum_le_sum fun
            b _ => ?_)
        rw [mvpoly_eq_lem_215]
        exact aux_le_lem_9513 _ _
    _ = mvpolyCoeffSumDef_12 p * mvpolyCoeffSumDef_12 q := by
        unfold mvpolyCoeffSumDef_12
        rw [Finset.sum_mul_sum]

theorem prod_le_of_mvpoly_finset_lem_8 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    mvpolyCoeffSumDef_12 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyCoeffSumDef_12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_le_lem_200
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (le_of_mvpoly_lem_54 _ _).trans (mul_le_mul_of_nonneg_left ih (le_of_mvpoly_lem_5 _))

theorem le_of_mvpoly_lem_100 (p : MvPolynomial σ (𝓞 F)) (n : ℕ) : mvpolyCoeffSumDef_12 (p ^
    n) ≤ mvpolyCoeffSumDef_12 p ^ n := by
  induction n with
  | zero => simpa using mvpoly_le_lem_200
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_54 _ _).trans (mul_le_mul_of_nonneg_right ih (le_of_mvpoly_lem_5 _))

theorem le_of_mvpoly_lem_8 (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) : mvpolyCoeffSumDef_12 (u •
    p) ≤ mvpolyCoeffSumDef_12 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, eq_of_mvpoly_lem_61])

theorem det_card_le_of_mvpoly_lem_2 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, mvpolyCoeffSumDef_12 (M i j) ≤ B) :
    mvpolyCoeffSumDef_12 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc mvpolyCoeffSumDef_12 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, mvpolyCoeffSumDef_12 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := sum_le_of_mvpoly_finset_lem_11 _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (le_of_mvpoly_lem_8 _ _).trans ?_
        refine (prod_le_of_mvpoly_finset_lem_8 _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => le_of_mvpoly_lem_5 _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Poly

theorem det_le_of_matrix_lem_5 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := det_card_le_of_mvpoly_lem_2 (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞
      F)).mapMatrix A)
    (B := B) (fun i j => by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, mvpoly_eq_lem_209]; exact hB i j)
  rwa [← RingHom.map_det, mvpoly_eq_lem_209] at h

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_349.aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)

theorem exp_eq_lem_95 (x : 𝓞 F) : max 1 (house (x : F)) = Real.exp (aux_sym_349.aux_sym_2211 x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem exp_le_lem_274 (x : 𝓞 F) : house (x : F) ≤ Real.exp (aux_sym_349.aux_sym_2211 x) :=
  (exp_eq_lem_95 x) ▸ le_max_right _ _

theorem aux_le_lem_2355 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp
    L) : aux_sym_349.aux_sym_2211 x ≤ L := by
  unfold aux_sym_349.aux_sym_2211
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)

theorem aux_eq_zero_lem_513 : aux_sym_349.aux_sym_2211 (0 : 𝓞 F) = 0 := by
  unfold aux_sym_349.aux_sym_2211
  rw [aux_eq_zero_lem_1736, max_eq_left zero_le_one, Real.log_one]

theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_349.aux_sym_2211 (x * y) ≤ aux_sym_349.aux_sym_2211 x + aux_sym_349.aux_sym_2211 y := by
  refine aux_le_lem_2355 _ (add_nonneg (aux_le_lem_8466 x) (aux_le_lem_8466 y)) ?_
  rw [Real.exp_add]
  exact (aux_le_lem_9513 x y).trans (mul_le_mul (exp_le_lem_274 x) (exp_le_lem_274 y)
    (aux_le_lem_3442 y) (Real.exp_pos _).le)

theorem aux_le_lem_2234 (x : 𝓞 F) (n : ℕ) : aux_sym_349.aux_sym_2211 (x ^ n) ≤ n * aux_sym_349.aux_sym_2211 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact aux_le_lem_2355 _ le_rfl (by rw [Real.exp_zero]; exact aux_le_lem_5814)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (aux_le_lem_1580 _ _).trans (by linarith)

theorem prod_le_lem_46 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : aux_sym_349.aux_sym_2211 (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, aux_sym_349.aux_sym_2211 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact aux_le_lem_2355 _ le_rfl (by rw [Real.exp_zero]; exact aux_le_lem_5814)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (aux_le_lem_1580 _ _).trans (by linarith)

theorem aux_le_lem_8631 (M : ℤ) : 0 ≤ aux_sym_5167.aux_sym_17 M := Real.log_nonneg (le_max_left _ _)

theorem exp_eq_lem_34 (M : ℤ) : max 1 |(M : ℝ)| = Real.exp (aux_sym_5167.aux_sym_17 M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem log_le_lem_803 (M : ℤ) : Real.log |(M : ℝ)| ≤ aux_sym_5167.aux_sym_17 M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using aux_le_lem_8631 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)

theorem aux_le_lem_3195 (M M' : ℤ) : aux_sym_5167.aux_sym_17 (M * M') ≤ aux_sym_5167.aux_sym_17 M + aux_sym_5167.aux_sym_17 M' := by
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem sum_prod_le_of_finset_lem_13 {ι : Type} (s : Finset ι) (f : ι → ℤ) : aux_sym_5167.aux_sym_17 (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, aux_sym_5167.aux_sym_17 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_5167.aux_sym_17]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (aux_le_lem_3195 _ _).trans (by linarith)

theorem exp_le_lem_347 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ Real.exp (aux_sym_5167.aux_sym_17 M) :=
  (aux_le_lem_4833 M).trans ((le_max_right _ _).trans (exp_eq_lem_34 M).le)

end aux_sym_4781.AuxNs4098.AuxNs3117
