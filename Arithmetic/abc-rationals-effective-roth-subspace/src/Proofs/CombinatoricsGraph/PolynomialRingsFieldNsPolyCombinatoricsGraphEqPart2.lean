import Proofs.WittSubspace.WittSubspaceNs696FieldInfPlaceMatrix
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.PolynomialRingsFieldNs
open Arithmetic2
open _root_.NumberField Arithmetic2 MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem combinatorics_graph_eq_zero_lem_210 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem polynomial_rings_eq_zero_lem_410 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem combinatorics_graph_le_lem_1738 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem combinatorics_graph_le_lem_2054 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y :
    F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem combinatorics_graph_le_lem_2788 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y :
    F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem mvpoly_poly_eq_lem_970 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

theorem abs_exists_lem_260 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]

theorem matrix_linear_le_lem_1658 (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := abs_exists_lem_260 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h

section Poly
variable {σ : Type}

def IsMvpolyPolySuppLePred12 (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem mvpoly_poly_supp_le_lem_6 (p : MvPolynomial σ (𝓞 F)) : 0 ≤ IsMvpolyPolySuppLePred12 p :=
  Finset.sum_nonneg fun _ _ => combinatorics_graph_eq_zero_lem_210 _

theorem coeff_sum_mem_of_mvpoly_poly_lem_44 (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆
    s) :
    IsMvpolyPolySuppLePred12 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold IsMvpolyPolySuppLePred12
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, polynomial_rings_eq_zero_lem_410]

theorem coeff_le_of_mvpoly_poly_lem_40 (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ IsMvpolyPolySuppLePred12 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => combinatorics_graph_eq_zero_lem_210 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, polynomial_rings_eq_zero_lem_410]
    exact mvpoly_poly_supp_le_lem_6 p

theorem mvpoly_poly_eq_zero_lem_248 : IsMvpolyPolySuppLePred12 (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [IsMvpolyPolySuppLePred12]

theorem mvpoly_poly_supp_eq_lem_36 (m : σ →₀ ℕ) (c : 𝓞 F) : IsMvpolyPolySuppLePred12 (MvPolynomial.monomial m
    c) = house (c : F) := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_44 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem mvpoly_poly_le_lem_304 (c : 𝓞 F) : IsMvpolyPolySuppLePred12 (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, mvpoly_poly_supp_eq_lem_36]

theorem mvpoly_poly_le_lem_214 : IsMvpolyPolySuppLePred12 (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, mvpoly_poly_le_lem_304]
  exact combinatorics_graph_le_lem_1738

theorem mvpoly_poly_le_lem_342 (v : σ) : IsMvpolyPolySuppLePred12 (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, mvpoly_poly_supp_eq_lem_36]
  exact combinatorics_graph_le_lem_1738

theorem mvpoly_poly_supp_le_lem_4 (p q : MvPolynomial σ (𝓞 F)) : IsMvpolyPolySuppLePred12 (p +
    q) ≤ IsMvpolyPolySuppLePred12 p + IsMvpolyPolySuppLePred12 q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_44 (p + q) MvPolynomial.support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_44 p Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_44 q
        Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact combinatorics_graph_le_lem_2054 _ _

theorem mvpoly_poly_supp_le_lem_48 (p : MvPolynomial σ (𝓞 F)) : IsMvpolyPolySuppLePred12 (-p) = IsMvpolyPolySuppLePred12 p := by
  unfold IsMvpolyPolySuppLePred12
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, mvpoly_poly_eq_lem_970]

theorem mvpoly_poly_sum_le_lem_8 (p q : MvPolynomial σ (𝓞 F)) : IsMvpolyPolySuppLePred12 (p -
    q) ≤ IsMvpolyPolySuppLePred12 p + IsMvpolyPolySuppLePred12 q := by
  rw [sub_eq_add_neg, ← mvpoly_poly_supp_le_lem_48 q]
  exact mvpoly_poly_supp_le_lem_4 _ _

theorem sum_le_of_mvpoly_poly_lem_38 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    IsMvpolyPolySuppLePred12 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred12 (f i) :=
  Finset.le_sum_of_subadditive IsMvpolyPolySuppLePred12 mvpoly_poly_eq_zero_lem_248.le mvpoly_poly_supp_le_lem_4 s f

theorem mvpoly_poly_supp_le_lem_64 (p q : MvPolynomial σ (𝓞 F)) : IsMvpolyPolySuppLePred12 (p *
    q) ≤ IsMvpolyPolySuppLePred12 p * IsMvpolyPolySuppLePred12 q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc IsMvpolyPolySuppLePred12 (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
         q.coeff b))
      ≤ ∑ a ∈ p.support, IsMvpolyPolySuppLePred12 (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
          q.coeff b)) :=
        sum_le_of_mvpoly_poly_lem_38 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F)
        : F) := by
        refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_38 _ _).trans (Finset.sum_le_sum fun
            b _ => ?_)
        rw [mvpoly_poly_supp_eq_lem_36]
        exact combinatorics_graph_le_lem_2788 _ _
    _ = IsMvpolyPolySuppLePred12 p * IsMvpolyPolySuppLePred12 q := by
        unfold IsMvpolyPolySuppLePred12
        rw [Finset.sum_mul_sum]

theorem prod_le_of_mvpoly_poly_lem_24 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    IsMvpolyPolySuppLePred12 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, IsMvpolyPolySuppLePred12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_le_lem_214
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mvpoly_poly_supp_le_lem_64 _ _).trans (mul_le_mul_of_nonneg_left ih (mvpoly_poly_supp_le_lem_6 _))

theorem mvpoly_poly_abs_le_lem_20 (p : MvPolynomial σ (𝓞 F)) (n : ℕ) : IsMvpolyPolySuppLePred12 (p ^
    n) ≤ IsMvpolyPolySuppLePred12 p ^ n := by
  induction n with
  | zero => simpa using mvpoly_poly_le_lem_214
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mvpoly_poly_supp_le_lem_64 _ _).trans (mul_le_mul_of_nonneg_right ih (mvpoly_poly_supp_le_lem_6 _))

theorem mvpoly_poly_matrix_le_lem_2 (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) : IsMvpolyPolySuppLePred12 (u •
    p) ≤ IsMvpolyPolySuppLePred12 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, mvpoly_poly_supp_le_lem_48])

theorem det_card_le_of_mvpoly_poly_lem_6 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, IsMvpolyPolySuppLePred12 (M i j) ≤ B) :
    IsMvpolyPolySuppLePred12 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc IsMvpolyPolySuppLePred12 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, IsMvpolyPolySuppLePred12 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := sum_le_of_mvpoly_poly_lem_38 _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (mvpoly_poly_matrix_le_lem_2 _ _).trans ?_
        refine (prod_le_of_mvpoly_poly_lem_24 _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => mvpoly_poly_supp_le_lem_6 _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Poly

theorem det_le_of_matrix_lem_10 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := det_card_le_of_mvpoly_poly_lem_6 (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞
      F)).mapMatrix A)
    (B := B) (fun i j => by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, mvpoly_poly_le_lem_304]; exact hB i j)
  rwa [← RingHom.map_det, mvpoly_poly_le_lem_304] at h

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ WittSubspaceNs70.logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)

theorem exp_le_lem_560 (x : 𝓞 F) : max 1 (house (x : F)) = Real.exp (WittSubspaceNs70.logHeightFinrankDef_2 x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem finrank_exp_le_lem_14 (x : 𝓞 F) : house (x : F) ≤ Real.exp (WittSubspaceNs70.logHeightFinrankDef_2 x) :=
  (exp_le_lem_560 x) ▸ le_max_right _ _

theorem log_exp_le_lem_52 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp
    L) : WittSubspaceNs70.logHeightFinrankDef_2 x ≤ L := by
  unfold WittSubspaceNs70.logHeightFinrankDef_2
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)

theorem log_height_eq_zero_lem_14 : WittSubspaceNs70.logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  unfold WittSubspaceNs70.logHeightFinrankDef_2
  rw [polynomial_rings_eq_zero_lem_410, max_eq_left zero_le_one, Real.log_one]

theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : WittSubspaceNs70.logHeightFinrankDef_2 (x * y) ≤ WittSubspaceNs70.logHeightFinrankDef_2 x + WittSubspaceNs70.logHeightFinrankDef_2 y := by
  refine log_exp_le_lem_52 _ (add_nonneg (log_height_ne_zero_lem_4 x) (log_height_ne_zero_lem_4 y)) ?_
  rw [Real.exp_add]
  exact (combinatorics_graph_le_lem_2788 x y).trans (mul_le_mul (finrank_exp_le_lem_14 x) (finrank_exp_le_lem_14 y)
    (combinatorics_graph_eq_zero_lem_210 y) (Real.exp_pos _).le)

theorem abs_le_lem_486 (x : 𝓞 F) (n : ℕ) : WittSubspaceNs70.logHeightFinrankDef_2 (x ^ n) ≤ n * WittSubspaceNs70.logHeightFinrankDef_2 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact log_exp_le_lem_52 _ le_rfl (by rw [Real.exp_zero]; exact combinatorics_graph_le_lem_1738)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (polynomial_rings_le_lem_316 _ _).trans (by linarith)

theorem abs_sum_prod_le_lem_4 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : WittSubspaceNs70.logHeightFinrankDef_2 (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, WittSubspaceNs70.logHeightFinrankDef_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact log_exp_le_lem_52 _ le_rfl (by rw [Real.exp_zero]; exact combinatorics_graph_le_lem_1738)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (polynomial_rings_le_lem_316 _ _).trans (by linarith)

theorem log_le_lem_1324 (M : ℤ) : 0 ≤ Arithmetic2.artinGaloisDef M := Real.log_nonneg (le_max_left _ _)

theorem log_exp_abs_le_lem_10 (M : ℤ) : max 1 |(M : ℝ)| = Real.exp (Arithmetic2.artinGaloisDef M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem log_abs_ne_zero_lem_10 (M : ℤ) : Real.log |(M : ℝ)| ≤ Arithmetic2.artinGaloisDef M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using log_le_lem_1324 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)

theorem log_abs_le_lem_66 (M M' : ℤ) : Arithmetic2.artinGaloisDef (M * M') ≤ Arithmetic2.artinGaloisDef M + Arithmetic2.artinGaloisDef M' := by
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem mvpoly_poly_tot_deg_le_lem_210 {ι : Type} (s : Finset ι) (f : ι → ℤ) : Arithmetic2.artinGaloisDef (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, Arithmetic2.artinGaloisDef (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Arithmetic2.artinGaloisDef]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_abs_le_lem_66 _ _).trans (by linarith)

theorem exp_le_lem_666 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ Real.exp (Arithmetic2.artinGaloisDef M) :=
  (abs_exists_lem_260 M).trans ((le_max_right _ _).trans (log_exp_abs_le_lem_10 M).le)

end ExplicitBounds.WittSubspaceNs696.PolynomialRingsFieldNs
