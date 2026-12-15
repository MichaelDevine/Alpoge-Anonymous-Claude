import Proofs.WittSubspace.CoreArithmeticNs6DefsSum32

open scoped BigOperators
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial

namespace WittSubspaceNs872

section h_step_hyp_1384
variable {σ : Type}

def mvpolyPolySuppDef_64 (f : MvPolynomial σ ℤ) : ℤ := ∑ a ∈ f.support, |f.coeff a|

theorem mvpoly_poly_norm_le_lem_2 (f : MvPolynomial σ ℤ) : 0 ≤ mvpolyPolySuppDef_64 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_sum_mem_of_mvpoly_poly_lem_74 (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    mvpolyPolySuppDef_64 f = ∑ a ∈ s, |f.coeff a| :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, abs_zero]

theorem mvpoly_poly_coeff_le_lem_82 (f : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : |f.coeff a| ≤ mvpolyPolySuppDef_64 f := by
  by_cases h : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a => |f.coeff a|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact mvpoly_poly_norm_le_lem_2 f

theorem mvpoly_poly_eq_zero_lem_244 : mvpolyPolySuppDef_64 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvpolyPolySuppDef_64]

theorem abelian_heights_le_of_mvpoly_poly_lem_14 (f g : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (f + g) ≤ mvpolyPolySuppDef_64 f + mvpolyPolySuppDef_64 g := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (f + g) support_add, coeff_sum_mem_of_mvpoly_poly_lem_74 f Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_74 g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _

theorem mvpoly_poly_supp_eq_lem_42 (f : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (-f) = mvpolyPolySuppDef_64 f := by
  simp [mvpolyPolySuppDef_64, support_neg]

theorem supp_coeff_le_of_mvpoly_poly_lem_102 (f g : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (f - g) ≤ mvpolyPolySuppDef_64 f + mvpolyPolySuppDef_64 g := by
  rw [sub_eq_add_neg, ← mvpoly_poly_supp_eq_lem_42 g]
  exact abelian_heights_le_of_mvpoly_poly_lem_14 f (-g)

theorem mvpoly_poly_supp_le_lem_130 (s : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_64 (monomial s c) ≤ |c| := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem mvpoly_poly_le_lem_36 : mvpolyPolySuppDef_64 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  have h := mvpoly_poly_supp_le_lem_130 (0 : σ →₀ ℕ) (1 : ℤ)
  rwa [← C_apply, map_one, abs_one] at h

theorem sum_le_of_mvpoly_poly_lem_10 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 (g i) :=
  Finset.le_sum_of_subadditive mvpolyPolySuppDef_64 mvpoly_poly_eq_zero_lem_244.le abelian_heights_le_of_mvpoly_poly_lem_14 s g

theorem polynomial_rings_le_of_mvpoly_poly_lem_154 (f g : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (f * g) ≤ mvpolyPolySuppDef_64 f * mvpolyPolySuppDef_64 g := by
  have h : f * g = ∑ x ∈ f.support, ∑ y ∈ g.support, monomial (x + y) (f.coeff x * g.coeff y) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => monomial_mul
  rw [h, mvpolyPolySuppDef_64, mvpolyPolySuppDef_64, Finset.sum_mul]
  refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [show mvpolyPolySuppDef_64 g = ∑ y ∈ g.support, |g.coeff y| from rfl, Finset.mul_sum]
  refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  exact (mvpoly_poly_supp_le_lem_130 _ _).trans (abs_mul _ _).le

theorem witt_subspace_le_of_mvpoly_poly_lem_6 {f g : MvPolynomial σ ℤ} {a b : ℤ} (hf : mvpolyPolySuppDef_64 f ≤ a) (hg : mvpolyPolySuppDef_64 g ≤ b) :
    mvpolyPolySuppDef_64 (f * g) ≤ a * b :=
  (polynomial_rings_le_of_mvpoly_poly_lem_154 f g).trans (mul_le_mul hf hg (mvpoly_poly_norm_le_lem_2 g) ((mvpoly_poly_norm_le_lem_2 f).trans hf))

theorem polynomial_rings_le_of_mvpoly_poly_lem_56 (f : MvPolynomial σ ℤ) (n : ℕ) : mvpolyPolySuppDef_64 (f ^ n) ≤ mvpolyPolySuppDef_64 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact mvpoly_poly_le_lem_36
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_154 _ _).trans (mul_le_mul_of_nonneg_right ih (mvpoly_poly_norm_le_lem_2 f))

theorem witt_subspace_le_of_mvpoly_poly_lem_26 {f : MvPolynomial σ ℤ} {a : ℤ} (hf : mvpolyPolySuppDef_64 f ≤ a) (n : ℕ) :
    mvpolyPolySuppDef_64 (f ^ n) ≤ a ^ n :=
  (polynomial_rings_le_of_mvpoly_poly_lem_56 f n).trans (pow_le_pow_left₀ (mvpoly_poly_norm_le_lem_2 f) hf n)

theorem prod_le_of_mvpoly_poly_lem_10 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∏ i ∈ s, g i) ≤ ∏ i ∈ s, mvpolyPolySuppDef_64 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact mvpoly_poly_le_lem_36
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact witt_subspace_le_of_mvpoly_poly_lem_6 le_rfl ih

theorem tot_deg_le_of_mvpoly_poly_lem_216 {f g : MvPolynomial σ ℤ} {a b : ℕ} (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    (f * g).totalDegree ≤ a + b :=
  (totalDegree_mul f g).trans (add_le_add hf hg)

theorem tot_deg_le_of_mvpoly_poly_lem_310 {f : MvPolynomial σ ℤ} {a : ℕ} (hf : f.totalDegree ≤ a) (n : ℕ) :
    (f ^ n).totalDegree ≤ n * a :=
  (totalDegree_pow f n).trans (Nat.mul_le_mul_left n hf)

theorem combinatorics_graph_le_lem_2052 {n k : ℕ} (h : 2 * n ≤ k) : (3 : ℤ) ^ n ≤ 2 ^ k := by
  have h1 : (3 : ℤ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2 : (4 : ℤ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h3 : (2 : ℤ) ^ (2 * n) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  linarith

theorem witt_subspace_le_lem_848 {n k : ℕ} (h : 2 * n + 2 ≤ k) : (3 : ℤ) ^ n + 1 ≤ 2 ^ k := by
  have h1 := combinatorics_graph_le_lem_2052 (n := n + 1) (k := k) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have h3 : (1 : ℤ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  linarith

end h_step_hyp_1384

section CoreArithmeticNs2822
variable {r : ℕ}

theorem mvpoly_poly_weighted_homog_le_lem (l : CoreArithmeticNs2806 r) : (X l : MvPolynomial (CoreArithmeticNs2806 r) ℤ).totalDegree ≤ 1 ∧
    mvpolyPolySuppDef_64 (X l : MvPolynomial (CoreArithmeticNs2806 r) ℤ) ≤ 1 ∧
    (X l : MvPolynomial (CoreArithmeticNs2806 r) ℤ).IsWeightedHomogeneous (mvpolyPolyIdealDef r) (mvpolyPolyIdealDef r l) := by
  refine ⟨(totalDegree_X l).le, ?_, isWeightedHomogeneous_X (R := ℤ) (mvpolyPolyIdealDef r) l⟩
  have h := mvpoly_poly_supp_le_lem_130 (Finsupp.single l 1) (1 : ℤ)
  rw [abs_one] at h
  exact h

private theorem witt_subspace_prop_lem_898 {α : Type} (Q : α → Prop) {a b c : α} (ha : Q a) (hb : Q b) (hc : Q c) (j : Fin 3) :
    Q (![a, b, c] j) := by
  fin_cases j
  exacts [ha, hb, hc]

theorem weighted_homog_tot_deg_le_lem_10 (f : WittSubspaceNs76 r) : f.computable_eq_lem_10.totalDegree ≤ 1 ∧ mvpolyPolySuppDef_64 f.computable_eq_lem_10 ≤ 2 ∧
    f.computable_eq_lem_10.IsWeightedHomogeneous (mvpolyPolyIdealDef r) 1 := by
  obtain ⟨a1, a2, a3⟩ := mvpoly_poly_weighted_homog_le_lem (r := r) (.inl 0)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := mvpoly_poly_weighted_homog_le_lem (r := r) (.inl 1)
  have h_le_hyp_9558 : (X (.inl 0) : MvPolynomial (CoreArithmeticNs2806 r) ℤ).IsWeightedHomogeneous (mvpolyPolyIdealDef r) 1 := a3
  have h_mvpoly_poly_hyp_104 : (X (.inl 1) : MvPolynomial (CoreArithmeticNs2806 r) ℤ).IsWeightedHomogeneous (mvpolyPolyIdealDef r) 1 := polynomial_rings_eq_lem_3516
  exact witt_subspace_prop_lem_898 (fun g => g.totalDegree ≤ 1 ∧ mvpolyPolySuppDef_64 g ≤ 2 ∧ g.IsWeightedHomogeneous (mvpolyPolyIdealDef r) 1)
    ⟨a1, by linarith, h_le_hyp_9558⟩ ⟨mvpoly_poly_eq_lem_1986, by linarith, h_mvpoly_poly_hyp_104⟩
    ⟨(totalDegree_add _ _).trans (max_le a1 mvpoly_poly_eq_lem_1986), (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans (by linarith), h_le_hyp_9558.add h_mvpoly_poly_hyp_104⟩ f.matrixDef_10

theorem weighted_homog_tot_deg_le_lem_8 (f : WittSubspaceNs76 r) : f.snd.totalDegree ≤ 1 ∧ mvpolyPolySuppDef_64 f.snd ≤ 1 ∧
    f.snd.IsWeightedHomogeneous (mvpolyPolyIdealDef r) 1 := by
  obtain ⟨a1, a2, a3⟩ := mvpoly_poly_weighted_homog_le_lem (r := r) (.inl 0)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := mvpoly_poly_weighted_homog_le_lem (r := r) (.inl 1)
  have h_le_hyp_9558 : (X (.inl 0) : MvPolynomial (CoreArithmeticNs2806 r) ℤ).IsWeightedHomogeneous (mvpolyPolyIdealDef r) 1 := a3
  have h_mvpoly_poly_hyp_104 : (X (.inl 1) : MvPolynomial (CoreArithmeticNs2806 r) ℤ).IsWeightedHomogeneous (mvpolyPolyIdealDef r) 1 := polynomial_rings_eq_lem_3516
  exact witt_subspace_prop_lem_898 (fun g => g.totalDegree ≤ 1 ∧ mvpolyPolySuppDef_64 g ≤ 1 ∧ g.IsWeightedHomogeneous (mvpolyPolyIdealDef r) 1)
    ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, h_mvpoly_poly_hyp_104⟩ ⟨a1, a2, h_le_hyp_9558⟩ ⟨a1, a2, h_le_hyp_9558⟩ f.matrixDef_10

theorem weighted_homog_tot_deg_le_lem_4 (f : WittSubspaceNs76 r) (i : Fin 5) : (f.coreArithmeticDef_646 i).totalDegree ≤ 1 ∧ mvpolyPolySuppDef_64 (f.coreArithmeticDef_646 i) ≤ 1 ∧
    (f.coreArithmeticDef_646 i).IsWeightedHomogeneous (mvpolyPolyIdealDef r) (f.mvpolyPolyIdealDef i) :=
  mvpoly_poly_weighted_homog_le_lem (.inr (f, i))

theorem witt_subspace_lt_lem_22 (f : WittSubspaceNs76 r) : f.mvpolyPolyIdealDef 3 = 7 := by
  cases f <;> rfl

theorem weighted_homog_tot_deg_le_lem_2 (f : WittSubspaceNs76 r) : f.mvpolyPolyIdealDef 4 = 7 := by
  cases f <;> rfl

theorem log_norm_abs_exists_lem_2 (f : WittSubspaceNs76 r) : f.tensor_liouville_prop_lem_2.totalDegree ≤ 1 ∧ mvpolyPolySuppDef_64 f.tensor_liouville_prop_lem_2 ≤ 1 ∧
    f.tensor_liouville_prop_lem_2.IsWeightedHomogeneous (mvpolyPolyIdealDef r) (if f.shift then 7 else 0) := by
  unfold WittSubspaceNs76.tensor_liouville_prop_lem_2
  split_ifs
  · have h := weighted_homog_tot_deg_le_lem_4 f 3
    rw [witt_subspace_lt_lem_22] at h
    exact h
  · exact ⟨by simp, mvpoly_poly_le_lem_36, isWeightedHomogeneous_one ℤ _⟩

theorem weighted_homog_tot_deg_le_lem (f : WittSubspaceNs76 r) : f.top.totalDegree ≤ 2 ∧ mvpolyPolySuppDef_64 f.top ≤ 3 ∧
    f.top.IsWeightedHomogeneous (mvpolyPolyIdealDef r) (if f.shift then 8 else 1) := by
  obtain ⟨a1, a2, a3⟩ := weighted_homog_tot_deg_le_lem_10 f
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := weighted_homog_tot_deg_le_lem_8 f
  unfold WittSubspaceNs76.top
  split_ifs
  · obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := weighted_homog_tot_deg_le_lem_4 f 3
    obtain ⟨d1, d2, d3⟩ := weighted_homog_tot_deg_le_lem_4 f 4
    rw [witt_subspace_lt_lem_22] at matrix_linear_eq_lem_12938
    rw [weighted_homog_tot_deg_le_lem_2] at d3
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_, (matrix_linear_eq_lem_12938.mul a3).sub (d3.mul polynomial_rings_eq_lem_3516)⟩
    · exact tot_deg_le_of_mvpoly_poly_lem_216 c1 a1
    · exact tot_deg_le_of_mvpoly_poly_lem_216 d1 mvpoly_poly_eq_lem_1986
    · have h1 := witt_subspace_le_of_mvpoly_poly_lem_6 c2 a2
      have h2 := witt_subspace_le_of_mvpoly_poly_lem_6 d2 polynomial_rings_eq_lem_4406
      exact (supp_coeff_le_of_mvpoly_poly_lem_102 _ _).trans (by linarith)
  · exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3⟩

theorem weighted_homog_tot_deg_le_lem_6 (f : WittSubspaceNs76 r) (s : Fin 6) : (f.sum_eq_lem_32 s).totalDegree ≤ 2 ∧ mvpolyPolySuppDef_64 (f.sum_eq_lem_32 s) ≤ 3 ∧
    (f.sum_eq_lem_32 s).IsWeightedHomogeneous (mvpolyPolyIdealDef r) (f.polynomialRingsDef_520 s) := by
  have core_arithmetic_eq_lem_20546 : ∀ {g : MvPolynomial (CoreArithmeticNs2806 r) ℤ} {m a : ℕ} {b : ℤ}, a ≤ 2 → b ≤ 3 →
      g.totalDegree ≤ a ∧ mvpolyPolySuppDef_64 g ≤ b ∧ g.IsWeightedHomogeneous (mvpolyPolyIdealDef r) m →
      g.totalDegree ≤ 2 ∧ mvpolyPolySuppDef_64 g ≤ 3 ∧ g.IsWeightedHomogeneous (mvpolyPolyIdealDef r) m :=
    fun ha hb h => ⟨h.1.trans ha, h.2.1.trans hb, h.2.2⟩
  fin_cases s
  exacts [core_arithmetic_eq_lem_20546 (by norm_num) (by norm_num) (weighted_homog_tot_deg_le_lem_10 f), core_arithmetic_eq_lem_20546 (by norm_num) (by norm_num) (weighted_homog_tot_deg_le_lem_8 f),
    core_arithmetic_eq_lem_20546 (by norm_num) (by norm_num) (weighted_homog_tot_deg_le_lem f), core_arithmetic_eq_lem_20546 (by norm_num) (by norm_num) (weighted_homog_tot_deg_le_lem_4 f 0),
    core_arithmetic_eq_lem_20546 (by norm_num) (by norm_num) (weighted_homog_tot_deg_le_lem_4 f 1), core_arithmetic_eq_lem_20546 (by norm_num) (by norm_num) (weighted_homog_tot_deg_le_lem_4 f 2)]

theorem witt_subspace_le_lem_716 (f : WittSubspaceNs76 r) : 1 ≤ f.e ∧ f.e ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, e', _⟩ | _
  · have := e'.isLt
    show 1 ≤ (e' : ℕ) + 1 ∧ (e' : ℕ) + 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show 1 ≤ 1 ∧ 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem witt_subspace_le_lem_78 (f : WittSubspaceNs76 r) : f.k ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, _, k'⟩ | _
  · have := k'.isLt
    show (k' : ℕ) ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show r ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem witt_subspace_le_lem_672 (f : WittSubspaceNs76 r) (i : Fin 5) : 0 < f.mvpolyPolyIdealDef i ∧ f.mvpolyPolyIdealDef i ≤ 41 * (r + 1) ^ 3 := by
  have he := witt_subspace_le_lem_716 f
  have hk := witt_subspace_le_lem_78 f
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with x | x <;> fin_cases i <;> simp [WittSubspaceNs76.mvpolyPolyIdealDef] at he hk ⊢ <;> omega

theorem witt_subspace_le_lem_660 (f : WittSubspaceNs76 r) (s : Fin 6) : f.polynomialRingsDef_520 s ≤ 41 * (r + 1) ^ 3 := by
  have h0 := witt_subspace_le_lem_672 f 0
  have h1 := witt_subspace_le_lem_672 f 1
  have h2 := witt_subspace_le_lem_672 f 2
  have hM : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  fin_cases s <;> simp [WittSubspaceNs76.polynomialRingsDef_520] <;> (try split_ifs) <;> omega

theorem witt_subspace_eq_lem_1344 (f : WittSubspaceNs76 r) :
    f.k * f.mvpolyPolyIdealDef 0 + f.e * (f.mvpolyPolyIdealDef 1 + ((if f.shift then 7 else 0) + 1)) =
      f.e * (f.mvpolyPolyIdealDef 2 + if f.shift then 8 else 1) := by
  rcases f with ⟨_, sh, _, _⟩ | _
  · cases sh <;> simp [WittSubspaceNs76.mvpolyPolyIdealDef, WittSubspaceNs76.e, WittSubspaceNs76.k, WittSubspaceNs76.shift] <;> ring
  · simp [WittSubspaceNs76.mvpolyPolyIdealDef, WittSubspaceNs76.e, WittSubspaceNs76.k, WittSubspaceNs76.shift]

theorem weighted_homog_eq_lem_28 (f : WittSubspaceNs76 r) : f.lead.IsWeightedHomogeneous (mvpolyPolyIdealDef r) f.wittSubspaceDef_44 := by
  obtain ⟨_, _, wittMvpolyPolyDef_84⟩ := log_norm_abs_exists_lem_2 f
  obtain ⟨_, _, convexMeasureDef_106⟩ := weighted_homog_tot_deg_le_lem_4 f 2
  obtain ⟨_, _, matrix_linear_le_lem_2088⟩ := weighted_homog_tot_deg_le_lem f
  have h := ((wittMvpolyPolyDef_84.pow 2).mul (convexMeasureDef_106.pow f.e)).mul (matrix_linear_le_lem_2088.pow (f.e - 1))
  have hfw : f.polynomialRingsDef_520 2 = if f.shift then 8 else 1 := rfl
  have hw : 2 • (if f.shift then 7 else 0) + f.e • f.mvpolyPolyIdealDef 2 + (f.e - 1) • (if f.shift then 8 else 1) =
      f.wittSubspaceDef_44 := by
    unfold WittSubspaceNs76.wittSubspaceDef_44
    rw [hfw]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  rw [hw] at h
  exact h

end CoreArithmeticNs2822

end WittSubspaceNs872

end Arithmetic2.Flat.CoreArithmeticNs6
