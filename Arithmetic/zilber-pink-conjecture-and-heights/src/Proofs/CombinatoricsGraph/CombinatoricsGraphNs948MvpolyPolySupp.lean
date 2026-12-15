import Mathlib
import Proofs.ArtinGalois.CombinatoricsGraphNs948MvpolyPolyStruct30
set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open MvPolynomial

section
variable {σ : Type} [DecidableEq σ]

def mvpolyPolySuppDef_98 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : ℝ := ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖

theorem coeff_norm_mem_of_mvpoly_poly_lem (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ)) (h : p.support ⊆ S) :
    mvpolyPolySuppDef_98 τ p = ∑ μ ∈ S, ‖τ (p.coeff μ)‖ :=
  Finset.sum_subset h fun μ _ hμ => by rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero, norm_zero]

theorem mvpoly_poly_eq_zero_lem_166 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : 0 ≤ mvpolyPolySuppDef_98 τ p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem mvpoly_poly_eq_zero_lem_78 (τ : ℂ ≃+* ℂ) : mvpolyPolySuppDef_98 τ (0 : MvPolynomial σ ℂ) = 0 := by
  simp [mvpolyPolySuppDef_98]

theorem mvpoly_poly_supp_le_lem_162 (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : mvpolyPolySuppDef_98 τ (p + q) ≤ mvpolyPolySuppDef_98 τ p + mvpolyPolySuppDef_98 τ q := by
  rw [coeff_norm_mem_of_mvpoly_poly_lem τ (p + q) _ MvPolynomial.support_add, coeff_norm_mem_of_mvpoly_poly_lem τ p _ Finset.subset_union_left,
    coeff_norm_mem_of_mvpoly_poly_lem τ q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_add, map_add]
  exact norm_add_le _ _

theorem mvpoly_poly_supp_le_lem_96 (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : mvpolyPolySuppDef_98 τ (-p) = mvpolyPolySuppDef_98 τ p := by
  simp [mvpolyPolySuppDef_98, MvPolynomial.support_neg]

theorem mvpoly_poly_sum_le_lem_12 (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : mvpolyPolySuppDef_98 τ (p - q) ≤ mvpolyPolySuppDef_98 τ p + mvpolyPolySuppDef_98 τ q := by
  rw [sub_eq_add_neg, ← mvpoly_poly_supp_le_lem_96 τ q]; exact mvpoly_poly_supp_le_lem_162 τ p (-q)

theorem sum_le_of_mvpoly_poly_lem_56 {ι : Type} (τ : ℂ ≃+* ℂ) (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    mvpolyPolySuppDef_98 τ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyPolySuppDef_98 τ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_eq_zero_lem_78]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvpoly_poly_supp_le_lem_162 τ _ _).trans (add_le_add le_rfl ih)

theorem mvpoly_poly_supp_le_lem_22 (τ : ℂ ≃+* ℂ) (c : ℂ) (p : MvPolynomial σ ℂ) : mvpolyPolySuppDef_98 τ (c • p) ≤ ‖τ c‖ * mvpolyPolySuppDef_98 τ p := by
  rw [coeff_norm_mem_of_mvpoly_poly_lem τ (c • p) p.support MvPolynomial.support_smul, mvpolyPolySuppDef_98, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun μ _ => ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul, norm_mul]

theorem norm_le_of_mvpoly_poly_lem_8 (τ : ℂ ≃+* ℂ) (n : ℕ) (p : MvPolynomial σ ℂ) : mvpolyPolySuppDef_98 τ (n • p) ≤ n * mvpolyPolySuppDef_98 τ p := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  refine (mvpoly_poly_supp_le_lem_22 τ _ p).trans (le_of_eq ?_)
  rw [map_natCast, Complex.norm_natCast]

theorem mvpoly_poly_supp_le_lem_34 (τ : ℂ ≃+* ℂ) (μ : σ →₀ ℕ) (c : ℂ) : mvpolyPolySuppDef_98 τ (monomial μ c) ≤ ‖τ c‖ := by
  rw [coeff_norm_mem_of_mvpoly_poly_lem τ _ {μ} MvPolynomial.support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem supp_coeff_le_of_mvpoly_poly_lem_14 (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : mvpolyPolySuppDef_98 τ (p * q) ≤ mvpolyPolySuppDef_98 τ p * mvpolyPolySuppDef_98 τ q := by
  have h : p * q = ∑ α ∈ p.support, ∑ β ∈ q.support, monomial (α + β) (p.coeff α * q.coeff β) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  have e : mvpolyPolySuppDef_98 τ p * mvpolyPolySuppDef_98 τ q = ∑ α ∈ p.support, ∑ β ∈ q.support, ‖τ (p.coeff α)‖ * ‖τ (q.coeff β)‖ := by
    unfold mvpolyPolySuppDef_98; rw [Finset.sum_mul_sum]
  rw [h, e]
  refine (sum_le_of_mvpoly_poly_lem_56 τ _ _).trans (Finset.sum_le_sum fun α _ => (sum_le_of_mvpoly_poly_lem_56 τ _ _).trans (Finset.sum_le_sum fun β _ => ?_))
  refine (mvpoly_poly_supp_le_lem_34 τ _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul]

theorem deriv_supp_mem_of_mvpoly_poly_lem_6 (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i p = ∑ α ∈ p.support, monomial (α - Finsupp.single i 1) (p.coeff α * α i) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp only [MvPolynomial.pderiv_monomial]

theorem deriv_le_of_mvpoly_poly_lem (τ : ℂ ≃+* ℂ) (i : σ) (p : MvPolynomial σ ℂ) (D : ℕ) (hD : ∀ μ ∈ p.support, μ.degree ≤ D) :
    mvpolyPolySuppDef_98 τ (pderiv i p) ≤ D * mvpolyPolySuppDef_98 τ p := by
  have e : (D : ℝ) * mvpolyPolySuppDef_98 τ p = ∑ α ∈ p.support, D * ‖τ (p.coeff α)‖ := by unfold mvpolyPolySuppDef_98; rw [Finset.mul_sum]
  rw [deriv_supp_mem_of_mvpoly_poly_lem_6, e]
  refine (sum_le_of_mvpoly_poly_lem_56 τ _ _).trans (Finset.sum_le_sum fun α hα => (mvpoly_poly_supp_le_lem_34 τ _ _).trans ?_)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finsupp.le_degree i α).trans (hD α hα)) (norm_nonneg _)

def IsMvpolyPolySuppMemPred (p : MvPolynomial σ ℂ) (t N : ℕ) : Prop := ∀ μ ∈ p.support, μ.degree + t = N

theorem mvpoly_poly_eq_lem_2058 (t N : ℕ) : IsMvpolyPolySuppMemPred (0 : MvPolynomial σ ℂ) t N := by
  intro μ h; simp at h

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_28 {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : IsMvpolyPolySuppMemPred p t N) (hq : IsMvpolyPolySuppMemPred q t N) :
    IsMvpolyPolySuppMemPred (p + q) t N := fun μ h => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h | h
  exacts [hp μ h, hq μ h]

theorem mvpoly_poly_supp_eq_lem_34 {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : IsMvpolyPolySuppMemPred p t N) : IsMvpolyPolySuppMemPred (-p) t N := fun μ h =>
  hp μ (by rwa [MvPolynomial.support_neg] at h)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_76 {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : IsMvpolyPolySuppMemPred p t N) (hq : IsMvpolyPolySuppMemPred q t N) :
    IsMvpolyPolySuppMemPred (p - q) t N := by
  rw [sub_eq_add_neg]; exact combinatorics_graph_prop_of_mvpoly_poly_lem_28 hp (mvpoly_poly_supp_eq_lem_34 hq)

theorem sum_mem_of_mvpoly_poly_lem_52 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) {t N : ℕ} (h : ∀ j ∈ s, IsMvpolyPolySuppMemPred (f j) t N) :
    IsMvpolyPolySuppMemPred (∑ j ∈ s, f j) t N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_2058 (σ := σ) t N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact combinatorics_graph_prop_of_mvpoly_poly_lem_28 (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mvpoly_poly_supp_eq_lem_6 (n : ℕ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : IsMvpolyPolySuppMemPred p t N) : IsMvpolyPolySuppMemPred (n • p) t N := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]; exact fun μ h => hp μ (MvPolynomial.support_smul h)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_104 {p q : MvPolynomial σ ℂ} {t₁ N₁ t₂ N₂ : ℕ} (hp : IsMvpolyPolySuppMemPred p t₁ N₁) (hq : IsMvpolyPolySuppMemPred q t₂ N₂) :
    IsMvpolyPolySuppMemPred (p * q) (t₁ + t₂) (N₁ + N₂) := fun μ h => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q h)
  have h1 := hp a ha; have h2 := hq b hb; rw [map_add]; omega

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_154 {p : MvPolynomial σ ℂ} {t N t' N' : ℕ} (hp : IsMvpolyPolySuppMemPred p t N) (h : ∀ s, s + t = N → s + t' = N') :
    IsMvpolyPolySuppMemPred p t' N' := fun μ hμ => h _ (hp μ hμ)

theorem supp_mem_of_mvpoly_poly_lem_8 (i : σ) (p : MvPolynomial σ ℂ) (ν : σ →₀ ℕ) (h : ν ∈ (pderiv i p).support) :
    ν + Finsupp.single i 1 ∈ p.support := by
  rw [MvPolynomial.mem_support_iff, deriv_supp_mem_of_mvpoly_poly_lem_6, MvPolynomial.coeff_sum] at h
  obtain ⟨α, hα, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_monomial] at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with he
  · have h1 : α i ≠ 0 := by intro h0; apply coeff_ne_zero_of_val_lem; simp [h0]
    have h2 : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h1)
    rw [← he, tsub_add_cancel_of_le h2]; exact hα
  · exact absurd rfl coeff_ne_zero_of_val_lem

theorem deriv_eq_of_mvpoly_poly_lem_208 (i : σ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : IsMvpolyPolySuppMemPred p t N) : IsMvpolyPolySuppMemPred (pderiv i p) (t + 1) N :=
  fun ν h => by
  have := hp _ (supp_mem_of_mvpoly_poly_lem_8 i p ν h); rw [map_add, Finsupp.degree_single] at this; omega

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_28 (p : MvPolynomial σ ℂ) (D : ℕ) (h : p.IsHomogeneous D) : IsMvpolyPolySuppMemPred p 0 D := by
  intro μ hμ
  have := h (MvPolynomial.mem_support_iff.mp hμ)
  rw [add_zero, Finsupp.degree_eq_weight_one]; exact this

def IsMvpolyPolyCoeffMemPred (S : Subring ℂ) (p : MvPolynomial σ ℂ) : Prop := ∀ μ, p.coeff μ ∈ S

theorem mvpoly_poly_coeff_eq_lem_184 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : IsMvpolyPolyCoeffMemPred S p) (hq : IsMvpolyPolyCoeffMemPred S q) : IsMvpolyPolyCoeffMemPred S (p + q) :=
  fun μ => by rw [MvPolynomial.coeff_add]; exact add_mem (hp μ) (hq μ)

theorem mvpoly_poly_coeff_eq_lem_114 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : IsMvpolyPolyCoeffMemPred S p) (hq : IsMvpolyPolyCoeffMemPred S q) : IsMvpolyPolyCoeffMemPred S (p - q) :=
  fun μ => by rw [coeff_sub]; exact sub_mem (hp μ) (hq μ)

theorem mvpoly_poly_coeff_mem_lem_32 {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : IsMvpolyPolyCoeffMemPred S p) (hq : IsMvpolyPolyCoeffMemPred S q) : IsMvpolyPolyCoeffMemPred S (p * q) :=
  fun μ => by rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem sum_mem_of_mvpoly_poly_lem_40 {S : Subring ℂ} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) (h : ∀ j ∈ s, IsMvpolyPolyCoeffMemPred S (f j)) :
    IsMvpolyPolyCoeffMemPred S (∑ j ∈ s, f j) := fun μ => by
  rw [coeff_sum]; exact sum_mem fun j hj => h j hj μ

theorem mvpoly_poly_deriv_eq_lem_180 {S : Subring ℂ} (n : ℕ) {p : MvPolynomial σ ℂ} (hp : IsMvpolyPolyCoeffMemPred S p) : IsMvpolyPolyCoeffMemPred S (n • p) := fun μ => by
  rw [← Nat.cast_smul_eq_nsmul ℂ, coeff_smul, smul_eq_mul]; exact mul_mem (natCast_mem S n) (hp μ)

theorem mvpoly_poly_deriv_eq_lem_262 {S : Subring ℂ} (i : σ) {p : MvPolynomial σ ℂ} (hp : IsMvpolyPolyCoeffMemPred S p) : IsMvpolyPolyCoeffMemPred S (pderiv i p) :=
  fun μ => by
  rw [deriv_supp_mem_of_mvpoly_poly_lem_6, coeff_sum]
  refine sum_mem fun α _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact mul_mem (hp α) (natCast_mem S _)
  · exact zero_mem S

theorem deriv_eq_of_mvpoly_poly_lem_58 {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (D : Derivation ℂ R R) (i : σ) (u : R)
    (hD : ∀ j, D (x j) = if j = i then u else 0) (p : MvPolynomial σ ℂ) :
    D (aeval x p) = aeval x (pderiv i p) * u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | mul_X p j hp =>
    have e1 : D (aeval x (p * X j)) = aeval x p * D (x j) + x j * D (aeval x p) := by
      rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : pderiv i (p * X j) = p * pderiv i (X j) + X j * pderiv i p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [e1, e2, hp, hD, pderiv_X]
    by_cases h : j = i
    · subst h; rw [if_pos rfl]; simp only [Pi.single_eq_same, map_add, map_mul, map_one, aeval_X]; ring
    · rw [if_neg h]; simp only [Pi.single_eq_of_ne h, map_add, map_mul, map_zero, aeval_X]; ring

theorem mvpoly_poly_supp_le_lem_124 [Fintype σ] (z : σ → ℂ) (α : σ →₀ ℕ) : ‖∏ i ∈ α.support, z i ^ α i‖ ≤ ‖z‖ ^ α.degree := by
  rw [norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _

theorem norm_le_of_mvpoly_poly_lem_32 [Fintype σ] {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (p : MvPolynomial σ ℂ) (t N : ℕ) (hp : IsMvpolyPolySuppMemPred p t N) :
    ‖χ (aeval x p)‖ * ‖χ ∘ x‖ ^ t ≤ mvpolyPolySuppDef_98 τ p * ‖χ ∘ x‖ ^ N := by
  have e : mvpolyPolySuppDef_98 τ p * ‖χ ∘ x‖ ^ N = ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖ * ‖χ ∘ x‖ ^ N := by
    unfold mvpolyPolySuppDef_98; rw [Finset.sum_mul]
  rw [e]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [aeval_monomial, map_mul, hχ, Finsupp.prod, map_prod, norm_mul, mul_assoc, ← hp μ hμ, pow_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  simp only [map_pow]
  exact mvpoly_poly_supp_le_lem_124 (χ ∘ x) μ

theorem card_abs_sum_le_lem_6 [Fintype σ] (l : List σ) : ∑ i, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem card_prod_le_lem_34 [Fintype σ] (l : List σ) :
    l.length.factorial ≤ Fintype.card σ ^ l.length * ∏ i, (l.count i).factorial := by
  have h1 := Nat.multinomial_spec (Finset.univ : Finset σ) (fun i => l.count i)
  rw [card_abs_sum_le_lem_6] at h1
  have h2 : Nat.multinomial Finset.univ (fun i => l.count i) ≤ Fintype.card σ ^ l.length := by
    have h3 := Finset.sum_pow_eq_sum_piAntidiag (R := ℕ) (Finset.univ : Finset σ) (fun _ => 1) l.length
    simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    rw [h3]
    exact Finset.single_le_sum (f := fun k => Nat.multinomial Finset.univ k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_piAntidiag.mpr ⟨card_abs_sum_le_lem_6 l, fun i _ => Finset.mem_univ i⟩)
  rw [← h1, mul_comm]; exact Nat.mul_le_mul_right _ h2

theorem card_supp_le_of_mvpoly_poly_lem_14 [Fintype σ] (p : MvPolynomial σ ℂ) (D : ℕ) (hp : IsMvpolyPolySuppMemPred p 0 D) :
    p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  have : p.support.card ≤ (Finset.univ : Finset (σ → Fin (D + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun μ i => ⟨min (μ i) D, Nat.lt_succ_of_le (min_le_right _ _)⟩)
      (by intro a _; simp) ?_
    intro μ hμ ν hν h
    ext i
    have h1 : min (μ i) D = min (ν i) D := congrArg Fin.val (congrFun h i)
    have h_step_hyp_31552 : μ i ≤ D := (Finsupp.le_degree i μ).trans (by have := hp μ hμ; omega)
    have h_step_hyp_9526 : ν i ≤ D := (Finsupp.le_degree i ν).trans (by have := hp ν hν; omega)
    rwa [min_eq_left h_step_hyp_31552, min_eq_left h_step_hyp_9526] at h1
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

end

theorem exp_le_lem_490 (n k F e : ℕ) (β L T : ℝ) (hF : 0 < F) (h_le_hyp_9768 : (n.factorial : ℝ) ≤ (e + 1 : ℝ) ^ n * F)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hT : 1 ≤ T) (hq : β * (e + 1) * Real.exp 1 ≤ Real.exp T) :
    (β * (k + n + L)) ^ n / F ≤ Real.exp (L + (k + n) * T) := by
  have hx : 0 ≤ (k + n + L : ℝ) := by positivity
  have h1 : (k + n + L : ℝ) ^ n ≤ Real.exp (k + n + L) * n.factorial := by
    have := Real.pow_div_factorial_le_exp _ hx n
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_iff₀ (by exact_mod_cast hF)]
  calc (β * (k + n + L)) ^ n = β ^ n * (k + n + L) ^ n := mul_pow _ _ _
    _ ≤ β ^ n * (Real.exp (k + n + L) * n.factorial) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ n)
    _ ≤ β ^ n * (Real.exp (k + n + L) * ((e + 1) ^ n * F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_hyp_9768 (Real.exp_pos _).le) (pow_nonneg hβ n)
    _ = (β * (e + 1) * Real.exp 1) ^ n * Real.exp (k + L) * F := by
        rw [mul_pow, mul_pow, show (k + n + L : ℝ) = n * 1 + (k + L) by ring, Real.exp_add, Real.exp_nat_mul]; ring
    _ ≤ Real.exp T ^ n * Real.exp (k + L) * F := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hq n
    _ = Real.exp (n * T + (k + L)) * F := by rw [Real.exp_add (n * T) (k + L), Real.exp_nat_mul]
    _ ≤ Real.exp (L + (k + n) * T) * F := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hT)]

theorem exp_le_lem_376 (e d : ℕ) (Y MatrixLinearNs2194 : ℝ) (hY : (d + 2 : ℝ) ≤ Y) (h_ne_zero_hyp_1368 : 0 ≤ MatrixLinearNs2194) (hA : MatrixLinearNs2194 ≤ (d + 2 : ℝ) ^ (e + 1)) :
    ((2 * d + 1) * (MatrixLinearNs2194 * Real.exp Y) + 1) * (e + 1) * Real.exp 1 ≤ Real.exp (Y ^ (2 * e + 5)) := by
  set E := Real.exp Y with hE
  have h_mem_hyp_2592 : (2 : ℝ) ≤ Y := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hYE : Y + 1 ≤ E := Real.add_one_le_exp Y
  have val_fld_1674 : (2 : ℝ) ≤ E := by linarith
  have h_step_hyp_4904 : 0 ≤ E := by linarith
  have he1 : Real.exp 1 ≤ E := Real.exp_le_exp.mpr (by linarith)
  have h_le_hyp_5056 : (e + 1 : ℝ) ≤ E ^ e := by
    have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    have h2 : ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) val_fld_1674 e)
  have h_prod_ne_zero_hyp_6 : 0 ≤ Y ^ (e + 1) * E := by positivity
  have hB : (2 * d + 1) * (MatrixLinearNs2194 * E) + 1 ≤ 2 * Y ^ (e + 2) * E := by
    have h1 : MatrixLinearNs2194 * E ≤ Y ^ (e + 1) * E :=
      mul_le_mul_of_nonneg_right (hA.trans (pow_le_pow_left₀ (by positivity) hY _)) h_step_hyp_4904
    have h2 : 1 ≤ Y ^ (e + 1) * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    have h3 : (2 * d + 2 : ℝ) ≤ 2 * Y := by linarith
    calc (2 * d + 1) * (MatrixLinearNs2194 * E) + 1 ≤ (2 * d + 1) * (Y ^ (e + 1) * E) + Y ^ (e + 1) * E :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      _ = (2 * d + 2) * (Y ^ (e + 1) * E) := by ring
      _ ≤ 2 * Y * (Y ^ (e + 1) * E) := mul_le_mul_of_nonneg_right h3 h_prod_ne_zero_hyp_6
      _ = 2 * Y ^ (e + 2) * E := by ring
  have prop_fld_1074 : Y ^ (e + 2) ≤ E ^ (e + 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have matrixLinearDef_1242 : ((2 * e + 5 : ℕ) : ℝ) * Y ≤ Y ^ (2 * e + 5) := by
    have h1 : 2 * e + 5 ≤ 2 ^ (2 * e + 4) := Nat.lt_two_pow_self
    have h2 : ((2 * e + 5 : ℕ) : ℝ) ≤ ((2 ^ (2 * e + 4) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    have h3 : (2 : ℝ) ^ (2 * e + 4) ≤ Y ^ (2 * e + 4) := pow_le_pow_left₀ (by norm_num) h_mem_hyp_2592 _
    rw [pow_succ]
    nlinarith
  calc ((2 * d + 1) * (MatrixLinearNs2194 * E) + 1) * (e + 1) * Real.exp 1 ≤ (2 * Y ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul (mul_le_mul hB h_le_hyp_5056 (by positivity) (by positivity)) he1 (Real.exp_pos _).le (by positivity)
    _ ≤ (E * E ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) h_step_hyp_4904
        exact mul_le_mul_of_nonneg_right (mul_le_mul val_fld_1674 prop_fld_1074 (by positivity) h_step_hyp_4904) h_step_hyp_4904
    _ = E ^ (2 * e + 5) := by ring
    _ = Real.exp (((2 * e + 5 : ℕ) : ℝ) * Y) := by rw [hE, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Y ^ (2 * e + 5)) := Real.exp_le_exp.mpr matrixLinearDef_1242

theorem norm_le_lem_206 (z : ℂ) (hz : IsIntegral ℚ z) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ B := by
  have hn : ∀ a ∈ ((minpoly ℚ z).aroots ℂ).map (‖·‖), (0 : ℝ) ≤ a := by
    intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact norm_nonneg _
  refine ⟨(((minpoly ℚ z).aroots ℂ).map (‖·‖)).sum, Multiset.sum_nonneg hn, fun τ => ?_⟩
  have hr : τ z ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hz, ?_⟩
    have := Polynomial.aeval_algHom_apply (τ.toRingHom.toRatAlgHom) z (minpoly ℚ z)
    rw [minpoly.aeval, map_zero] at this
    exact this
  exact Multiset.single_le_sum hn _ (Multiset.mem_map_of_mem _ hr)

theorem combinatorics_graph_le_of_mvpoly_poly_lem_28 {σ : Type} [DecidableEq σ] (q : MvPolynomial σ ℂ) (hq : ∀ μ, IsIntegral ℚ (q.coeff μ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ ≃+* ℂ, mvpolyPolySuppDef_98 τ q ≤ M := by
  choose B hB0 hB using fun μ => norm_le_lem_206 (q.coeff μ) (hq μ)
  exact ⟨∑ μ ∈ q.support, B μ, Finset.sum_nonneg fun μ _ => hB0 μ,
    fun τ => by unfold mvpolyPolySuppDef_98; exact Finset.sum_le_sum fun μ _ => hB μ τ⟩

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}

def mvpolyPolySumDef_18 (x : σ → R) (φ : Fin m → R) (P : Fin m → MvPolynomial σ ℂ) : R := ∑ b, aeval x (P b) * φ b

def mvpolyPolyMvpolyDef_366 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (i : σ) (n : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) : Fin m → MvPolynomial σ ℂ :=
  fun b => pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b - n • (pderiv i 𝔇 * P b)

def mvpolyPolyDef_628 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (P₀ : Fin m → MvPolynomial σ ℂ) :
    List σ → Fin m → MvPolynomial σ ℂ
  | [] => P₀
  | i :: l => mvpolyPolyMvpolyDef_366 𝔇 Q i l.length (mvpolyPolyDef_628 𝔇 Q P₀ l)

def IsMvpolyPolyDerivEqZeroPred (τ : ℂ ≃+* ℂ) (P : Fin m → MvPolynomial σ ℂ) : ℝ := ∑ b, mvpolyPolySuppDef_98 τ (P b)

theorem deriv_eq_of_mvpoly_poly_lem_88 (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = mvpolyPolySumDef_18 x φ (Q i a)) (i : σ) (n : ℕ) (P : Fin m → MvPolynomial σ ℂ) :
    mvpolyPolySumDef_18 x φ (mvpolyPolyMvpolyDef_366 𝔇 Q i n P) = δ i (mvpolyPolySumDef_18 x φ P) - ((n : R) * aeval x (pderiv i 𝔇)) * mvpolyPolySumDef_18 x φ P := by
  have hD : ∀ j, δ i (x j) = if j = i then aeval x 𝔇 else 0 := by
    intro j; split_ifs with h
    · subst h; exact hxi j
    · exact hxl i j h
  have hc := deriv_eq_of_mvpoly_poly_lem_58 x (δ i) i (aeval x 𝔇) hD
  have h1 : δ i (mvpolyPolySumDef_18 x φ P) = ∑ b, aeval x (pderiv i (P b) * 𝔇) * φ b + ∑ b, aeval x (∑ a, P a * Q i a b) * φ b := by
    have e1 : δ i (mvpolyPolySumDef_18 x φ P) = ∑ b, (aeval x (P b) * mvpolyPolySumDef_18 x φ (Q i b) + φ b * (aeval x (pderiv i (P b)) * aeval x 𝔇)) := by
      unfold mvpolyPolySumDef_18
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, hQ]
      rfl
    rw [e1, Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    · unfold mvpolyPolySumDef_18
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
  have h2 : ((n : R) * aeval x (pderiv i 𝔇)) * mvpolyPolySumDef_18 x φ P = ∑ b, aeval x (n • (pderiv i 𝔇 * P b)) * φ b := by
    unfold mvpolyPolySumDef_18
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_nsmul, map_mul, nsmul_eq_mul]; ring
  rw [h1, h2]
  unfold mvpolyPolySumDef_18 mvpolyPolyMvpolyDef_366
  simp only [map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_18 (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = mvpolyPolySumDef_18 x φ (Q i a)) (P₀ : Fin m → MvPolynomial σ ℂ) (l : List σ) :
    mvpolyPolySumDef_18 x φ (mvpolyPolyDef_628 𝔇 Q P₀ l) = CombinatoricsGraphNs300 x δ 𝔇 l (mvpolyPolySumDef_18 x φ P₀) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [mvpolyPolyDef_628, deriv_eq_of_mvpoly_poly_lem_88 x δ 𝔇 φ Q hxi hxl hQ, ih]
    simp only [CombinatoricsGraphNs300, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_50 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (h_ideal_hyp_14 : IsMvpolyPolySuppMemPred 𝔇 0 (d + 1)) (h_step_hyp_16638 : ∀ i a b, IsMvpolyPolySuppMemPred (Q i a b) (κ b) (κ a + d)) (i : σ) (n N : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, IsMvpolyPolySuppMemPred (P b) (κ b) N) (b : Fin m) :
    IsMvpolyPolySuppMemPred (mvpolyPolyMvpolyDef_366 𝔇 Q i n P b) (κ b) (N + d) := by
  unfold mvpolyPolyMvpolyDef_366
  refine combinatorics_graph_prop_of_mvpoly_poly_lem_76 (combinatorics_graph_prop_of_mvpoly_poly_lem_28 ?_ ?_) ?_
  · exact combinatorics_graph_prop_of_mvpoly_poly_lem_154 (combinatorics_graph_prop_of_mvpoly_poly_lem_104 (deriv_eq_of_mvpoly_poly_lem_208 i (hP b)) h_ideal_hyp_14) (fun s hs => by omega)
  · exact sum_mem_of_mvpoly_poly_lem_52 _ _ fun a _ => combinatorics_graph_prop_of_mvpoly_poly_lem_154 (combinatorics_graph_prop_of_mvpoly_poly_lem_104 (hP a) (h_step_hyp_16638 i a b)) (fun s hs => by omega)
  · exact mvpoly_poly_supp_eq_lem_6 n (combinatorics_graph_prop_of_mvpoly_poly_lem_154 (combinatorics_graph_prop_of_mvpoly_poly_lem_104 (deriv_eq_of_mvpoly_poly_lem_208 i h_ideal_hyp_14) (hP b)) (fun s hs => by omega))

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_140 (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (h_ideal_hyp_14 : IsMvpolyPolySuppMemPred 𝔇 0 (d + 1)) (h_step_hyp_16638 : ∀ i a b, IsMvpolyPolySuppMemPred (Q i a b) (κ b) (κ a + d)) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, IsMvpolyPolySuppMemPred (P₀ b) (κ b) k) (l : List σ) (b : Fin m) :
    IsMvpolyPolySuppMemPred (mvpolyPolyDef_628 𝔇 Q P₀ l b) (κ b) (k + l.length * d) := by
  induction l generalizing b with
  | nil => simpa [mvpolyPolyDef_628] using h0 b
  | cons i l ih =>
    have e : k + (i :: l).length * d = k + l.length * d + d := by rw [List.length_cons]; ring
    rw [e]
    exact combinatorics_graph_prop_of_mvpoly_poly_lem_50 𝔇 Q κ d h_ideal_hyp_14 h_step_hyp_16638 i _ _ _ ih b

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_134 (S : Subring ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (h_ideal_hyp_14 : IsMvpolyPolyCoeffMemPred S 𝔇) (hQ : ∀ i a b, IsMvpolyPolyCoeffMemPred S (Q i a b)) (P₀ : Fin m → MvPolynomial σ ℂ)
    (h0 : ∀ b, IsMvpolyPolyCoeffMemPred S (P₀ b)) (l : List σ) (b : Fin m) : IsMvpolyPolyCoeffMemPred S (mvpolyPolyDef_628 𝔇 Q P₀ l b) := by
  induction l generalizing b with
  | nil => exact h0 b
  | cons i l ih =>
    exact mvpoly_poly_coeff_eq_lem_114 (mvpoly_poly_coeff_eq_lem_184 (mvpoly_poly_coeff_mem_lem_32 (mvpoly_poly_deriv_eq_lem_262 i (ih b)) h_ideal_hyp_14)
      (sum_mem_of_mvpoly_poly_lem_40 _ _ fun a _ => mvpoly_poly_coeff_mem_lem_32 (ih a) (hQ i a b))) (mvpoly_poly_deriv_eq_lem_180 _ (mvpoly_poly_coeff_mem_lem_32 (mvpoly_poly_deriv_eq_lem_262 i h_ideal_hyp_14) (ih b)))

theorem combinatorics_graph_le_of_mvpoly_poly_lem_2 (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (h_ideal_hyp_14 : IsMvpolyPolySuppMemPred 𝔇 0 (d + 1)) (hA : mvpolyPolySuppDef_98 τ 𝔇 ≤ A) (i : σ) (hL : ∀ a, ∑ b, mvpolyPolySuppDef_98 τ (Q i a b) ≤ L)
    (n N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, IsMvpolyPolySuppMemPred (P b) (κ b) N) :
    IsMvpolyPolyDerivEqZeroPred τ (mvpolyPolyMvpolyDef_366 𝔇 Q i n P) ≤ (N * A + L + n * ((d + 1) * A)) * IsMvpolyPolyDerivEqZeroPred τ P := by
  have IsPolyCoeffNatDegLePred6 : ∀ b, ∀ μ ∈ (P b).support, μ.degree ≤ N := fun b μ hμ => by have := hP b μ hμ; omega
  have h_supp_deg_le_hyp : ∀ μ ∈ 𝔇.support, μ.degree ≤ d + 1 := fun μ hμ => by have := h_ideal_hyp_14 μ hμ; omega
  have h_ne_zero_hyp_1368 : 0 ≤ A := (mvpoly_poly_eq_zero_lem_166 τ 𝔇).trans hA
  have hpd : mvpolyPolySuppDef_98 τ (pderiv i 𝔇) ≤ (d + 1) * A := by
    refine (deriv_le_of_mvpoly_poly_lem τ i 𝔇 (d + 1) h_supp_deg_le_hyp).trans ?_
    push_cast; exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hb : ∀ b, mvpolyPolySuppDef_98 τ (mvpolyPolyMvpolyDef_366 𝔇 Q i n P b) ≤
      (N * A + n * ((d + 1) * A)) * mvpolyPolySuppDef_98 τ (P b) + ∑ a, mvpolyPolySuppDef_98 τ (P a) * mvpolyPolySuppDef_98 τ (Q i a b) := by
    intro b
    unfold mvpolyPolyMvpolyDef_366
    have t1 : mvpolyPolySuppDef_98 τ (pderiv i (P b) * 𝔇) ≤ N * mvpolyPolySuppDef_98 τ (P b) * A :=
      (supp_coeff_le_of_mvpoly_poly_lem_14 τ _ _).trans (mul_le_mul (deriv_le_of_mvpoly_poly_lem τ i (P b) N (IsPolyCoeffNatDegLePred6 b)) hA (mvpoly_poly_eq_zero_lem_166 τ 𝔇)
        (mul_nonneg (Nat.cast_nonneg _) (mvpoly_poly_eq_zero_lem_166 τ _)))
    have t2 : mvpolyPolySuppDef_98 τ (∑ a, P a * Q i a b) ≤ ∑ a, mvpolyPolySuppDef_98 τ (P a) * mvpolyPolySuppDef_98 τ (Q i a b) :=
      (sum_le_of_mvpoly_poly_lem_56 τ _ _).trans (Finset.sum_le_sum fun a _ => supp_coeff_le_of_mvpoly_poly_lem_14 τ _ _)
    have matrix_linear_le_lem_2088 : mvpolyPolySuppDef_98 τ (n • (pderiv i 𝔇 * P b)) ≤ n * ((d + 1) * A * mvpolyPolySuppDef_98 τ (P b)) :=
      (norm_le_of_mvpoly_poly_lem_8 τ n _).trans (mul_le_mul_of_nonneg_left ((supp_coeff_le_of_mvpoly_poly_lem_14 τ _ _).trans
        (mul_le_mul_of_nonneg_right hpd (mvpoly_poly_eq_zero_lem_166 τ _))) (Nat.cast_nonneg n))
    have matrix_linear_lt_lem_352 := mvpoly_poly_sum_le_lem_12 τ (pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b) (n • (pderiv i 𝔇 * P b))
    have matrix_linear_eq_lem_12402 := mvpoly_poly_supp_le_lem_162 τ (pderiv i (P b) * 𝔇) (∑ a, P a * Q i a b)
    calc _ ≤ N * mvpolyPolySuppDef_98 τ (P b) * A + ∑ a, mvpolyPolySuppDef_98 τ (P a) * mvpolyPolySuppDef_98 τ (Q i a b) + n * ((d + 1) * A * mvpolyPolySuppDef_98 τ (P b)) := by
          linarith
      _ = _ := by ring
  unfold IsMvpolyPolyDerivEqZeroPred
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have : ∑ a, ∑ b, mvpolyPolySuppDef_98 τ (P a) * mvpolyPolySuppDef_98 τ (Q i a b) ≤ L * ∑ a, mvpolyPolySuppDef_98 τ (P a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL a) (mvpoly_poly_eq_zero_lem_166 τ _)
  nlinarith [this]

theorem combinatorics_graph_le_of_mvpoly_poly_lem_48 (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (h_ideal_hyp_14 : IsMvpolyPolySuppMemPred 𝔇 0 (d + 1)) (h_step_hyp_16638 : ∀ i a b, IsMvpolyPolySuppMemPred (Q i a b) (κ b) (κ a + d))
    (hA : mvpolyPolySuppDef_98 τ 𝔇 ≤ A) (hL : ∀ i a, ∑ b, mvpolyPolySuppDef_98 τ (Q i a b) ≤ L) (h_le_hyp_4022 : 0 ≤ L) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, IsMvpolyPolySuppMemPred (P₀ b) (κ b) k) (l : List σ) :
    IsMvpolyPolyDerivEqZeroPred τ (mvpolyPolyDef_628 𝔇 Q P₀ l) ≤ (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * IsMvpolyPolyDerivEqZeroPred τ P₀ := by
  have h_ne_zero_hyp_1368 : 0 ≤ A := (mvpoly_poly_eq_zero_lem_166 τ 𝔇).trans hA
  have h_ne_zero_hyp_1696 : 0 ≤ (2 * d + 1) * A + 1 := by positivity
  induction l with
  | nil => simp [mvpolyPolyDef_628]
  | cons i l ih =>
    have hs := combinatorics_graph_le_of_mvpoly_poly_lem_2 τ 𝔇 Q κ d A L h_ideal_hyp_14 hA i (hL i) l.length (k + l.length * d) (mvpolyPolyDef_628 𝔇 Q P₀ l)
      (combinatorics_graph_prop_of_mvpoly_poly_lem_140 𝔇 Q κ d h_ideal_hyp_14 h_step_hyp_16638 k P₀ h0 l)
    have core_arithmetic_le_lem_1142 : 0 ≤ IsMvpolyPolyDerivEqZeroPred τ (mvpolyPolyDef_628 𝔇 Q P₀ l) := Finset.sum_nonneg fun _ _ => mvpoly_poly_eq_zero_lem_166 τ _
    have hr0 : 0 ≤ IsMvpolyPolyDerivEqZeroPred τ P₀ := Finset.sum_nonneg fun _ _ => mvpoly_poly_eq_zero_lem_166 τ _
    have hf : ((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A) ≤
        ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) := by
      have key : ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) - (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A))
          = 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by push_cast; ring
      have : 0 ≤ 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by positivity
      linarith
    have deriv_coeff_nat_deg_le_lem_6 : (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length ≤
        (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1696) _
    simp only [mvpolyPolyDef_628, List.length_cons]
    push_cast
    calc IsMvpolyPolyDerivEqZeroPred τ (mvpolyPolyMvpolyDef_366 𝔇 Q i l.length (mvpolyPolyDef_628 𝔇 Q P₀ l))
        ≤ (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A)) * IsMvpolyPolyDerivEqZeroPred τ (mvpolyPolyDef_628 𝔇 Q P₀ l) := hs
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * IsMvpolyPolyDerivEqZeroPred τ P₀) :=
          mul_le_mul hf ih core_arithmetic_le_lem_1142 (by positivity)
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length * IsMvpolyPolyDerivEqZeroPred τ P₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 hr0) (by positivity)
      _ = _ := by ring

theorem combinatorics_graph_eq_lem_1224 (x : σ → R) (μ : σ →₀ ℕ) (c : ℂ) (r : R) :
    aeval x (monomial μ c) * r = c • (aeval x (monomial μ (1 : ℂ)) * r) := by
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, Algebra.smul_def, mul_assoc]

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_112 (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (K : Set ℂ) (hSK : ∀ c ∈ S, c ∈ K)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, IsMvpolyPolySuppMemPred (P b) (κ b) N) (hS : ∀ b, IsMvpolyPolyCoeffMemPred S (P b)) :
    CoreArithmeticNs3620 x φ κ K N (mvpolyPolySumDef_18 x φ P) := by
  unfold CoreArithmeticNs3620 mvpolyPolySumDef_18
  refine AddSubmonoid.sum_mem _ fun b _ => ?_
  rw [(P b).as_sum, map_sum, Finset.sum_mul]
  refine AddSubmonoid.sum_mem _ fun μ hμ => AddSubmonoid.subset_closure
    ⟨(P b).coeff μ, hSK _ (hS b μ), aeval x (monomial μ (1 : ℂ)) * φ b, ⟨b, μ, hP b μ hμ, rfl⟩, combinatorics_graph_eq_lem_1224 x μ _ _⟩

theorem mvpoly_poly_eq_lem_892 (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (N : ℕ) (r : R)
    (h : CoreArithmeticNs3620 x φ κ (S : Set ℂ) N r) :
    ∃ P : Fin m → MvPolynomial σ ℂ, r = mvpolyPolySumDef_18 x φ P ∧ (∀ b, IsMvpolyPolySuppMemPred (P b) (κ b) N) ∧ ∀ b, IsMvpolyPolyCoeffMemPred S (P b) := by
  unfold CoreArithmeticNs3620 at h
  induction h using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨c, hc, g, ⟨a, μ, hμ, rfl⟩, rfl⟩ := hu
    refine ⟨Pi.single a (monomial μ c), ?_, ?_, ?_⟩
    · unfold mvpolyPolySumDef_18
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
      exact (combinatorics_graph_eq_lem_1224 x μ c (φ a)).symm
    · intro b
      by_cases hb : b = a
      · subst hb
        intro ν hν
        rw [Pi.single_eq_same] at hν
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
        exact hμ
      · rw [Pi.single_eq_of_ne hb]; exact mvpoly_poly_eq_lem_2058 _ _
    · intro b ν
      by_cases hb : b = a
      · subst hb
        rw [Pi.single_eq_same, coeff_monomial]
        split_ifs
        · exact hc
        · exact zero_mem S
      · rw [Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem S
  | zero =>
    exact ⟨0, by simp [mvpolyPolySumDef_18], fun b => mvpoly_poly_eq_lem_2058 _ _, fun b μ => by simp [zero_mem]⟩
  | add u v _ _ hu core_arithmetic_eq_lem_15176 =>
    obtain ⟨P, rfl, hP1, hP2⟩ := hu
    obtain ⟨P', rfl, h_step_hyp_59452, h_le_hyp_4614⟩ := core_arithmetic_eq_lem_15176
    refine ⟨P + P', ?_, fun b => combinatorics_graph_prop_of_mvpoly_poly_lem_28 (hP1 b) (h_step_hyp_59452 b), fun b => mvpoly_poly_coeff_eq_lem_184 (hP2 b) (h_le_hyp_4614 b)⟩
    simp only [mvpolyPolySumDef_18, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem exp_norm_le_of_mvpoly_poly_lem_2 (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (C₀ : ℝ) (hφ : ∀ b, ‖χ (φ b)‖ ≤ Real.exp C₀ * ‖χ ∘ x‖ ^ κ b)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, IsMvpolyPolySuppMemPred (P b) (κ b) N) :
    ‖χ (mvpolyPolySumDef_18 x φ P)‖ ≤ Real.exp C₀ * IsMvpolyPolyDerivEqZeroPred τ P * ‖χ ∘ x‖ ^ N := by
  unfold mvpolyPolySumDef_18 IsMvpolyPolyDerivEqZeroPred
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [map_mul, norm_mul]
  calc ‖χ (aeval x (P b))‖ * ‖χ (φ b)‖ ≤ ‖χ (aeval x (P b))‖ * (Real.exp C₀ * ‖χ ∘ x‖ ^ κ b) :=
        mul_le_mul_of_nonneg_left (hφ b) (norm_nonneg _)
    _ = Real.exp C₀ * (‖χ (aeval x (P b))‖ * ‖χ ∘ x‖ ^ κ b) := by ring
    _ ≤ Real.exp C₀ * (mvpolyPolySuppDef_98 τ (P b) * ‖χ ∘ x‖ ^ N) :=
        mul_le_mul_of_nonneg_left (norm_le_of_mvpoly_poly_lem_32 x τ χ hχ (P b) (κ b) N (hP b)) (Real.exp_pos _).le
    _ = _ := by ring

end

theorem combinatorics_graph_eq_lem_192 : IsMvpolyPolyHasDerivEventuallyPred2 := by
  intro e
  refine ⟨2 * e + 5, ?_⟩
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ h_step_hyp_24646 hY
  obtain ⟨-, -, -, diff_deriv_eq_lem_12, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (diff_deriv_eq_lem_12 i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (diff_deriv_eq_lem_12 i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = mvpolyPolySumDef_18 x φ P ∧
      (∀ b, IsMvpolyPolySuppMemPred (P b) (κ b) (κ a + d)) ∧ ∀ b, IsMvpolyPolyCoeffMemPred PolynomialRingsNs2 (P b) :=
    fun i a => mvpoly_poly_eq_lem_892 x φ κ PolynomialRingsNs2 (κ a + d) _ ((hφ a).2 i)
  choose Q hQ h_step_hyp_16638 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M prop_fld_1538 hM using fun i a b => combinatorics_graph_le_of_mvpoly_poly_lem_28 (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have h_le_hyp_4022 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => prop_fld_1538 i a b
  have hL : ∀ τ i a, ∑ b, mvpolyPolySuppDef_98 τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => prop_fld_1538 i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => prop_fld_1538 i' a' b) (Finset.mem_univ i)))
  have h_step_hyp_53248 : IsMvpolyPolySuppMemPred 𝔇 0 (d + 1) := combinatorics_graph_eq_of_mvpoly_poly_lem_28 𝔇 (d + 1) hh
  have h_le_hyp_15240 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, mvpolyPolySuppDef_98 τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold mvpolyPolySuppDef_98
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (h_step_hyp_24646 μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_step_hyp_34548 : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := card_supp_le_of_mvpoly_poly_lem_14 𝔇 (d + 1) h_step_hyp_53248
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have h_finite_hyp_88 : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (h_step_hyp_24646 μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => h_finite_hyp_88 z hz
  let CoreArithmeticNs1442 : Subring ℂ := K.toSubalgebra.toSubring
  have h_step_hyp_57200 : IsMvpolyPolyCoeffMemPred CoreArithmeticNs1442 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem CoreArithmeticNs1442
  have h_step_hyp_35326 : ∀ i a b, IsMvpolyPolyCoeffMemPred CoreArithmeticNs1442 (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem CoreArithmeticNs1442
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have h_step_hyp_13654 : mvpolyPolySumDef_18 x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold mvpolyPolySumDef_18
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, IsMvpolyPolySuppMemPred (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact mvpoly_poly_eq_lem_2058 _ _
  have h_step_hyp_48054 : ∀ b, IsMvpolyPolyCoeffMemPred CoreArithmeticNs1442 (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem CoreArithmeticNs1442
      · exact zero_mem CoreArithmeticNs1442
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem CoreArithmeticNs1442
  have h_deg_tot_deg_le_hyp := combinatorics_graph_eq_of_mvpoly_poly_lem_18 x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [h_step_hyp_13654] at h_deg_tot_deg_le_hyp
  have h_step_hyp_53824 := combinatorics_graph_prop_of_mvpoly_poly_lem_140 𝔇 Q κ d h_step_hyp_53248 h_step_hyp_16638 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← h_deg_tot_deg_le_hyp]
    exact combinatorics_graph_prop_of_mvpoly_poly_lem_112 x φ κ CoreArithmeticNs1442 K (fun c hc => hc) _ _ h_step_hyp_53824 (combinatorics_graph_prop_of_mvpoly_poly_lem_134 CoreArithmeticNs1442 𝔇 Q h_step_hyp_57200 h_step_hyp_35326 P₀ h_step_hyp_48054 l)
  · intro τ χ hχ
    have hr0 : IsMvpolyPolyDerivEqZeroPred τ P₀ ≤ 1 := by
      unfold IsMvpolyPolyDerivEqZeroPred
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, mvpoly_poly_eq_zero_lem_78])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (mvpoly_poly_supp_le_lem_34 τ μ 1).trans (by simp)
    have core_arithmetic_le_of_exp_norm_lem := combinatorics_graph_le_of_mvpoly_poly_lem_48 τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L h_step_hyp_53248 h_step_hyp_16638 (hA τ) (hL τ) h_le_hyp_4022 k P₀ h0 l
    have hb := exp_norm_le_of_mvpoly_poly_lem_2 x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ h_step_hyp_53824
    have h_ne_zero_hyp_1696 : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg h_le_hyp_15240 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have h_le_hyp_9768 : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℕ) := by
      have := card_prod_le_lem_34 l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := exp_le_lem_376 e d Y _ hY h_le_hyp_15240 h_step_hyp_34548
    have core_arithmetic_eq_of_has_deriv_lem_2 := exp_le_lem_490 l.length k (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l) e _ L (Y ^ (2 * e + 5)) hF h_le_hyp_9768 h_ne_zero_hyp_1696 h_le_hyp_4022 hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℂ))‖ = 1 / (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold polynomial_rings_le_of_nat_deg_lem
    rw [Algebra.smul_def, map_mul, hχ, ← h_deg_tot_deg_le_hyp, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℝ) * ‖χ (mvpolyPolySumDef_18 x φ (mvpolyPolyDef_628 𝔇 Q P₀ l))‖
        ≤ 1 / (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (core_arithmetic_le_of_exp_norm_lem.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left core_arithmetic_eq_of_has_deriv_lem_2 (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring

end PureShimura.CombinatoricsGraphNs948
