module
public import Proofs.MvPolynomial.MvpolyPolyMatrix67

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

namespace AuxNs2829

def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ u ∈ P.support, (P.coeff u).natAbs

theorem le_of_mvpoly_lem_175 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  unfold mvpolyCoeffSumDef_22
  have hP : ∑ u ∈ P.support, (P.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (P.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  have hQ : ∑ u ∈ Q.support, (Q.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (Q.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ u ∈ (P + Q).support, ((P + Q).coeff u).natAbs
      ≤ ∑ u ∈ P.support ∪ Q.support, ((P + Q).coeff u).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun u _ => Int.natAbs_add_le (P.coeff u) (Q.coeff u)

theorem aux_lem_17249 {σ : Type} (u : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial u c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [mvpolyCoeffSumDef_22, hc]
  · simp [mvpolyCoeffSumDef_22, support_monomial, hc]

theorem sum_le_of_mvpoly_finset_lem_10 {σ ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ S, F i) ≤ ∑ i ∈ S, mvpolyCoeffSumDef_22 (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

theorem sum_mem_of_mvpoly_coeff_lem {σ : Type} {g g' : ℕ} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ)
    (c : (σ →₀ ℕ) → ℤ) (hH : aux_sym_388 g H) (hg : g ≤ g') (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs)
    (hf : ∀ s ∈ H.support, Finsupp.degree (f s) ≤ g') :
    aux_sym_388 g' (∑ s ∈ H.support, monomial (f s) (c s)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · exact (totalDegree_monomial_le _ _).trans (hf s hs)
  · calc _ = mvpolyCoeffSumDef_22 (∑ s ∈ H.support, monomial (f s) (c s)) := rfl
      _ ≤ ∑ s ∈ H.support, mvpolyCoeffSumDef_22 (monomial (f s) (c s)) := sum_le_of_mvpoly_finset_lem_10 _ _
      _ = ∑ s ∈ H.support, (H.coeff s).natAbs := by simp only [aux_lem_17249, hc]
      _ ≤ 2 ^ g := hH.2
      _ ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg

theorem sum_ne_zero_lem_26 {σ : Type} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ) (c : (σ →₀ ℕ) → ℤ)
    (hH : H ≠ 0) (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs) (hf : Set.InjOn f H.support) :
    ∑ s ∈ H.support, monomial (f s) (c s) ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := ne_zero_iff.mp hH
  intro hP
  have hcoeff : (∑ s ∈ H.support, monomial (f s) (c s)).coeff (f t) = c t := by
    rw [coeff_sum, Finset.sum_eq_single t]
    · simp [coeff_monomial]
    · intro s hs hst
      rw [coeff_monomial, ite_eq_right_iff]
      intro h
      exact absurd (hf hs (mem_support_iff.mpr ht) h) hst
    · exact fun h => absurd (mem_support_iff.mpr ht) h
  have hct : c t = 0 := by rw [hP] at hcoeff; simpa using hcoeff.symm
  have := hc t
  rw [hct, Int.natAbs_zero] at this
  exact ht (Int.natAbs_eq_zero.mp this.symm)

theorem coeff_aeval_lem_3 {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x P = ∑ s ∈ P.support, (P.coeff s : K) * s.prod fun i k => x i ^ k := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast]

theorem finsupp_eq_of_option_lem_5 {τ : Type} (s : Option τ →₀ ℕ) :
    s.erase none + Finsupp.single none (s none) = s := by
  ext i
  cases i <;> simp [Finsupp.erase_ne]

theorem finsupp_prod_eq_of_option_lem {τ K : Type} [CommRing K] (x : Option τ → K) (u : Option τ →₀ ℕ) (k : ℕ) :
    ((u + Finsupp.single none k).prod fun i n => x i ^ n) = (u.prod fun i n => x i ^ n) * x none ^ k := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

theorem prod_lem_72 {τ K : Type} [CommRing K] (x : Option τ → K) (s : Option τ →₀ ℕ) :
    (s.prod fun i n => x i ^ n) = ((s.erase none).prod fun i n => x i ^ n) * x none ^ s none := by
  rw [← finsupp_prod_eq_of_option_lem, finsupp_eq_of_option_lem_5]

theorem prod_eq_of_option_lem {τ K : Type} [CommRing K] (x x' : Option τ → K) (h : ∀ i, x (some i) = x' (some i))
    (s : Option τ →₀ ℕ) :
    ((s.erase none).prod fun i n => x i ^ n) = (s.erase none).prod fun i n => x' i ^ n := by
  classical
  refine Finsupp.prod_congr fun i hi => ?_
  cases i with
  | none => simp at hi
  | some j => rw [h]

theorem aux_eq_lem_8809 {τ : Type} (s : Option τ →₀ ℕ) :
    Finsupp.degree s = Finsupp.degree (s.erase none) + s none := by
  conv_lhs => rw [← finsupp_eq_of_option_lem_5 s]
  rw [map_add, Finsupp.degree_single]

def finsuppOptionDef_2 {τ : Type} (g : ℕ) (s : Option τ →₀ ℕ) : Option τ →₀ ℕ :=
  s.erase none + Finsupp.single none (g - s none)

theorem eq_of_option_lem_44 {τ : Type} {g : ℕ} {s : Option τ →₀ ℕ} (hs : s none ≤ g) :
    finsuppOptionDef_2 g (finsuppOptionDef_2 g s) = s := by
  ext i
  cases i <;> simp [finsuppOptionDef_2, Finsupp.erase_ne, Nat.sub_sub_self hs]

theorem le_of_mvpoly_lem_26 {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ} (hH : aux_sym_388 g H) {s : σ →₀ ℕ}
    (hs : s ∈ H.support) : Finsupp.degree s ≤ g :=
  (le_totalDegree hs).trans hH.1

theorem aux_le_lem_752 {τ K : Type} [Field K] {y : τ → K} {g : ℕ} {a : K} (h : aux_sym_9536 g y a) : 1 ≤ g := by
  obtain ⟨H, h_step_8519, hH, h_step_35348⟩ := h
  by_contra hg
  have aux_sym_8921 : H.totalDegree = 0 := by have := hH.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at aux_sym_8921
  set c := H.coeff 0
  have hc0 : c ≠ 0 := fun hc => h_step_8519 (by rw [aux_sym_8921, hc, map_zero])
  have hnorm : c.natAbs ≤ 1 := by
    have := hH.2
    rw [show (∑ u ∈ H.support, (H.coeff u).natAbs) = mvpolyCoeffSumDef_22 H from rfl, aux_sym_8921, C_apply,
      aux_lem_17249] at this
    simpa [show g = 0 by omega] using this
  have h1 : c.natAbs = 1 := by have := Int.natAbs_ne_zero.mpr hc0; omega
  have h_step_55273 : (c : K) = 0 := by rw [aux_sym_8921, aeval_C] at h_step_35348; simpa using h_step_35348
  rcases Int.natAbs_eq c with hc | hc <;> rw [hc, h1] at h_step_55273 <;> simp at h_step_55273

theorem aux_lem_8968 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : aux_sym_9536 g y a) :
    aux_sym_9536 g y (-a) := by
  classical
  obtain ⟨H, h_step_8519, hH, h_step_35348⟩ := h
  have hc : ∀ s, ((-1) ^ s none * H.coeff s).natAbs = (H.coeff s).natAbs := fun s => by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨∑ s ∈ H.support, monomial (id s) ((-1) ^ s none * H.coeff s),
    sum_ne_zero_lem_26 id _ h_step_8519 hc (Set.injOn_id _),
    sum_mem_of_mvpoly_coeff_lem id _ hH le_rfl hc fun s hs => le_of_mvpoly_lem_26 hH hs, ?_⟩
  refine Eq.trans ?_ h_step_35348
  rw [coeff_aeval_lem_3 _ H]
  simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, id]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [prod_lem_72 (fun o : Option τ => o.elim (-a) y) s, prod_lem_72 (fun o : Option τ => o.elim a y) s,
    prod_eq_of_option_lem (fun o : Option τ => o.elim (-a) y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
  simp only [Option.elim_none, neg_pow a, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have h_step_56076 : (-1 : K) ^ s none * (-1) ^ s none = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => Option.elim i a y ^ n) * a ^ s none) * h_step_56076

theorem aux_lem_26811 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : aux_sym_9536 g y a) :
    aux_sym_9536 (2 * g) y a⁻¹ := by
  classical
  have hg1 := aux_le_lem_752 h
  by_cases ha : a = 0
  · subst ha
    refine ⟨X none, X_ne_zero _, ⟨(totalDegree_X _).trans_le (by omega), ?_⟩, by simp⟩
    rw [show (∑ u ∈ (X none : MvPolynomial (Option τ) ℤ).support, ((X none : MvPolynomial (Option τ) ℤ).coeff u).natAbs)
      = mvpolyCoeffSumDef_22 (monomial (Finsupp.single none 1) (1 : ℤ)) from rfl, aux_lem_17249]
    exact Nat.one_le_two_pow
  obtain ⟨H, h_step_8519, hH, h_step_35348⟩ := h
  have hnone : ∀ s ∈ H.support, Finsupp.degree (s.erase none) + s none ≤ g := fun s hs => by
    rw [← aux_eq_lem_8809]; exact le_of_mvpoly_lem_26 hH hs
  have hinj : Set.InjOn (finsuppOptionDef_2 g) (H.support : Set (Option τ →₀ ℕ)) := by
    intro s hs t ht hst
    rw [← eq_of_option_lem_44 (by have := hnone s (Finset.mem_coe.mp hs); omega : s none ≤ g),
      ← eq_of_option_lem_44 (by have := hnone t (Finset.mem_coe.mp ht); omega : t none ≤ g), hst]
  have hc : ∀ s, (H.coeff s).natAbs = (H.coeff s).natAbs := fun _ => rfl
  refine ⟨∑ s ∈ H.support, monomial (finsuppOptionDef_2 g s) (H.coeff s), sum_ne_zero_lem_26 _ _ h_step_8519 hc hinj,
    sum_mem_of_mvpoly_coeff_lem _ _ hH (by omega) hc fun s hs => ?_, ?_⟩
  · have := hnone s hs
    rw [finsuppOptionDef_2, map_add, Finsupp.degree_single]
    omega
  have key : aeval (fun o : Option τ => o.elim a⁻¹ y) (∑ s ∈ H.support, monomial (finsuppOptionDef_2 g s) (H.coeff s)) *
      a ^ g = aeval (fun o : Option τ => o.elim a y) H := by
    rw [coeff_aeval_lem_3 _ H]
    simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hk : s none ≤ g := by have := hnone s hs; omega
    rw [finsuppOptionDef_2, finsupp_prod_eq_of_option_lem, prod_lem_72 (fun o : Option τ => o.elim a y) s,
      prod_eq_of_option_lem (fun o : Option τ => o.elim a⁻¹ y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
    have aux_sym_5406 : a ^ g = a ^ (g - s none) * a ^ s none := by rw [← pow_add, Nat.sub_add_cancel hk]
    have h_step_36715 : (a ^ (g - s none))⁻¹ * a ^ (g - s none) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
    simp only [Option.elim_none]
    rw [aux_sym_5406, inv_pow]
    linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => (fun o : Option τ => o.elim a y) i ^ n) *
      a ^ s none) * h_step_36715
  rw [h_step_35348] at key
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ ha)

theorem aux_lem_24770 {τ K : Type} [Field K] (y : τ → K) (i : τ) : aux_sym_9536 1 y (y i) := by
  classical
  have hsplit : (X none - X (some i) : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some i) 1) (-1) := by
    show monomial _ 1 - monomial _ 1 = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - X (some i), fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - X (some i) : MvPolynomial (Option τ) ℤ).support,
        ((X none - X (some i) : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = mvpolyCoeffSumDef_22 (X none - X (some i)) from rfl,
      hsplit]
    refine (le_of_mvpoly_lem_175 _ _).trans ?_
    rw [aux_lem_17249, aux_lem_17249]
    norm_num

theorem aux_lem_23777 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    aux_sym_9536 (g + 1) y (m : K) := by
  classical
  have hsplit : (X none - C m : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial 0 (-m) := by
    show monomial _ 1 - monomial _ m = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - C m, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (m + 1) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - C m : MvPolynomial (Option τ) ℤ).support,
        ((X none - C m : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = mvpolyCoeffSumDef_22 (X none - C m) from rfl, hsplit]
    refine (le_of_mvpoly_lem_175 _ _).trans ?_
    rw [aux_lem_17249, aux_lem_17249, Int.natAbs_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    simp only [Int.natAbs_one]
    omega

end AuxNs2829

theorem aux_lem_12957 : AuxNs2829 := fun y g a =>
  ⟨fun h => ⟨AuxNs2829.aux_lem_8968 y g a h, AuxNs2829.aux_lem_26811 y g a h⟩,
    AuxNs2829.aux_lem_24770 y, fun m hm => AuxNs2829.aux_lem_23777 y g m hm⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs32
