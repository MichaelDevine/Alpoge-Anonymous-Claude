import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.PolynomialRings.WittSubspaceNs626AlgebraPolynomialRingsEq

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

section Size
variable {ι : Type}

private def IsMvpolyPolySuppLePred22 (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_mem_of_mvpoly_poly_lem_58 {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : IsMvpolyPolySuppLePred22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 (P Q : MvPolynomial ι ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_58 support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_58 (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    coeff_sum_mem_of_mvpoly_poly_lem_58 (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_le_of_mvpoly_poly_lem_34 {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (by omega)

private theorem mvpoly_poly_supp_le_lem_102 (a : ι →₀ ℕ) (c : ℤ) : IsMvpolyPolySuppLePred22 (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_58 support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_26 (P Q : MvPolynomial ι ℤ) :
    IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_34 _ _).trans
    (Finset.sum_le_sum fun b _ => (mvpoly_poly_supp_le_lem_102 _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [IsMvpolyPolySuppLePred22, IsMvpolyPolySuppLePred22, Finset.sum_mul_sum]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) (h : a ≤ b) :
    Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem mvpoly_poly_le_lem_90 (a : ℕ) : Bounded2 a (0 : MvPolynomial ι ℤ) := by
  simp [Bounded2]

private theorem mvpoly_poly_tot_deg_le_lem_60 {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    Bounded2 a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (mvpoly_poly_supp_le_lem_102 (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this

private theorem mvpoly_poly_eq_lem_34 : Bounded2 0 (1 : MvPolynomial ι ℤ) := by
  simpa using mvpoly_poly_tot_deg_le_lem_60 (ι := ι) (a := 0) (n := 1) (by norm_num)

private theorem mvpoly_poly_inj_le_lem_8 (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := mvpoly_poly_supp_le_lem_102 (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)

private theorem mvpoly_poly_tot_deg_eq_lem_20 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) : Bounded2 a (-P) := by
  simpa [Bounded2, support_neg, totalDegree_neg] using hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 a P)
    (hQ : Bounded2 b Q) : Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (combinatorics_graph_le_of_mvpoly_poly_lem_26 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) (k : ℕ) :
    Bounded2 (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using mvpoly_poly_eq_lem_34
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact polynomial_rings_prop_of_mvpoly_poly_lem_300 ih hP

private theorem prod_mem_of_mvpoly_poly_lem_12 {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded2 (b i) (f i)) : Bounded2 (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_34
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem card_sum_mem_of_mvpoly_poly_lem_10 {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded2 a (f i)) (hs : s.card ≤ 2 ^ c) : Bounded2 (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc IsMvpolyPolySuppLePred22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := sum_le_of_mvpoly_poly_lem_34 _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : Bounded2 a P) : Bounded2 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem card_supp_le_of_mvpoly_poly_lem_30 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)

private theorem coeff_le_of_mvpoly_poly_lem_60 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2

end Size

section h_step_hyp_26134
variable {ι : Type}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : PolynomialRingsNs1488 a q) (h : a ≤ b) : PolynomialRingsNs1488 b q :=
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (hq.2 k) h⟩

private theorem mvpoly_poly_coeff_le_lem_94 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) :
    PolynomialRingsNs1488 a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, mvpoly_poly_le_lem_90 _]

private theorem mvpoly_poly_prop_lem_186 {a : ℕ} (h : 1 ≤ a) :
    PolynomialRingsNs1488 a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [witt_subspace_prop_of_mvpoly_poly_lem_190 mvpoly_poly_eq_lem_34 (Nat.zero_le _), mvpoly_poly_le_lem_90 _]

private theorem poly_prop_of_mvpoly_lem_2 {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : PolynomialRingsNs1488 a q) (j : ℕ) : PolynomialRingsNs1488 (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_tot_deg_le_lem_60 ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact mvpoly_poly_le_lem_90 _

private theorem poly_supp_mem_of_mvpoly_lem_26 {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]

private theorem tot_deg_sum_le_of_mvpoly_poly_lem_12 {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs

private theorem poly_nat_deg_le_of_mvpoly_lem {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [poly_supp_mem_of_mvpoly_lem_26]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := tot_deg_sum_le_of_mvpoly_poly_lem_12 hs.1
  omega

private theorem coeff_nat_deg_mem_of_mvpoly_poly_lem_4 {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : Bounded2 g τ)
    (hc : ∀ j, Bounded2 b (c j)) (hw : Bounded2 e w) :
    Bounded2 (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (poly_nat_deg_le_of_mvpoly_lem τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact poly_supp_mem_of_mvpoly_lem_26 τ c k
  refine card_sum_mem_of_mvpoly_poly_lem_10 _ (fun k _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 ?_ (witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_318 hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine card_sum_mem_of_mvpoly_poly_lem_10 _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (card_supp_le_of_mvpoly_poly_lem_30 hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_tot_deg_le_lem_60 (coeff_le_of_mvpoly_poly_lem_60 hτ hs')) (witt_subspace_prop_of_mvpoly_poly_lem_190
    (prod_mem_of_mvpoly_poly_lem_12 _ fun j _ => polynomial_rings_prop_of_mvpoly_poly_lem_318 (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((tot_deg_sum_le_of_mvpoly_poly_lem_12 hs').trans hτ.1)

end h_step_hyp_26134

section Cover
variable {γ σ ν ζ φ : Type}

private theorem inj_prop_lem_102 :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_26 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : Bounded2 a P) :
    Bounded2 a (WittSubspaceNs626.mvpolyPolyDef_1144 γ σ ν P) :=
  polynomial_rings_prop_of_mvpoly_poly_lem_1020 inj_prop_lem_102 hP

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_10 {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : PolynomialRingsNs1488 a q) : Bounded2 (3 * a) (WittSubspaceNs626.mvpolyPolyMvpolyDef_38 q) := by
  rw [WittSubspaceNs626.mvpolyPolyMvpolyDef_38, q.as_sum_range' (a + 1)
      (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 (card_sum_mem_of_mvpoly_poly_lem_10 _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (combinatorics_graph_prop_of_mvpoly_poly_lem_26 (hq.2 k)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 _) k)) (by omega)

variable [Fintype φ] [DecidableEq φ]

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_56 (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : WittSubspaceNs86.IsMvpolyPolyIdealEqPred g 𝒜) (hτ : Bounded2 g τ) :
        WittSubspaceNs86.IsMvpolyPolyIdealEqPred (40 * (g + 1) ^ 3)
            (WittSubspaceNs626.natDegDef_8 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), PolynomialRingsNs1488 g q →
      ∀ j, Bounded2 (6 * g) (WittSubspaceNs626.mvpolyPolyMvpolyDef_38 (Polynomial.hasseDeriv j q)) :=
    fun q hq j => witt_subspace_prop_of_mvpoly_poly_lem_190 (combinatorics_graph_prop_of_mvpoly_poly_lem_10 (poly_prop_of_mvpoly_lem_2 hq j)) (by omega)
  have hd : Bounded2 (6 * g) (WittSubspaceNs626.mvpolyPolyDerivDef_48 𝒜) := by
    rw [WittSubspaceNs626.mvpolyPolyDerivDef_48, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have h_step_hyp_8462 : Bounded2 (6 * g) (WittSubspaceNs626.mvpolyPolyMvpolyDef_38 𝒜.W) := witt_subspace_prop_of_mvpoly_poly_lem_190 (combinatorics_graph_prop_of_mvpoly_poly_lem_10 hW)
      (by omega)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, Bounded2 (6 * g) P → k ≤ g →
      Bounded2 (6 * g * g) (P ^ k) := fun hP hk =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_318 hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, Bounded2 (6 * g + 6 * g * g) (WittSubspaceNs626.mvpolyPolyNatDegDef_4 𝒜 j) := fun j => by
    have h1 : Bounded2 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_tot_deg_eq_lem_20 mvpoly_poly_eq_lem_34) _) (by simp)
    unfold WittSubspaceNs626.mvpolyPolyNatDegDef_4
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h1 (hH _ hW _)) (deriv_coeff_nat_deg_le_lem_6 h_step_hyp_8462 (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      Bounded2 (12 * g * (g + 1)) (WittSubspaceNs626.mvpolyPolyNatDegDef_4 𝒜 j * WittSubspaceNs626.mvpolyPolyDerivDef_48 𝒜 ^ (j
          : ℕ)) := fun j =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hnum j) (deriv_coeff_nat_deg_le_lem_6 hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : Bounded2 (6 * g * g) (WittSubspaceNs626.mvpolyPolyDerivDef_48 𝒜 ^ 𝒜.W.natDegree) := deriv_coeff_nat_deg_le_lem_6 hd hN
  have h_eq_hyp_2368 : Bounded2 (18 * (g + 1) ^ 3) (WittSubspaceNs626.mvpolyPolyCoeffDef_12 𝒜 τ) := by
    rw [WittSubspaceNs626.mvpolyPolyCoeffDef_12]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (coeff_nat_deg_mem_of_mvpoly_poly_lem_4 rfl hτ hc hw) (by nlinarith)
  have hm : (WittSubspaceNs626.mvpolyPolyDef_74 𝒜 τ).natDegree ≤ g :=
    (poly_nat_deg_le_of_mvpoly_lem τ
        fun j => WittSubspaceNs626.mvpolyPolyNatDegDef_4 𝒜 j * WittSubspaceNs626.mvpolyPolyDerivDef_48 𝒜 ^ (j : ℕ)).trans hτ.1
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset φ, Bounded2 (6 * g * g) (∏ f ∈ s, WittSubspaceNs626.mvpolyPolyMvpolyDef_38 (𝒜.β f)) :=
      fun s => by
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 (prod_mem_of_mvpoly_poly_lem_12 s fun f _ => combinatorics_graph_prop_of_mvpoly_poly_lem_10 (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have h_le_hyp_8330 : Bounded2 (6 * g * g) (WittSubspaceNs626.mvpolyPolyProdDef_30 𝒜) := mvpoly_poly_tot_deg_le_lem_206 _
  have hK : WittSubspaceNs626.mvpolyPolyNatDegDef_8 𝒜 M ≤ 2 * g + 1 :=
      by unfold WittSubspaceNs626.mvpolyPolyNatDegDef_8; omega
  have h_det_mem_hyp : ∀ k ≤ WittSubspaceNs626.mvpolyPolyNatDegDef_8 𝒜 M, Bounded2 (6 * g * (2 * g + 1))
      (WittSubspaceNs626.mvpolyPolyDerivDef_48 𝒜 ^ k) := fun k hk =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_318 hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have h_le_hyp_12454 : Bounded2 g (WittSubspaceNs626.mvpolyPolyDef_1144 γ σ ν 𝒜.D) := combinatorics_graph_prop_of_mvpoly_poly_lem_26 hD
  refine ⟨?_, mvpoly_poly_prop_lem_186 (by nlinarith), fun f w => mvpoly_poly_coeff_le_lem_94 ?_, fun f => mvpoly_poly_coeff_le_lem_94 ?_⟩
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_le_hyp_12454 (h_det_mem_hyp _ le_rfl)) h_le_hyp_8330) h_eq_hyp_2368)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [WittSubspaceNs626.mvpolyPolyNatDegDef]
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_le_hyp_12454
        (h_det_mem_hyp _ (Nat.sub_le _ _))) h_le_hyp_8330) h_eq_hyp_2368) (hnum j)) (by nlinarith)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_le_hyp_12454
        (h_det_mem_hyp _ (Nat.sub_le _ _))) (mvpoly_poly_tot_deg_le_lem_206 _)) h_eq_hyp_2368) (hH _ (hβ f) j))
        (deriv_coeff_nat_deg_le_lem_6 (mvpoly_poly_tot_deg_eq_lem_20 h_step_hyp_8462) (by have := j.isLt; omega))) (by nlinarith)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300
        (h_det_mem_hyp _ (Nat.sub_le _ _)) h_le_hyp_8330) h_eq_hyp_2368) (hH _ (hz f i) j))
        (deriv_coeff_nat_deg_le_lem_6 (mvpoly_poly_tot_deg_eq_lem_20 h_step_hyp_8462) (by have := j.isLt; omega))) (by nlinarith)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_le_hyp_12454 (h_det_mem_hyp _ le_rfl)) h_le_hyp_8330)
        (polynomial_rings_prop_of_mvpoly_poly_lem_318 hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (h_det_mem_hyp _ le_rfl) h_le_hyp_8330) h_eq_hyp_2368)
      (combinatorics_graph_prop_of_mvpoly_poly_lem_10 (hβ f))) (by nlinarith)

end Cover

private theorem combinatorics_graph_le_lem_86 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g : ℕ) :
    40 * (g + 1) ^ 3 ≤ G' g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h.1.2 b
  have h_eq_hyp_32 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 8 (G g)
  have hk : 9 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (show 3 ≤ a + 10 by omega) 2).trans' le_rfl
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 6 * (g + 2) ^ 3 := by gcongr <;> omega
    _ ≤ (g + 2) ^ 6 * (g + 2) ^ 3 := by gcongr; omega
    _ = (g + 2) ^ 9 := by ring
    _ ≤ (a + g + 2) ^ 9 := by gcongr; omega
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hk
    _ ≤ G g := h.1.2 g
    _ ≤ G^[9] g := h_eq_hyp_32
    _ ≤ G' g := h.2 g

theorem CombinatoricsGraphNs718.polynomial_rings_eq_lem_1302 : MatrixLinearNs1300 WittSubspaceNs86.IsMvpolyPolyNatDegExistsPred16 := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  classical
  obtain ⟨hD, hW, hz, hβ⟩ := combinatorics_graph_prop_of_mvpoly_poly_lem_56 𝒜 M τ (by omega) h𝒜 hτ
  have hE := combinatorics_graph_le_lem_86 hG g
  exact ⟨WittSubspaceNs626.natDegDef_8 𝒜 M τ, ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hD hE, witt_subspace_prop_of_mvpoly_poly_lem_18 hW hE,
    fun f i => witt_subspace_prop_of_mvpoly_poly_lem_18 (hz f i) hE, fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 (hβ f) hE⟩,
    WittSubspaceNs626.polynomial_rings_prop_lem_104 𝒜 M τ⟩

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
