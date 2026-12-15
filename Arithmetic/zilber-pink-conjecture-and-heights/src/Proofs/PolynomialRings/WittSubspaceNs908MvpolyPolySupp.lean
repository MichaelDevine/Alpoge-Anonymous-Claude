module
public import Proofs.PolynomialRings.PolynomialRingsNs1806Sized2
public import Proofs.PolynomialRings.Sized2MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.WittSubspaceNs908
open Polynomial Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806

variable {τ ι : Type} [Fintype ι]

def IsMvpolyPolySuppLePred16 (ρ : MvPolynomial ι ℤ) (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) (D : ℕ) :
    (MvPolynomial τ ℤ)[X] :=
  ∑ m ∈ ρ.support, ρ.coeff m • ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l))

theorem mvpoly_poly_eq_lem_2108 {K : Type} [Field K] (φ : MvPolynomial τ ℤ →+* K) (θ : K) (ρ : MvPolynomial ι ℤ)
    (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) {D : ℕ} (hD : ρ.totalDegree ≤ D)
    (hB : B.eval₂ φ θ ≠ 0) :
    (IsMvpolyPolySuppLePred16 ρ A B D).eval₂ φ θ = B.eval₂ φ θ ^ D * MvPolynomial.aeval (fun l => (A l).eval₂ φ θ / B.eval₂ φ θ) ρ := by
  classical
  rw [IsMvpolyPolySuppLePred16, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  have hz : ∀ z : ℤ, (z : (MvPolynomial τ ℤ)[X]).eval₂ φ θ = z := fun z => map_intCast (Polynomial.eval₂RingHom φ θ) z
  simp only [zsmul_eq_mul, eval₂_finsetSum, eval₂_mul, eval₂_pow, hz, eval₂_finsetProd]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ l, m l ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hD
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [pow_sub₀ _ hB hm']
  field_simp

def IsClosedSchemeExistsPred (d b k : ℕ) (F : (MvPolynomial τ ℤ)[X]) : Prop := Sized2 (k * d) (k * (b + k * d + 1)) F

theorem mvpoly_poly_coeff_eq_lem_150 (d b : ℕ) : IsClosedSchemeExistsPred d b 0 (1 : (MvPolynomial τ ℤ)[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  simp only [zero_mul]
  rw [coeff_one]
  split_ifs
  · exact Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.PolynomialRingsNs1716.mvpoly_poly_eq_lem_34
  · exact mvpoly_poly_eq_lem_798 0

theorem polynomial_rings_prop_of_mvpoly_poly_lem_590 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : IsClosedSchemeExistsPred d b k X) (hF : Sized2 d b F) :
    IsClosedSchemeExistsPred d b (k + 1) (X * F) := by
  refine polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_874 hX hF) (by ring_nf; omega) ?_
  nlinarith

theorem polynomial_rings_prop_of_mvpoly_poly_lem_836 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : IsClosedSchemeExistsPred d b k X) (hF : Sized2 d b F) (j : ℕ) :
    IsClosedSchemeExistsPred d b (k + j) (X * F ^ j) := by
  induction j with
  | zero => simpa using hX
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_590 ih hF

omit [Fintype ι] in
theorem sum_prod_mem_of_mvpoly_poly_lem_28 {d b : ℕ} (A : ι → (MvPolynomial τ ℤ)[X]) (hA : ∀ l, Sized2 d b (A l)) (m : ι → ℕ)
    (s : Finset ι) : IsClosedSchemeExistsPred d b (∑ l ∈ s, m l) (∏ l ∈ s, A l ^ m l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_coeff_eq_lem_150 d b
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, add_comm]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_836 ih (hA a) _

theorem mvpoly_poly_sum_le_lem {d b k k' : ℕ} {F : (MvPolynomial τ ℤ)[X]} (h : IsClosedSchemeExistsPred d b k F) (hk : k ≤ k') : IsClosedSchemeExistsPred d b k' F :=
  polynomial_rings_prop_lem_1226 h (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul hk (by nlinarith))

omit [Fintype ι] in
theorem sum_mem_of_mvpoly_poly_lem_46 {κ : Type} (s : Finset κ) (c : κ → ℤ) {e : ℕ} (hc : ∑ i ∈ s, (c i).natAbs ≤ 2 ^ e) {d b : ℕ}
    (T : κ → (MvPolynomial τ ℤ)[X]) (hT : ∀ i ∈ s, Sized2 d b (T i)) : Sized2 d (b + e) (∑ i ∈ s, c i • T i) := by
  classical
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le _ _).trans (hT i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · rw [coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans ((hT i hi).2 k |>.1.trans (Nat.le_add_right _ _))
  · show Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.IsMvpolyPolySuppLePred22 _ ≤ _
    refine (Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.PolynomialRingsNs1482.sum_le_of_mvpoly_poly_lem_34
      Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.supp_subset_lem_44 s _).trans ?_
    have h_abs_hyp_36 : ∀ i ∈ s, Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.IsMvpolyPolySuppLePred22 ((c i • T i).coeff k) ≤ (c i).natAbs * 2 ^ b := by
      intro i hi
      rw [coeff_smul]
      have h2 : Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.IsMvpolyPolySuppLePred22 ((T i).coeff k) ≤ 2 ^ b := ((hT i hi).2 k).2
      refine le_trans ?_ (Nat.mul_le_mul_left _ h2)
      unfold Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.IsMvpolyPolySuppLePred22
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
        (Finset.sum_le_sum fun a _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
    calc _ ≤ ∑ i ∈ s, (c i).natAbs * 2 ^ b := Finset.sum_le_sum h_abs_hyp_36
      _ = (∑ i ∈ s, (c i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ e * 2 ^ b := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (b + e) := by rw [← pow_add, add_comm]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_854 {d b D : ℕ} (ρ : MvPolynomial ι ℤ) (hρ : Bounded2 D ρ) (A : ι → (MvPolynomial τ ℤ)[X])
    (B : (MvPolynomial τ ℤ)[X]) (hA : ∀ l, Sized2 d b (A l)) (hB : Sized2 d b B) :
    Sized2 (D * d) (D * (b + D * d + 1) + D) (IsMvpolyPolySuppLePred16 ρ A B D) := by
  classical
  have h_abs_hyp_36 : ∀ m ∈ ρ.support, IsClosedSchemeExistsPred d b D ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l)) := by
    intro m hm
    have hm' : ∑ l, m l ≤ D := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact h.trans hρ.1
    have := polynomial_rings_prop_of_mvpoly_poly_lem_836 (sum_prod_mem_of_mvpoly_poly_lem_28 A hA (fun l => m l) Finset.univ) hB (D - ∑ l, m l)
    rwa [Nat.add_sub_cancel' hm'] at this
  have h := sum_mem_of_mvpoly_poly_lem_46 ρ.support (fun m => ρ.coeff m) (e := D) hρ.2 _ h_abs_hyp_36
  exact polynomial_rings_prop_lem_1226 h le_rfl (by omega)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.WittSubspaceNs908
