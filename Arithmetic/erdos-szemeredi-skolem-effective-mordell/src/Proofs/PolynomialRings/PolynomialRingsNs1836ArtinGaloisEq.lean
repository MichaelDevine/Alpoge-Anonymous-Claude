module
public import Proofs.PolynomialRings.PolynomialRingsNs1836PolynomialRingsNs340

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1836
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1364

variable {κ : Type}

def artin_galois_eq_lem_7100 (H : MvPolynomial (Option κ) ℤ) : MvPolynomial κ ℤ :=
  ∑ m ∈ H.support, monomial (Finsupp.some m) (H.coeff m)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_218 {A : Type} [CommRing A] (z : κ → A) (H : MvPolynomial (Option κ) ℤ) :
    aeval (fun o => o.elim 1 z) H = aeval z (artin_galois_eq_lem_7100 H) := by
  conv_lhs => rw [H.as_sum]
  simp only [artin_galois_eq_lem_7100, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [Finsupp.prod_option_index]
  · simp
  · intro o; simp
  · intro o a b; exact pow_add _ _ _

theorem deg_eq_lem_20 [Fintype κ] (m : Option κ →₀ ℕ) :
    Finsupp.degree m = m none + Finsupp.degree (Finsupp.some m) := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp [Finsupp.some_apply]

theorem polynomial_rings_eq_of_deg_lem_4 [Fintype κ] (k : ℕ) {m₁ m₂ : Option κ →₀ ℕ} (h₁ : Finsupp.degree m₁ = k)
    (h₂ : Finsupp.degree m₂ = k) (h : Finsupp.some m₁ = Finsupp.some m₂) : m₁ = m₂ := by
  have e₁ := deg_eq_lem_20 m₁
  have e₂ := deg_eq_lem_20 m₂
  rw [h] at e₁
  have hn : m₁ none = m₂ none := by omega
  ext o
  cases o with
  | none => exact hn
  | some i => simpa [Finsupp.some_apply] using DFunLike.congr_fun h i

theorem deg_eq_of_mvpoly_poly_lem_10 {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m : Option κ →₀ ℕ} (hm : m ∈ H.support) : Finsupp.degree m = k := by
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hm)

theorem coeff_eq_of_mvpoly_poly_lem_170 [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m₀ : Option κ →₀ ℕ} (hm₀ : m₀ ∈ H.support) : (artin_galois_eq_lem_7100 H).coeff (Finsupp.some m₀) = H.coeff m₀ := by
  classical
  rw [artin_galois_eq_lem_7100, coeff_sum, Finset.sum_eq_single m₀]
  · simp [coeff_monomial]
  · intro m hm coeff_ne_zero_of_val_lem
    rw [coeff_monomial, if_neg]
    intro h
    exact coeff_ne_zero_of_val_lem (polynomial_rings_eq_of_deg_lem_4 k (deg_eq_of_mvpoly_poly_lem_10 hH hm) (deg_eq_of_mvpoly_poly_lem_10 hH hm₀) h)
  · intro h
    exact absurd hm₀ h

theorem supp_subset_of_mvpoly_poly_lem [DecidableEq κ] (H : MvPolynomial (Option κ) ℤ) :
    (artin_galois_eq_lem_7100 H).support ⊆ H.support.image Finsupp.some := by
  intro m' hm'
  obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp (support_sum hm')
  have h := support_monomial_subset hm'
  rw [Finset.mem_singleton] at h
  exact Finset.mem_image.mpr ⟨m, hm, h.symm⟩

theorem tot_deg_le_of_mvpoly_poly_lem_244 [Fintype κ] (H : MvPolynomial (Option κ) ℤ) :
    (artin_galois_eq_lem_7100 H).totalDegree ≤ H.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (supp_subset_of_mvpoly_poly_lem H hm')
  calc ((Finsupp.some m).sum fun _ e => e) = Finsupp.degree (Finsupp.some m) := rfl
    _ ≤ Finsupp.degree m := by rw [deg_eq_lem_20 m]; omega
    _ ≤ H.totalDegree := le_totalDegree hm

theorem card_supp_le_of_mvpoly_poly_lem_30 [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {n : ℕ} (hd : H.totalDegree ≤ n) :
    H.support.card ≤ (n + 1) ^ (Fintype.card κ + 1) := by
  classical
  have key : ∀ m ∈ H.support, ∀ o, m o < n + 1 := fun m hm o =>
    Nat.lt_succ_of_le ((Finsupp.le_degree o m).trans ((le_totalDegree hm).trans hd))
  calc H.support.card ≤ (Fintype.piFinset fun _ : Option κ => Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) ?_ ?_
        · intro m hm
          exact Fintype.mem_piFinset.mpr fun o => Finset.mem_range.mpr (key m hm o)
        · intro m₁ _ m₂ _ h
          exact DFunLike.coe_injective h
    _ = (n + 1) ^ (Fintype.card κ + 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
          Fintype.card_option]

theorem card_supp_le_of_mvpoly_poly_lem_20 [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k n : ℕ} (hH : H.IsHomogeneous k)
    (hc : ∀ m, (H.coeff m).natAbs ≤ n) :
    ∑ m ∈ (artin_galois_eq_lem_7100 H).support, ((artin_galois_eq_lem_7100 H).coeff m).natAbs ≤ H.support.card * n := by
  classical
  calc ∑ m ∈ (artin_galois_eq_lem_7100 H).support, ((artin_galois_eq_lem_7100 H).coeff m).natAbs
      ≤ ∑ m ∈ H.support.image Finsupp.some, ((artin_galois_eq_lem_7100 H).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset (supp_subset_of_mvpoly_poly_lem H)
    _ = ∑ m ∈ H.support, ((artin_galois_eq_lem_7100 H).coeff (Finsupp.some m)).natAbs :=
        Finset.sum_image fun m₁ h₁ m₂ h₂ h => polynomial_rings_eq_of_deg_lem_4 k (deg_eq_of_mvpoly_poly_lem_10 hH h₁) (deg_eq_of_mvpoly_poly_lem_10 hH h₂) h
    _ = ∑ m ∈ H.support, (H.coeff m).natAbs :=
        Finset.sum_congr rfl fun m hm => by rw [coeff_eq_of_mvpoly_poly_lem_170 hH hm]
    _ ≤ ∑ _m ∈ H.support, n := Finset.sum_le_sum fun m _ => hc m
    _ = H.support.card * n := by rw [Finset.sum_const, smul_eq_mul]

end PolynomialRingsNs1364

open PolynomialRingsNs1364 in
public theorem card_eq_lem_226 : PolynomialRingsNs1364 := by
  unfold Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1836.PolynomialRingsNs1364
  intro κ _ n k H h_ne_zero_hyp_280 hH hd hc
  classical
  have deriv_coeff_nat_deg_le_lem_6 : (n + 1) ^ (Fintype.card κ + 1) * (n + 1) = (n + 1) ^ (Fintype.card κ + 2) := by
    rw [← pow_succ]
  have hn : n ≤ (n + 1) ^ (Fintype.card κ + 2) :=
    calc n ≤ (n + 1) ^ 1 := by rw [pow_one]; omega
      _ ≤ (n + 1) ^ (Fintype.card κ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨artin_galois_eq_lem_7100 H, ?_, ?_, fun A _ z => polynomial_rings_eq_of_mvpoly_poly_lem_218 z H⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h_ne_zero_hyp_280
    intro h0
    have h := coeff_eq_of_mvpoly_poly_lem_170 hH (mem_support_iff.mpr hm)
    exact hm (by simpa [h0] using h.symm)
  · refine And.intro ((tot_deg_le_of_mvpoly_poly_lem_244 H).trans (hd.trans hn)) ?_
    calc ∑ m ∈ (artin_galois_eq_lem_7100 H).support, ((artin_galois_eq_lem_7100 H).coeff m).natAbs ≤ H.support.card * n := card_supp_le_of_mvpoly_poly_lem_20 hH hc
      _ ≤ (n + 1) ^ (Fintype.card κ + 1) * (n + 1) := Nat.mul_le_mul (card_supp_le_of_mvpoly_poly_lem_30 hd) (by omega)
      _ = (n + 1) ^ (Fintype.card κ + 2) := deriv_coeff_nat_deg_le_lem_6
      _ ≤ 2 ^ (n + 1) ^ (Fintype.card κ + 2) := (Nat.lt_two_pow_self (n := _)).le

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1836
