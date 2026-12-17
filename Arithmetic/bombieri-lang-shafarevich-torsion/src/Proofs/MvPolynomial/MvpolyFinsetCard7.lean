module
public import Proofs.MvPolynomial.MvpolyCardCoeff

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5474
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs3980

variable {κ : Type}

def aux_sym_7565 (H : MvPolynomial (Option κ) ℤ) : MvPolynomial κ ℤ :=
  ∑ m ∈ H.support, monomial (Finsupp.some m) (H.coeff m)

theorem aeval_eq_lem_22 {A : Type} [CommRing A] (z : κ → A) (H : MvPolynomial (Option κ) ℤ) :
    aeval (fun o => o.elim 1 z) H = aeval z (aux_sym_7565 H) := by
  conv_lhs => rw [H.as_sum]
  simp only [aux_sym_7565, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [Finsupp.prod_option_index]
  · simp
  · intro o; simp
  · intro o a b; exact pow_add _ _ _

theorem finsupp_eq_of_option_lem_2 [Fintype κ] (m : Option κ →₀ ℕ) :
    Finsupp.degree m = m none + Finsupp.degree (Finsupp.some m) := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp [Finsupp.some_apply]

theorem eq_of_finsupp_option_lem [Fintype κ] (k : ℕ) {m₁ m₂ : Option κ →₀ ℕ} (h₁ : Finsupp.degree m₁ = k)
    (h₂ : Finsupp.degree m₂ = k) (h : Finsupp.some m₁ = Finsupp.some m₂) : m₁ = m₂ := by
  have e₁ := finsupp_eq_of_option_lem_2 m₁
  have e₂ := finsupp_eq_of_option_lem_2 m₂
  rw [h] at e₁
  have hn : m₁ none = m₂ none := by omega
  ext o
  cases o with
  | none => exact hn
  | some i => simpa [Finsupp.some_apply] using DFunLike.congr_fun h i

theorem aux_eq_lem_3751 {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m : Option κ →₀ ℕ} (hm : m ∈ H.support) : Finsupp.degree m = k := by
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hm)

theorem coeff_finsupp_eq_of_mvpoly_lem_12 [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m₀ : Option κ →₀ ℕ} (hm₀ : m₀ ∈ H.support) : (aux_sym_7565 H).coeff (Finsupp.some m₀) = H.coeff m₀ := by
  classical
  rw [aux_sym_7565, coeff_sum, Finset.sum_eq_single m₀]
  · simp [coeff_monomial]
  · intro m hm aux_sym_8036
    rw [coeff_monomial, if_neg]
    intro h
    exact aux_sym_8036 (eq_of_finsupp_option_lem k (aux_eq_lem_3751 hH hm) (aux_eq_lem_3751 hH hm₀) h)
  · intro h
    exact absurd hm₀ h

theorem finsupp_subset_of_mvpoly_option_lem [DecidableEq κ] (H : MvPolynomial (Option κ) ℤ) :
    (aux_sym_7565 H).support ⊆ H.support.image Finsupp.some := by
  intro m' hm'
  obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp (support_sum hm')
  have h := support_monomial_subset hm'
  rw [Finset.mem_singleton] at h
  exact Finset.mem_image.mpr ⟨m, hm, h.symm⟩

theorem aux_sym_7246 [Fintype κ] (H : MvPolynomial (Option κ) ℤ) :
    (aux_sym_7565 H).totalDegree ≤ H.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (finsupp_subset_of_mvpoly_option_lem H hm')
  calc ((Finsupp.some m).sum fun _ e => e) = Finsupp.degree (Finsupp.some m) := rfl
    _ ≤ Finsupp.degree m := by rw [finsupp_eq_of_option_lem_2 m]; omega
    _ ≤ H.totalDegree := le_totalDegree hm

theorem aux_le_lem_8643 [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {n : ℕ} (hd : H.totalDegree ≤ n) :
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

theorem card_coeff_le_of_mvpoly_lem_2 [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k n : ℕ} (hH : H.IsHomogeneous k)
    (hc : ∀ m, (H.coeff m).natAbs ≤ n) :
    ∑ m ∈ (aux_sym_7565 H).support, ((aux_sym_7565 H).coeff m).natAbs ≤ H.support.card * n := by
  classical
  calc ∑ m ∈ (aux_sym_7565 H).support, ((aux_sym_7565 H).coeff m).natAbs
      ≤ ∑ m ∈ H.support.image Finsupp.some, ((aux_sym_7565 H).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset (finsupp_subset_of_mvpoly_option_lem H)
    _ = ∑ m ∈ H.support, ((aux_sym_7565 H).coeff (Finsupp.some m)).natAbs :=
        Finset.sum_image fun m₁ h₁ m₂ h₂ h => eq_of_finsupp_option_lem k (aux_eq_lem_3751 hH h₁) (aux_eq_lem_3751 hH h₂) h
    _ = ∑ m ∈ H.support, (H.coeff m).natAbs :=
        Finset.sum_congr rfl fun m hm => by rw [coeff_finsupp_eq_of_mvpoly_lem_12 hH hm]
    _ ≤ ∑ _m ∈ H.support, n := Finset.sum_le_sum fun m _ => hc m
    _ = H.support.card * n := by rw [Finset.sum_const, smul_eq_mul]

end AuxNs3980

open AuxNs3980 in
public theorem aux_lem_10746 : AuxNs3980 := by
  unfold aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5474.AuxNs3980
  intro κ _ n k H h_step_8519 hH hd hc
  classical
  have aux_sym_5406 : (n + 1) ^ (Fintype.card κ + 1) * (n + 1) = (n + 1) ^ (Fintype.card κ + 2) := by
    rw [← pow_succ]
  have hn : n ≤ (n + 1) ^ (Fintype.card κ + 2) :=
    calc n ≤ (n + 1) ^ 1 := by rw [pow_one]; omega
      _ ≤ (n + 1) ^ (Fintype.card κ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨aux_sym_7565 H, ?_, ?_, fun A _ z => aeval_eq_lem_22 z H⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h_step_8519
    intro h0
    have h := coeff_finsupp_eq_of_mvpoly_lem_12 hH (mem_support_iff.mpr hm)
    exact hm (by simpa [h0] using h.symm)
  · refine And.intro ((aux_sym_7246 H).trans (hd.trans hn)) ?_
    calc ∑ m ∈ (aux_sym_7565 H).support, ((aux_sym_7565 H).coeff m).natAbs ≤ H.support.card * n := card_coeff_le_of_mvpoly_lem_2 hH hc
      _ ≤ (n + 1) ^ (Fintype.card κ + 1) * (n + 1) := Nat.mul_le_mul (aux_le_lem_8643 hd) (by omega)
      _ = (n + 1) ^ (Fintype.card κ + 2) := aux_sym_5406
      _ ≤ 2 ^ (n + 1) ^ (Fintype.card κ + 2) := (Nat.lt_two_pow_self (n := _)).le

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5474
