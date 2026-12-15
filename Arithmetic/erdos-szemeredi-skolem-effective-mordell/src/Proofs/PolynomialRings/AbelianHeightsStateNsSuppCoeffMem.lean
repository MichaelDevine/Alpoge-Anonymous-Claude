module
public import Proofs.AbelianHeights.AbelianHeightsStateNsPolynomialRingsNs1804

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities.AbelianHeightsStateNs

open MvPolynomial Arithmetic2.AbelianHeightsRootsNs Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1804

theorem supp_coeff_mem_of_mvpoly_poly_lem_164 {σ : Type} (P : MvPolynomial σ ℤ) {U : Finset (σ →₀ ℕ)}
    (hU : P.support ⊆ U) : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ U, (P.coeff m).natAbs := by
  refine Finset.sum_subset hU fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]

theorem supp_coeff_le_of_mvpoly_poly_lem_50 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  rw [supp_coeff_mem_of_mvpoly_poly_lem_164 (P + Q) (MvPolynomial.support_add (p := P) (q := Q)),
    supp_coeff_mem_of_mvpoly_poly_lem_164 P (Finset.subset_union_left (s₂ := Q.support)),
    supp_coeff_mem_of_mvpoly_poly_lem_164 Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [hcoeff]
  exact Int.natAbs_add_le _ _

theorem supp_coeff_mem_of_mvpoly_poly_lem_14 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ (-P).support, ((-P).coeff m).natAbs = ∑ m ∈ P.support, (P.coeff m).natAbs := by
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem mvpoly_poly_supp_mem_lem_22 {σ : Type} (i : σ) :
    ∑ m ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff m).natAbs = 1 := by
  classical
  simp [MvPolynomial.support_X]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {s g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 s P) (hsg : s ≤ g) :
    Bounded2 g P :=
  ⟨hP.1.trans hsg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hsg)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2

theorem inj_tot_deg_le_lem {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) : Function.Injective (mvpolyPolyDef_810 n T) := by
  intro b c h
  unfold mvpolyPolyDef_810 at h
  by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;> simp_all

theorem tot_deg_le_lem_80 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    (mvpolyPolyAbsDef_14 n T a).totalDegree ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [mvpolyPolyAbsDef_14]
  | succ j => simp [mvpolyPolyAbsDef_14, totalDegree_X]

theorem supp_coeff_sum_le_lem_8 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    ∑ m ∈ (mvpolyPolyAbsDef_14 n T a).support, ((mvpolyPolyAbsDef_14 n T a).coeff m).natAbs ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [mvpolyPolyAbsDef_14]
  | succ j => simp only [mvpolyPolyAbsDef_14, Fin.cases_succ]; rw [mvpoly_poly_supp_mem_lem_22]

theorem mvpoly_poly_prop_lem_28 {k n g : ℕ} (T : Finset (Fin (k + 1))) (p : Fin n × Fin (k + 2)) (hg : 2 ≤ g) :
    Bounded2 g (X (.inr (.inr p)) - X (.inl (.inr p.1)) + mvpolyPolyAbsDef_14 n T p.2 : MvPolynomial (SchemesCurvesNs6 k n T) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega
    · exact (tot_deg_le_lem_80 n T p.2).trans (by omega)
  · have deriv_coeff_nat_deg_le_lem_6 : 4 ≤ 2 ^ g := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    rw [sub_eq_add_neg]
    refine (supp_coeff_le_of_mvpoly_poly_lem_50 _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (supp_coeff_le_of_mvpoly_poly_lem_50 _ _) _) ?_
    rw [supp_coeff_mem_of_mvpoly_poly_lem_14, mvpoly_poly_supp_mem_lem_22, mvpoly_poly_supp_mem_lem_22]
    have := supp_coeff_sum_le_lem_8 n T p.2
    omega

theorem card_le_lem_1234 (k n : ℕ) (T : Finset (Fin (k + 1))) : Fintype.card (SchemesCurvesNs6 k n T) ≤ (k + 3) * (n + 2) := by
  have hT : Fintype.card T ≤ k + 1 := by
    simpa using T.card_le_univ
  have hcompl : Fintype.card {b : Fin (k + 1) // b ∉ T} ≤ k + 1 := by
    exact (Fintype.card_subtype_le _).trans (by simp)
  simp only [SchemesCurvesNs6, WittSubspaceStruct326, WittSubspaceStruct210, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end PolynomialRingsNs1804

open PolynomialRingsNs1804 in
theorem abs_eq_lem_156 : PolynomialRingsNs1804 := by
  intro k n s g T E hE hsg hg
  refine ⟨card_le_lem_1234 k n T, fun i => ?_⟩
  rcases i with b | p
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 (inj_tot_deg_le_lem n T) (witt_subspace_prop_of_mvpoly_poly_lem_190 (hE b.1) hsg)
  · exact mvpoly_poly_prop_lem_28 T p hg

end Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities.AbelianHeightsStateNs
