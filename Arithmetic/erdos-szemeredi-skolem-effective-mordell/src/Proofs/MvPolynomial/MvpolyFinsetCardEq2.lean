module
public import Proofs.NumberField.NumberFieldMvpolyFinrank35

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620.AuxNs3439.AuxNs409

open MvPolynomial aux_sym_5167.AuxNs4620 aux_sym_5167.V.aux_sym_7037

namespace AuxNs5374

theorem coeff_sum_eq_of_mvpoly_lem_78 {σ : Type} (P : MvPolynomial σ ℤ) {U : Finset (σ →₀ ℕ)}
    (hU : P.support ⊆ U) : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ U, (P.coeff m).natAbs := by
  refine Finset.sum_subset hU fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]

theorem coeff_sum_le_of_mvpoly_lem_11 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_78 (P + Q) (MvPolynomial.support_add (p := P) (q := Q)),
    coeff_sum_eq_of_mvpoly_lem_78 P (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_mvpoly_lem_78 Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [hcoeff]
  exact Int.natAbs_add_le _ _

theorem coeff_sum_eq_of_mvpoly_lem_6 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ (-P).support, ((-P).coeff m).natAbs = ∑ m ∈ P.support, (P.coeff m).natAbs := by
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem mvpoly_coeff_eq_lem_18 {σ : Type} (i : σ) :
    ∑ m ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff m).natAbs = 1 := by
  classical
  simp [MvPolynomial.support_X]

theorem aux_sym_6714 {σ : Type} {s g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 s P) (hsg : s ≤ g) :
    aux_sym_388 g P :=
  ⟨hP.1.trans hsg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hsg)⟩

theorem aux_sym_10023 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2

theorem injective_of_finset_lem_5 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) : Function.Injective (finsetDef_248 n T) := by
  intro b c h
  unfold finsetDef_248 at h
  by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;> simp_all

theorem mvpoly_le_of_finset_lem_2 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    (auxDef_3248 n T a).totalDegree ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [auxDef_3248]
  | succ j => simp [auxDef_3248, totalDegree_X]

theorem coeff_sum_le_of_finset_lem {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    ∑ m ∈ (auxDef_3248 n T a).support, ((auxDef_3248 n T a).coeff m).natAbs ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [auxDef_3248]
  | succ j => simp only [auxDef_3248, Fin.cases_succ]; rw [mvpoly_coeff_eq_lem_18]

theorem mvpoly_of_finset_lem {k n g : ℕ} (T : Finset (Fin (k + 1))) (p : Fin n × Fin (k + 2)) (hg : 2 ≤ g) :
    aux_sym_388 g (X (.inr (.inr p)) - X (.inl (.inr p.1)) + auxDef_3248 n T p.2 : MvPolynomial (AuxStruct9 k n T) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega
    · exact (mvpoly_le_of_finset_lem_2 n T p.2).trans (by omega)
  · have aux_sym_5406 : 4 ≤ 2 ^ g := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    rw [sub_eq_add_neg]
    refine (coeff_sum_le_of_mvpoly_lem_11 _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (coeff_sum_le_of_mvpoly_lem_11 _ _) _) ?_
    rw [coeff_sum_eq_of_mvpoly_lem_6, mvpoly_coeff_eq_lem_18, mvpoly_coeff_eq_lem_18]
    have := coeff_sum_le_of_finset_lem n T p.2
    omega

theorem card_le_of_finset_lem_80 (k n : ℕ) (T : Finset (Fin (k + 1))) : Fintype.card (AuxStruct9 k n T) ≤ (k + 3) * (n + 2) := by
  have hT : Fintype.card T ≤ k + 1 := by
    simpa using T.card_le_univ
  have hcompl : Fintype.card {b : Fin (k + 1) // b ∉ T} ≤ k + 1 := by
    exact (Fintype.card_subtype_le _).trans (by simp)
  simp only [AuxStruct9, finsetDef_439, finsetDef_287, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end AuxNs5374

open AuxNs5374 in
theorem aux_sym_1228 : AuxNs5374 := by
  intro k n s g T E hE hsg hg
  refine ⟨card_le_of_finset_lem_80 k n T, fun i => ?_⟩
  rcases i with b | p
  · exact aux_sym_10023 (injective_of_finset_lem_5 n T) (aux_sym_6714 (hE b.1) hsg)
  · exact mvpoly_of_finset_lem T p hg

end aux_sym_5167.AuxNs4620.AuxNs3439.AuxNs409
