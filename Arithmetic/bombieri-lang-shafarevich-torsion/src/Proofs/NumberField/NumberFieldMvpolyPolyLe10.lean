import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.NumberField.NumberFieldMvpolyPolyEq
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.Derivation.DerivationMvpolyFinset5
import Proofs.NumberField.NumberFieldMvpolyPoly34
import Proofs.MvPolynomial.MvpolyRingHomAlgHom7
import Proofs.NumberField.NumberFieldMvpolyPolyLe11

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs669

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E

noncomputable section

theorem aux_le_lem_2632 (δ : ℕ) (hδ : 1024 ≤ δ) : auxDef_13698 δ + 1 ≤ δ ^ 15 := by
  have h1 : 11 ^ 10 ≤ δ ^ 4 := (show 11 ^ 10 ≤ 1024 ^ 4 by norm_num).trans (Nat.pow_le_pow_left hδ 4)
  have : auxDef_13698 δ ≤ δ ^ 14 := by
    unfold auxDef_13698 aux_sym_7793
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ h1
      _ = δ ^ 14 := by rw [← pow_add]
  have h3 : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
  calc auxDef_13698 δ + 1 ≤ δ ^ 14 + δ ^ 14 := by omega
    _ ≤ δ ^ 15 := aux_le_lem_4918 (by omega) (by      norm_num) (by norm_num)

theorem le_of_poly_coeff_lem_7 (δ : ℕ) (hδ : 1024 ≤ δ) (N : Polynomial aux_sym_703) (h_step_3918 : N.natDegree ≤ auxDef_13698 δ)
    (h_step_25440 : ∀ i, aux_sym_1060 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    aux_sym_2030 N ≤ 2 ^ δ ^ 314 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  rw [coeff_sum_eq_of_poly_lem_26 N _ Polynomial.supp_subset_range_natDegree_succ]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h_step_25440 i).trans ?_
  rw [Finset.card_range, smul_eq_mul]
  have hB : 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ δ ^ 313 := by
    have : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
      exact (Nat.add_le_add_left this _).trans (aux_le_lem_4918 h2 (by norm_num) (by norm_num))
    exact aux_decl_118 h2 le_rfl (aux_lem_7976 h1 (aux_le_lem_9910 this) le_rfl le_rfl) (by norm_num) (by norm_num)
  exact aux_decl_118 h2 (aux_le_lem_9910 ((Nat.succ_le_succ h_step_3918).trans (aux_le_lem_2632 δ hδ))) hB (by norm_num) (by norm_num)

theorem aux_sym_10381 (δ T' : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) : T' + auxDef_7947 δ ≤ δ ^ 674 :=
  (Nat.add_le_add_right hT' _).trans (aux_le_lem_4918 (by omega) (by norm_num) (by norm_num))

theorem le_of_poly_finset_lem_11 (δ T' c : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) (hc : c ≤ 3 * δ ^ 24)
    (lam : Fin 10 → aux_sym_703) (h_step_20137 : ∀ i, aux_sym_1060 (lam i) ≤ 2 ^ (δ ^ 2)) (N aux_sym_8204 : Polynomial aux_sym_703) (α β' : aux_sym_703)
    (h_step_3918 : N.natDegree ≤ auxDef_13698 δ)
    (h_step_25440 : ∀ i, aux_sym_1060 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14))
    (hk : aux_sym_8204.natDegree ≤ δ ^ 43)
    (h_step_43576 : ∑ n ∈ Finset.range (aux_sym_8204.natDegree + 1), aux_sym_1060 (aux_sym_8204.coeff n) ≤ 2 ^ (δ ^ 892))
    (h_step_26521 : aux_sym_1060 α ≤ 2 ^ (δ ^ 1530)) (h_step_29713 : aux_sym_1060 β' ≤ 2 ^ (δ ^ 1530)) :
    aux_sym_2030 (polyFinsetCoeffDef_11 lam (auxDef_7947 δ) T' c N aux_sym_8204 α β') ≤ 2 ^ δ ^ 1533 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set T := T' + auxDef_7947 δ with h_step_53689
  have hT := aux_sym_10381 δ T' hδ hT'
  have aux_sym_9572 : 1 ≤ T := by
    have : 1 ≤ auxDef_7947 δ := Nat.one_le_pow _ _ (by omega)
    omega
  have h_step_40809 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  set P := aux_sym_2030 (polyFinsetSumDef_3 (auxDef_7947 δ) T c) * (2 ^ (δ ^ 2)) ^ (2 * T) + 1 with hP
  have h_step_52942 := (poly_le_lem_117 lam _ hM h_step_20137 (auxDef_7947 δ) T c).trans (Nat.le_succ _)
  refine (poly_finset_le_lem_9 lam (auxDef_7947 δ) T' c N aux_sym_8204 α β' P (by omega) h_step_52942).trans ?_
  have h_step_16102 : T.factorial ≤ 2 ^ δ ^ 1348 := aux_le_lem_5799 h1 hT
  have hμf : (auxDef_7947 δ).factorial ≤ 2 ^ δ ^ 56 := aux_le_lem_5799 h1 (le_of_eq rfl)
  have hc3 : (c + 1) ^ 3 ≤ 2 ^ δ ^ 26 := by
    have : c + 1 ≤ δ ^ 25 := by
      have : 3 * δ ^ 24 + 1 ≤ δ * δ ^ 24 := by
        have := Nat.one_le_pow 24 δ (by omega); nlinarith
      have e : δ ^ 25 = δ * δ ^ 24 := by rw [← pow_succ']
      omega
    exact aux_lem_7976 h1 (aux_le_lem_9910 this) (show 3 ≤ δ ^ 1 by rw [pow_one]; omega) le_rfl
  have h_step_40367 : (100 * T) ^ T ≤ 2 ^ δ ^ 1349 := by
    have : 100 * T ≤ δ ^ 675 := by rw [← h_step_40809]; exact Nat.mul_le_mul (by omega) hT
    exact aux_lem_7976 h1 (aux_le_lem_9910 this) hT (by norm_num)
  have h_step_20833 : 3 * T + 1 ≤ 2 ^ δ ^ 675 := by
    refine aux_le_lem_9910 ?_
    rw [← h_step_40809]; nlinarith
  have h_step_24407 : (2 ^ (δ ^ 2)) ^ (2 * T) ≤ 2 ^ δ ^ 677 := by
    have : 2 * T ≤ δ ^ 675 := by rw [← h_step_40809]; exact Nat.mul_le_mul (by omega) hT
    exact aux_lem_7976 h1 (le_refl _) this (by norm_num)
  have hb1 : (c + 1) ^ 3 * (auxDef_7947 δ).factorial ≤ 2 ^ δ ^ 57 := aux_decl_118 h2 hc3 hμf (by norm_num) (by norm_num)
  have hb2 : (c + 1) ^ 3 * (auxDef_7947 δ).factorial * T.factorial ≤ 2 ^ δ ^ 1349 :=
    aux_decl_118 h2 hb1 h_step_16102 (by norm_num) (by norm_num)
  have h_step_52102 : (c + 1) ^ 3 * (auxDef_7947 δ).factorial * T.factorial * (100 * T) ^ T ≤ 2 ^ δ ^ 1350 :=
    aux_decl_118 h2 hb2 h_step_40367 (by norm_num) (by norm_num)
  have hb : aux_sym_2030 (polyFinsetSumDef_3 (auxDef_7947 δ) T c) ≤ 2 ^ δ ^ 1351 := (aux_le_lem_1549 _ _ _).trans
    (aux_decl_118 h2 h_step_20833 h_step_52102 (by norm_num) (by norm_num))
  have hPb : P ≤ 2 ^ δ ^ 1353 :=
    aux_decl_728 h2 (aux_decl_118 (e := 1352) h2 hb h_step_24407 (by norm_num) (by norm_num)) (show 1 ≤ 2 ^ δ ^ 0 by simp) (by norm_num) (by norm_num)
  have h_step_13890 : P ^ aux_sym_8204.natDegree ≤ 2 ^ δ ^ 1396 := aux_lem_7976 h1 hPb hk (by norm_num)
  have h_step_35489 : T.factorial ^ aux_sym_8204.natDegree ≤ 2 ^ δ ^ 1391 := aux_lem_7976 h1 h_step_16102 hk (by norm_num)
  have hN := le_of_poly_coeff_lem_7 δ hδ N h_step_3918 h_step_25440
  have f1 : T.factorial ^ aux_sym_8204.natDegree * aux_sym_1060 α ≤ 2 ^ δ ^ 1531 := aux_decl_118 h2 h_step_35489 h_step_26521 (by norm_num) (by norm_num)
  have f2 : T.factorial ^ aux_sym_8204.natDegree * aux_sym_1060 α * aux_sym_2030 N ≤ 2 ^ δ ^ 1532 :=
    aux_decl_118 h2 f1 hN (by norm_num) (by norm_num)
  have g1 : (∑ n ∈ Finset.range (aux_sym_8204.natDegree + 1), aux_sym_1060 (aux_sym_8204.coeff n)) * T.factorial ^ aux_sym_8204.natDegree ≤
      2 ^ δ ^ 1392 := aux_decl_118 h2 h_step_43576 h_step_35489 (by norm_num) (by norm_num)
  have g2 : (∑ n ∈ Finset.range (aux_sym_8204.natDegree + 1), aux_sym_1060 (aux_sym_8204.coeff n)) * T.factorial ^ aux_sym_8204.natDegree *
      P ^ aux_sym_8204.natDegree ≤ 2 ^ δ ^ 1397 := aux_decl_118 h2 g1 h_step_13890 (by norm_num) (by norm_num)
  have aux_sym_8244 := aux_decl_118 h2 h_step_29713 g2 (show 1530 < 1531 by norm_num) (by norm_num)
  exact aux_decl_728 h2 f2 aux_sym_8244 (by norm_num) (by norm_num)

theorem aeval_le_of_number_field_poly_lem_3 {F : Type*} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
    (h_step_111 : Fin 10 → F) (h_step_49982 : ∀ i, Core.numberFieldDef_19 p (h_step_111 i) ≤ 1) (t : F) (ht : Core.numberFieldDef_19 p t ≤ 1) (T' : ℕ)
    (h_step_20030 : aux_sym_703) (Rel A : Fin 10 → Polynomial aux_sym_703) (s : Finset (Fin 10))
    (hcong : ∀ i < T', (Polynomial.C h_step_20030 - ∑ j ∈ s, A j * Rel j).coeff i = 0)
    (hrel : ∀ j ∈ s, Core.numberFieldDef_19 p (((Rel j).map (ev h_step_111)).eval t) ≤ Core.numberFieldDef_19 p t ^ T') :
    Core.numberFieldDef_19 p (aeval h_step_111 h_step_20030) ≤ Core.numberFieldDef_19 p t ^ T' := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.2 hcong
  have h := congrArg (fun P => (P.map (ev h_step_111)).eval t) hQ
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  have e : aeval h_step_111 h_step_20030 = ∑ j ∈ s, ((A j).map (ev h_step_111)).eval t * ((Rel j).map (ev h_step_111)).eval t +
      t ^ T' * (Q.map (ev h_step_111)).eval t := by
    rw [← h]; simp [ev]
  have hpos : 0 ≤ Core.numberFieldDef_19 p t ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
  rw [e]
  refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F p _ _).trans (max_le ?_ ?_)
  · refine sum_le_of_finset_lem_115 p _ _ _ hpos fun j hj => ?_
    rw [aux_eq_lem_8146]
    have ha : Core.numberFieldDef_19 p (((A j).map (ev h_step_111)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact eval_le_of_poly_lem_10 p h_step_111 h_step_49982 _ t ht
    calc _ ≤ 1 * Core.numberFieldDef_19 p t ^ T' := mul_le_mul ha (hrel j hj) (AbsoluteValue.nonneg _ _) zero_le_one
      _ = _ := one_mul _
  · show Core.numberFieldDef_19 p _ ≤ _
    rw [aux_eq_lem_8146, aux_eq_lem_1386]
    have hq : Core.numberFieldDef_19 p ((Q.map (ev h_step_111)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact eval_le_of_poly_lem_10 p h_step_111 h_step_49982 _ t ht
    calc _ ≤ Core.numberFieldDef_19 p t ^ T' * 1 := mul_le_mul_of_nonneg_left hq hpos
      _ = _ := mul_one _

def aux_decl_477 (z D1 : ℕ) (ι : Fin z → Fin D1) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if h : k.val < z then (ι ⟨k.val, h⟩).val else 0

theorem aux_lt_lem_701 (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) :
    aux_decl_477 z D1 ι k = if h : k.val < z then (ι ⟨k.val, h⟩).val else 0 := by
  simp [aux_decl_477]

theorem aux_injective_lem_235 (z D1 : ℕ) (hz : z ≤ 10) : Function.Injective (aux_decl_477 z D1) := by
  intro a b h
  funext k
  have := DFunLike.congr_fun h ⟨k.val, by omega⟩
  simp only [aux_lt_lem_701, k.isLt, dif_pos] at this
  exact Fin.ext this

theorem aux_le_lem_8654 (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) : aux_decl_477 z D1 ι k ≤ D1 := by
  rw [aux_lt_lem_701]; split_ifs <;> omega

theorem mvpoly_le_lem_267 (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (aux_decl_477 z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc _ ≤ ∑ _k : Fin 10, D1 := Finset.sum_le_sum fun k _ => aux_le_lem_8654 z D1 ι k
    _ = 10 * D1 := by simp

theorem aux_subset_lem_26 (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (aux_decl_477 z D1 ι) (1 : ℤ)).vars ⊆ aux_sym_5967 z := by
  rw [vars_monomial one_ne_zero]
  intro k hk
  rw [Finsupp.mem_support_iff, aux_lt_lem_701] at hk
  simp only [aux_sym_5967, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h; exact hk (dif_neg h)

theorem aux_le_lem_4222 (e : Fin 10 →₀ ℕ) : aux_sym_1060 (monomial e (1 : ℤ)) ≤ 1 := by
  classical
  rw [aux_sym_1060, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  rfl

theorem coeff_sum_eq_lem_37 (z D1 : ℕ) (hz : z ≤ 10) (v : (Fin z → Fin D1) → ℤ) (h_step_55939 : Fin z → Fin D1) :
    (∑ ι, v ι • monomial (aux_decl_477 z D1 ι) (1 : ℤ)).coeff (aux_decl_477 z D1 h_step_55939) = v h_step_55939 := by
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single h_step_55939 (fun b _ hb => by rw [if_neg ((aux_injective_lem_235 z D1 hz).ne hb), mul_zero])
    (by simp)]
  simp

theorem sum_subset_lem (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (aux_decl_477 z D1 ι) (1 : ℤ)).vars ⊆ aux_sym_5967 z := by
  classical
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun ι _ => ?_)
  rw [smul_eq_C_mul]
  refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) (aux_subset_lem_26 z D1 ι))

theorem mvpoly_sum_le_lem_7 (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (aux_decl_477 z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ =>
    (totalDegree_smul_le _ _).trans (mvpoly_le_lem_267 z D1 ι))

theorem sum_le_lem_404 (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) (B : ℕ) (aux_sym_6589 : ∀ ι, (v ι).natAbs ≤ B) :
    aux_sym_1060 (∑ ι, v ι • monomial (aux_decl_477 z D1 ι) (1 : ℤ)) ≤ D1 ^ z * B := by
  refine ((aux_lem_18040 _ _ _ _).1).trans ?_
  calc _ ≤ ∑ _ι : Fin z → Fin D1, B := Finset.sum_le_sum fun ι _ => by
        rw [smul_eq_C_mul]
        refine (aux_le_lem_3409 _ _).trans ?_
        calc _ ≤ (v ι).natAbs * 1 := Nat.mul_le_mul (aux_le_lem_3583 _) (aux_le_lem_4222 _)
          _ ≤ B := by rw [mul_one]; exact aux_sym_6589 ι
    _ = D1 ^ z * B := by simp

theorem aux_subset_lem_43 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (auxDef_696 j c i).vars ⊆ {i, j} := by
  classical
  unfold auxDef_696
  split_ifs
  · refine (vars_sub_subset _).trans (Finset.union_subset ?_ ?_)
    · rw [vars_X]; simp
    · refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) ?_)
      rw [vars_X]; simp
  · rw [vars_X]; simp

end
end aux_sym_8266.X.AuxNs669
