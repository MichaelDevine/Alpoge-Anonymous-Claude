import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.NumberField.NumberFieldMvpolyPolyEq
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.Derivation.DerivationMvpolyFinset5
import Proofs.NumberField.NumberFieldMvpolyPoly34
import Proofs.MvPolynomial.MvpolyRingHomAlgHom7
import Proofs.NumberField.NumberFieldMvpolyPolyLe11
import Proofs.NumberField.NumberFieldMvpolyPolyLe10
import Proofs.MvPolynomial.MvpolyPolyRingHomNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs669

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E

noncomputable section

theorem sum_of_card_lem_7 (δ z D1 T' : ℕ) (hδ : 1024 ≤ δ) (h_step_31806 : z ≤ 10) (h_step_35831 : D1 ≤ δ ^ 673) (hD1 : 1 ≤ D1)
    (h_step_53983 : T' ≤ δ ^ 673) (aux_sym_4350 w : Fin 10) (c1 c2 : Fin 10 → ℕ) (hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1)
    (aux_sym_514 : ∀ i, c2 i ≤ δ ^ 62 + 1) (v : (Fin z → Fin D1) → ℤ)
    (hvb : ∀ ι, |v ι| ≤ 2 ^ ((Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10) *
      (2 * δ ^ 1534 + (Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10)))) :
    AuxStruct232 (bind₁ (auxDef_696 w c1) (bind₁ (auxDef_696 aux_sym_4350 c2) (∑ ι, v ι • monomial (aux_decl_477 z D1 ι) (1 : ℤ))))
      (aux_sym_318 δ) := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set h_step_20030 : aux_sym_703 := ∑ ι, v ι • monomial (aux_decl_477 z D1 ι) (1 : ℤ) with h_step_53958
  have hD0 : 10 * D1 ≤ δ ^ 674 := by
    calc 10 * D1 ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) h_step_35831
      _ = δ ^ 674 := by rw [← pow_succ']
  have h_step_51916 : h_step_20030.totalDegree ≤ δ ^ 674 := (mvpoly_sum_le_lem_7 z D1 v).trans hD0
  have h_step_17152 : D1 ^ z ≤ δ ^ 6730 :=
    calc D1 ^ z ≤ D1 ^ 10 := Nat.pow_le_pow_right hD1 h_step_31806
      _ ≤ (δ ^ 673) ^ 10 := Nat.pow_le_pow_left h_step_35831 10
      _ = δ ^ 6730 := by rw [← pow_mul]
  have h_step_3933 : Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8045 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h_step_50428 : δ ^ 63 * T' ≤ δ ^ 736 := by
      calc _ ≤ δ ^ 63 * δ ^ 673 := Nat.mul_le_mul le_rfl h_step_53983
        _ = δ ^ 736 := by rw [← pow_add]
    have aux_sym_10146 : 10 * D1 + δ ^ 63 * T' + 1 ≤ δ ^ 737 := by
      have a1 : δ ^ 674 ≤ δ ^ 736 := Nat.pow_le_pow_right h1 (by norm_num)
      have a2 : 1 ≤ δ ^ 736 := Nat.one_le_pow _ _ (by omega)
      have a3 : 3 * δ ^ 736 ≤ δ ^ 737 := by
        calc 3 * δ ^ 736 ≤ δ * δ ^ 736 := Nat.mul_le_mul_right _ (by omega)
          _ = δ ^ 737 := by rw [← pow_succ']
      omega
    have aux_sym_10046 : 10 * T' ≤ δ ^ 674 := by
      calc 10 * T' ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) h_step_53983
        _ = δ ^ 674 := by rw [← pow_succ']
    have aux_sym_4544 : 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8044 := by
      calc _ ≤ δ ^ 674 * (δ ^ 737) ^ 10 := Nat.mul_le_mul aux_sym_10046 (Nat.pow_le_pow_left aux_sym_10146 10)
        _ = δ ^ 8044 := by rw [← pow_mul, ← pow_add]
    exact (Nat.add_le_add h_step_17152 aux_sym_4544).trans (aux_le_lem_4918 h2 (by norm_num) (by norm_num))
  set h_step_50390 := Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 with h_step_35141
  have hE : h_step_50390 * (2 * δ ^ 1534 + h_step_50390) ≤ δ ^ 16091 := by
    have : 2 * δ ^ 1534 + h_step_50390 ≤ δ ^ 8046 := by
      have : 2 * δ ^ 1534 ≤ δ ^ 1535 := by
        calc 2 * δ ^ 1534 ≤ δ * δ ^ 1534 := Nat.mul_le_mul_right _ h2
          _ = δ ^ 1535 := by rw [← pow_succ']
      exact (Nat.add_le_add this h_step_3933).trans (aux_le_lem_4918 h2 (by norm_num) (by norm_num))
    calc _ ≤ δ ^ 8045 * δ ^ 8046 := Nat.mul_le_mul h_step_3933 this
      _ = δ ^ 16091 := by rw [← pow_add]
  have h_step_36569 : ∀ ι, (v ι).natAbs ≤ 2 ^ δ ^ 16091 := fun ι => by
    have h4 : (2 : ℤ) ^ (h_step_50390 * (2 * δ ^ 1534 + h_step_50390)) ≤ 2 ^ δ ^ 16091 :=
      pow_le_pow_right₀ (by norm_num) hE
    have h5 := (hvb ι).trans h4
    rw [← Int.natCast_natAbs] at h5
    exact_mod_cast h5
  have h_step_50463 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (aux_le_lem_4918 h2 (by norm_num) (by norm_num))
  have h_step_8262 : δ ^ 14 + 1 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 14 + 1 + 1 ≤ δ ^ 14 + δ ^ 14 by omega).trans (aux_le_lem_4918 h2 (by norm_num) (by norm_num))
  have aux_sym_2568 : aux_sym_1060 h_step_20030 ≤ 2 ^ δ ^ 16092 :=
    (sum_le_lem_404 z D1 v _ h_step_36569).trans (aux_decl_118 h2 (aux_le_lem_9910 h_step_17152) le_rfl (by norm_num) (by norm_num))
  have aux_sym_4641 : aux_sym_1060 (bind₁ (auxDef_696 aux_sym_4350 c2) h_step_20030) ≤ 2 ^ δ ^ 16093 :=
    (mvpoly_le_lem_44 aux_sym_4350 c2 _ aux_sym_514 h_step_20030).trans (aux_decl_118 h2 aux_sym_2568 (aux_lem_7976 h1 (aux_le_lem_9910 h_step_50463) h_step_51916 (show 63 + 674 ≤ 737 by norm_num))
      (by norm_num) (by norm_num))
  have h_step_20129 : (bind₁ (auxDef_696 aux_sym_4350 c2) h_step_20030).totalDegree ≤ δ ^ 674 := by
    rw [mvpoly_eq_lem_133 aux_sym_4350 c2 _ aux_sym_514]; exact h_step_51916
  refine ⟨?_, ?_⟩
  · rw [mvpoly_eq_lem_133 w c1 _ hc1]
    refine h_step_20129.trans ?_
    unfold aux_sym_318; exact Nat.pow_le_pow_right h1 (by norm_num)
  · refine (mvpoly_le_lem_44 w c1 _ hc1 _).trans ((aux_decl_118 h2 aux_sym_4641 (aux_lem_7976 h1 (aux_le_lem_9910 h_step_8262) h_step_20129
      (show 15 + 674 ≤ 689 by norm_num)) (show 16093 < 16094 by norm_num) (by norm_num)).trans ?_)
    unfold aux_sym_318; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right h1 (by norm_num))

set_option maxHeartbeats 400000 in
theorem aux_lem_21314 : numberFieldMvpolyPolyDef_18 := by
  intro F _ _ y q z δ K ξ lam mu m hK h_step_42362 hS w hw c1 hc1 c N aux_sym_8204 α β' hc aux_sym_6804 h_step_3918 h_step_25440 h_step_22719 h_step_28935 h_step_43576
    h_step_7199 h_step_52520 h_step_54590 h_step_38061 h_step_26521 h_step_29713 hbv aux_sym_989 aux_sym_7917 h_step_41804
  obtain ⟨h_step_31806, hLP, h_step_49164, h_step_4223, h_step_46535⟩ := hS
  have hδ : 1024 ≤ δ := hK.trans h_step_42362
  have hK1 : 1 ≤ K := by omega
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  obtain ⟨h_step_53983, hsum, -, h_step_35831⟩ := aux_decl_373 δ K hδ hK1 h_step_42362
  set b' := α * N.coeff 0 + β' * aux_sym_8204.leadingCoeff with hb'
  have h_step_26792 : b' ≠ 0 := by
    intro h; rw [h, totalDegree_zero] at aux_sym_989; exact lt_irrefl _ aux_sym_989
  have hz2 : 2 ≤ z := by
    by_contra hz
    have e : aux_sym_5967 (z - 1) = ∅ := by ext i; simp [aux_sym_5967]; omega
    rw [e, Finset.subset_empty] at hbv
    have e2 := (vars_eq_empty_iff_eq_C).1 hbv
    rw [e2, totalDegree_C] at aux_sym_989; exact lt_irrefl _ aux_sym_989
  set aux_sym_4350 : Fin 10 := ⟨z - 2, by omega⟩ with hj2
  have h_step_46495 : aux_sym_4350 < w := by rw [Fin.lt_def]; simp only [aux_sym_4350]; omega
  have h_step_50365 : b'.vars ⊆ aux_sym_277 aux_sym_4350 := hbv.trans (by
    intro i; simp only [aux_sym_5967, aux_sym_277, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, aux_sym_4350]; omega)
  obtain ⟨c2, h_step_3756, -, -, h_step_43044⟩ := aux_lem_26742 10 aux_sym_4350 b' h_step_26792 h_step_50365 ℚ 1 0 (Or.inl one_ne_zero)
  have aux_sym_514 : ∀ i, c2 i ≤ δ ^ 62 + 1 := fun i => (h_step_3756 i).trans (by omega)
  set aux_sym_7370 : aux_sym_703 →+* aux_sym_703 := (bind₁ (aux_sym_4519 aux_sym_4350 c2) : aux_sym_703 →ₐ[ℤ] aux_sym_703).toRingHom with hS2
  set D1 := δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 with hD1
  set T' := K * (10 * D1) with hT'
  set μ := auxDef_7947 δ with hμ
  set k := aux_sym_8204.natDegree with hk'
  have hk : k ≤ δ ^ 43 := le_trans (Nat.le_add_left _ _) (h_step_28935 k le_rfl)
  have h_step_42658 : ∀ n, (aux_sym_8204.coeff n).totalDegree ≤ δ ^ 43 := fun n => by
    by_cases hn : n ≤ k
    · exact le_trans (Nat.le_add_right _ _) (h_step_28935 n hn)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have h_step_32984 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => mvpoly_le_lem_329 _ (hLP.1 i).1
  have hbd' : ∀ p : aux_sym_703, (((bind₁ lam : aux_sym_703 →ₐ[ℤ] aux_sym_703) : aux_sym_703 →+* aux_sym_703) p).totalDegree ≤ p.totalDegree :=
    fun p => (aux_lem_28126 _ _ p lam).2 h_step_32984
  have hX1 : aux_sym_7815 (Polynomial.X * (polyFinsetSumDef_3 μ (T' + μ) c).map (bind₁ lam)) 0 (2 * μ + 5) :=
    of_poly_lem_31 (of_poly_coeff_lem_31 (of_poly_lem_162 (poly_lem_159 2) (of_mvpoly_poly_lem_44 _ hbd' (aux_lem_25662 μ (T' + μ) c)))
      (Polynomial.coeff_X_mul_zero _)) le_rfl (by omega)
  have h_step_54353 : aux_sym_7815 (Polynomial.X * (polyFinsetSumDef_3 μ (T' + μ) c).map (bind₁ lam)) (0 + 2 * (T' + μ)) 0 :=
    of_poly_lem_162 (poly_lem_159 0) (of_mvpoly_poly_lem_44 _ hbd' (aux_lem_28847 μ (T' + μ) c))
  have h_step_27826 : aux_sym_7815 N (δ ^ 14) 0 := fun n => by simpa using (h_step_25440 n).2.1
  have h_step_22736 := poly_of_mvpoly_coeff_lem_4 lam μ T' c N aux_sym_8204 α β' 0 (2 * μ + 5) (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hX1 h_step_54590 h_step_38061 h_step_27826 h_step_42658
  have h_step_51207 := poly_of_mvpoly_coeff_lem_4 lam μ T' c N aux_sym_8204 α β' (0 + 2 * (T' + μ)) 0 (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    h_step_54353 h_step_54590 h_step_38061 h_step_27826 h_step_42658
  have hT := aux_sym_10381 δ T' hδ h_step_53983

  have h_step_40809 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have h_step_48561 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * (0 + 2 * (T' + μ)))) ≤ δ ^ 720 := by
    have e1 : k * (0 + 2 * (T' + μ)) ≤ δ ^ 718 := by
      calc _ ≤ δ ^ 43 * (δ * δ ^ 674) := Nat.mul_le_mul hk (by nlinarith)
        _ = δ ^ 718 := by rw [← pow_succ', ← pow_add]
    have a1 : δ ^ 62 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 14 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : δ ^ 43 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have aux_sym_6438 : 5 * δ ^ 718 ≤ δ ^ 720 := by
      have : δ ^ 720 = δ ^ 2 * δ ^ 718 := by rw [← pow_add]
      rw [this]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have h_step_20137 : ∀ i, aux_sym_1060 (lam i) ≤ 2 ^ (δ ^ 2) := fun i => (hLP.1 i).2
  have h_step_11261 := le_of_poly_finset_lem_11 δ T' c hδ h_step_53983 hc lam h_step_20137 N aux_sym_8204 α β' h_step_3918 (fun i => (h_step_25440 i).2.2) hk h_step_43576 h_step_26521 h_step_29713
  have hN := le_of_poly_coeff_lem_7 δ hδ N h_step_3918 (fun i => (h_step_25440 i).2.2)
  have h_step_50463 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (aux_le_lem_4918 h2 (by norm_num) (by norm_num))
  have h_step_22716 : ∀ p : aux_sym_703, (aux_sym_7370 p).totalDegree = p.totalDegree := fun p => aux_lem_31502 aux_sym_4350 c2 _ aux_sym_514 p
  have h_step_50006 : ∀ p : aux_sym_703, aux_sym_1060 (aux_sym_7370 p) ≤ aux_sym_1060 p * (δ ^ 62 + 1 + 1) ^ p.totalDegree :=
    fun p => aux_lem_19449 aux_sym_4350 c2 _ aux_sym_514 p
  have h_step_44620 : ∀ j', aux_sym_4350 < j' → ∀ H : aux_sym_703, AuxNs5705 j' H → AuxNs5705 j' (aux_sym_7370 H) :=
    fun j' h H hH => aux_lem_18204 aux_sym_4350 c2 _ aux_sym_514 j' h H hH
  set base : Fin 10 → Polynomial aux_sym_703 := fun j =>
    if j = aux_sym_4350 then polyFinsetCoeffDef_11 lam μ T' c N aux_sym_8204 α β' else if j = w then N else Polynomial.C (m j) with hbase
  set Rel : Fin 10 → Polynomial aux_sym_703 := fun j => (base j).map aux_sym_7370 with aux_sym_9300
  have h_step_49023 : ∀ j : Fin 10, z - 2 ≤ j.val → j = aux_sym_4350 ∨ j = w ∨ (z ≤ j.val ∧ j ≠ aux_sym_4350 ∧ j ≠ w) := by
    intro j hj
    by_cases a : j = aux_sym_4350
    · exact Or.inl a
    · by_cases b : j = w
      · exact Or.inr (Or.inl b)
      · refine Or.inr (Or.inr ⟨?_, a, b⟩)
        have a' : j.val ≠ z - 2 := fun h => a (Fin.ext h)
        have b' : j.val ≠ w.val := fun h => b (Fin.ext h)
        omega
  have hb2 : base aux_sym_4350 = polyFinsetCoeffDef_11 lam μ T' c N aux_sym_8204 α β' := by simp [hbase]
  have hbw : base w = N := by simp [hbase, (ne_of_lt h_step_46495).symm]
  have hbo : ∀ j, j ≠ aux_sym_4350 → j ≠ w → base j = Polynomial.C (m j) := fun j a b => by simp [hbase, a, b]
  have h_step_10999 : ((((T' + μ).factorial ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  have h_step_12408 : (Rel aux_sym_4350).coeff 0 = C (((T' + μ).factorial ^ k : ℕ) : ℤ) * bind₁ (aux_sym_4519 aux_sym_4350 c2) b' := by
    show (Polynomial.map aux_sym_7370 (base aux_sym_4350)).coeff 0 = _
    rw [Polynomial.coeff_map, hb2, poly_coeff_lem_4, map_mul, hS2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_C_right, b', hk']

  have h_step_38770 : ∀ j : Fin 10, z - 2 ≤ j.val → AuxNs5705 j ((Rel j).coeff 0) := by
    intro j hj
    rcases h_step_49023 j hj with h | h | ⟨h_step_14654, a, b⟩
    · rw [h, h_step_12408]; exact aux_lem_7726 aux_sym_4350 _ h_step_10999 _ ⟨h_step_43044, by rw [aux_lem_31502 aux_sym_4350 c2 _ aux_sym_514]; exact aux_sym_989⟩
    · rw [h]; show AuxNs5705 w ((Polynomial.map aux_sym_7370 (base w)).coeff 0)
      rw [Polynomial.coeff_map, hbw]; exact h_step_44620 w h_step_46495 _ aux_sym_6804
    · show AuxNs5705 j ((Polynomial.map aux_sym_7370 (base j)).coeff 0)
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero]
      exact h_step_44620 j (by rw [Fin.lt_def]; simp only [aux_sym_4350]; omega) _ (h_step_4223 j h_step_14654).1
  have h_step_51502 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0)) + (2 * μ + 5) ≤ δ ^ 63 := by
    have a1 : δ ^ 14 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 43 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : μ ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have aux_sym_6438 : 5 ≤ δ ^ 62 := (show 5 ≤ δ by omega).trans (Nat.le_self_pow (by norm_num) δ)
    have aux_sym_6135 : 7 * δ ^ 62 ≤ δ ^ 63 := by rw [pow_succ]; nlinarith
    simp only [mul_zero, add_zero]; omega
  have aux_sym_8921 : ∀ j : Fin 10, z - 2 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ δ ^ 63 * i := by
    intro j hj i hi
    show ((Polynomial.map aux_sym_7370 (base j)).coeff i).totalDegree ≤ _
    rw [Polynomial.coeff_map]
    rcases h_step_49023 j hj with h | h | ⟨h_step_14654, a, b⟩
    · rw [h, hb2, h_step_22716]
      refine (h_step_22736 i).trans ?_
      calc _ ≤ (δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0))) * i + (2 * μ + 5) * i :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hi) _
        _ = _ := by ring
        _ ≤ δ ^ 63 * i := Nat.mul_le_mul_right _ h_step_51502
    · rw [h, hbw, h_step_22716]
      refine (h_step_25440 i).2.1.trans ?_
      exact (Nat.pow_le_pow_right h1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hi)
    · rw [hbo j a b, Polynomial.coeff_C, if_neg (by omega)]; simp
  have h_step_36242 : ∀ j : Fin 10, z - 2 ≤ j.val →
      ∑ i ∈ (Rel j).support, aux_sym_1060 ((Rel j).coeff i) ≤ 2 ^ (δ ^ 1534) := by
    intro j hj
    show aux_sym_2030 (Polynomial.map aux_sym_7370 (base j)) ≤ _
    rcases h_step_49023 j hj with h | h | ⟨h_step_14654, a, b⟩
    · rw [h, hb2]
      exact (alg_hom_le_of_poly_lem aux_sym_4350 c2 _ aux_sym_514 _ (δ ^ 720) (of_poly_lem_31 h_step_51207 h_step_48561 le_rfl)).trans
        (aux_decl_118 h2 h_step_11261 (aux_lem_7976 h1 (aux_le_lem_9910 h_step_50463) le_rfl (show 63 + 720 ≤ 783 by norm_num)) (by norm_num) (by norm_num))
    · rw [h, hbw]
      exact (alg_hom_le_of_poly_lem aux_sym_4350 c2 _ aux_sym_514 _ (δ ^ 14) h_step_27826).trans (aux_le_lem_3966 h1 (aux_decl_118 (e := 315) h2 hN
        (aux_lem_7976 h1 (aux_le_lem_9910 h_step_50463) le_rfl (show 63 + 14 ≤ 77 by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
    · rw [hbo j a b, Polynomial.map_C]
      refine (poly_le_lem_41 _).trans ((h_step_50006 (m j)).trans (aux_le_lem_3966 h1 (aux_decl_118 (e := 65) h2 (h_step_4223 j h_step_14654).2.2
        (aux_lem_7976 h1 (aux_le_lem_9910 h_step_50463) ((h_step_4223 j h_step_14654).2.1.trans (pow_one δ).symm.le) (show 63 + 1 ≤ 64 by norm_num))
        (by norm_num) (by norm_num)) (by norm_num)))

  have hρ : ∏ j ∈ aux_sym_6156 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree ≤ δ ^ 86 := by
    have aux_sym_10764 : aux_sym_6156 (n := 10) (z - 2) = insert aux_sym_4350 (insert w (aux_sym_6156 z)) := by
      ext j; simp only [aux_sym_6156, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, aux_sym_4350, Fin.ext_iff]
      omega
    have hn1 : aux_sym_4350 ∉ insert w (aux_sym_6156 (n := 10) z) := by
      simp only [aux_sym_6156, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, aux_sym_4350, Fin.ext_iff]; omega
    have hn2 : w ∉ aux_sym_6156 (n := 10) z := by
      simp only [aux_sym_6156, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [aux_sym_10764, Finset.prod_insert hn1, Finset.prod_insert hn2]
    have e1 : ((Rel aux_sym_4350).coeff 0).totalDegree ≤ δ ^ 62 := by
      rw [h_step_12408, mvpoly_eq_lem_218 _ h_step_10999, aux_lem_31502 aux_sym_4350 c2 _ aux_sym_514]; exact aux_sym_7917
    have e2 : ((Rel w).coeff 0).totalDegree ≤ δ ^ 14 := by
      show ((Polynomial.map aux_sym_7370 (base w)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbw, h_step_22716]; exact (h_step_25440 0).2.1
    have hcard : (aux_sym_6156 (n := 10) z).card ≤ 8 :=
      (Finset.card_le_card (fun j hj => by
        simp only [aux_sym_6156, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega :
          aux_sym_6156 (n := 10) z ⊆ aux_sym_6156 (n := 10) 2)).trans (by decide)
    have aux_sym_7858 : ∏ j ∈ aux_sym_6156 (n := 10) z, ((Rel j).coeff 0).totalDegree ≤ δ ^ 8 := by
      refine (Finset.prod_le_pow_card _ _ δ fun j hj => ?_).trans (Nat.pow_le_pow_right h1 hcard)
      have h_step_14654 : z ≤ j.val := by simpa [aux_sym_6156] using hj
      have a : j ≠ aux_sym_4350 := fun h => by rw [h] at h_step_14654; simp only [aux_sym_4350] at h_step_14654; omega
      have b : j ≠ w := fun h => by rw [h] at h_step_14654; omega
      show ((Polynomial.map aux_sym_7370 (base j)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero, h_step_22716]; exact (h_step_4223 j h_step_14654).2.1
    calc _ ≤ δ ^ 62 * (δ ^ 14 * δ ^ 8) := Nat.mul_le_mul e1 (Nat.mul_le_mul e2 aux_sym_7858)
      _ = δ ^ 84 := by rw [← pow_add, ← pow_add]
      _ ≤ δ ^ 86 := Nat.pow_le_pow_right h1 (by norm_num)
  have h_step_40890 : T' * (∏ j ∈ aux_sym_6156 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree) *
      (10 * D1 + δ ^ 63 * T' + 1) ^ (z - 2) < Fintype.card (Fin z → Fin D1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact aux_lem_33540 δ K z _ hδ hK1 h_step_42362 hz2 h_step_31806 hρ
  obtain ⟨v, aux_sym_10642, hvb, aux_sym_3866, -, -, hcong⟩ := aux_lem_24062 10 (z - 2) T' (δ ^ 63) (10 * D1) (δ ^ 1534) Rel
    (Fin z → Fin D1) (fun ι => monomial (aux_decl_477 z D1 ι) (1 : ℤ)) h_step_38770 aux_sym_8921 (fun ι => mvpoly_le_lem_267 z D1 ι)
    (fun ι => (aux_le_lem_4222 _).trans Nat.one_le_two_pow) h_step_36242 h_step_40890

  beta_reduce at hcong
  set h_step_20030 : aux_sym_703 := ∑ ι, v ι • monomial (aux_decl_477 z D1 ι) (1 : ℤ) with h_step_53958
  refine ⟨T', 10 * D1, by omega, rfl, h_step_53983, bind₁ (auxDef_696 aux_sym_4350 c2) h_step_20030, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨h_step_55939, h_step_49950⟩ := Function.ne_iff.1 aux_sym_10642
    have e := aux_eq_lem_12739 aux_sym_4350 c2 _ aux_sym_514 h_step_20030
    rw [h0, map_zero] at e
    have := coeff_sum_eq_lem_37 z D1 h_step_31806 v h_step_55939
    rw [← h_step_53958, ← e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact h_step_49950 this.symm
  · classical
    refine (vars_bind₁ _ _).trans (Finset.biUnion_subset.2 fun i hi => (aux_subset_lem_43 aux_sym_4350 c2 i).trans ?_)
    have hi' := sum_subset_lem z D1 v hi
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi'
    · simp only [aux_sym_5967, Finset.mem_filter, Finset.mem_univ, true_and, aux_sym_4350]; omega
  · rw [mvpoly_eq_lem_133 aux_sym_4350 c2 _ aux_sym_514]; exact mvpoly_sum_le_lem_7 z D1 v
  · exact sum_of_card_lem_7 δ z D1 T' hδ h_step_31806 h_step_35831 (by omega) h_step_53983 aux_sym_4350 w c1 c2 hc1 aux_sym_514 v hvb
  · intro p hp hR
    have h_step_40304 : ∀ i, Core.numberFieldDef_19 p (ξ i) ≤ 1 := fun i => aux_le_lem_5740 p _ (hp i)
    have h_step_49982 : ∀ i, Core.numberFieldDef_19 p ((fun i => aeval ξ (auxDef_696 aux_sym_4350 c2 i)) i) ≤ 1 :=
      fun i => aeval_le_lem_4 p ξ h_step_40304 _
    have hxa : ∀ i, Core.numberFieldDef_19 p (auxDef_2825 y q i) ≤ 1 := fun i => by
      rw [← h_step_49164 i]; exact aeval_le_lem_4 p ξ h_step_40304 _
    have ht : Core.numberFieldDef_19 p (q 0 - y 0) ≤ 1 := by rw [← aeval_eq_lem_69 y q]; exact aeval_le_lem_4 p _ hxa _
    rw [aeval_bind₁]
    refine aeval_le_of_number_field_poly_lem_3 p _ h_step_49982 _ ht T' h_step_20030 Rel aux_sym_3866 (aux_sym_6156 (z - 2)) hcong ?_
    have aux_sym_398 : ∀ P : Polynomial aux_sym_703, ((P.map aux_sym_7370).map (ev fun i => aeval ξ (auxDef_696 aux_sym_4350 c2 i))).eval
        (q 0 - y 0) = (P.map (ev ξ)).eval (q 0 - y 0) := by
      intro P; rw [Polynomial.map_map, hS2, aux_sym_8810 _ ξ (aux_sym_4519 aux_sym_4350 c2) (aux_sym_3260 aux_sym_4350 c2 _ aux_sym_514 ξ)]
    intro j hj
    show Core.numberFieldDef_19 p (((Polynomial.map aux_sym_7370 (base j)).map _).eval _) ≤ _
    rw [aux_sym_398]
    have hpos : 0 ≤ Core.numberFieldDef_19 p (q 0 - y 0) ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
    have hj' : z - 2 ≤ j.val := by simpa [aux_sym_6156] using hj
    rcases h_step_49023 j hj' with h | h | ⟨h_step_14654, a, b⟩
    · rw [h, hb2]; exact hR
    · rw [h, hbw, h_step_41804]; simpa using hpos
    · rw [hbo j a b, Polynomial.map_C, Polynomial.eval_C]
      show Core.numberFieldDef_19 p (aeval ξ (m j)) ≤ _
      rw [(h_step_46535 j h_step_14654).1]; simpa using hpos

end
end aux_sym_8266.X.AuxNs669

namespace aux_sym_8266.X

theorem aux_lem_8895 : aux_sym_8266.X.numberFieldMvpolyPolyDef_18 := aux_sym_8266.X.AuxNs669.aux_lem_21314

end aux_sym_8266.X
