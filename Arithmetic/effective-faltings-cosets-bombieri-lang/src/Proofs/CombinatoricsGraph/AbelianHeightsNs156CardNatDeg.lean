module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112
public import Proofs.WittSubspace.CorollariesWittSubspaceEq

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField Polynomial AbcStatement Arithmetic2.V.EffectiveForm MatrixLinearNs1572

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem card_nat_deg_eq_zero_lem [DecidableEq F] {n : ℕ} {P : F[X]} (hP : P ≠ 0)
    {v : Fin n → F} (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    (Finset.univ.filter fun i ↦ P.eval (v i) = 0).card ≤ P.natDegree := by
  rw [← Finset.card_image_of_injective _ core_arithmetic_eq_lem_15176]
  refine card_le_degree_of_subset_roots fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
  exact (mem_roots hP).2 (Finset.mem_filter.1 hi).2

omit [NumberField F] in
private theorem combinatorics_graph_ne_zero_of_inj_nat_deg_lem {P : F[X]} (hP : P ≠ 0)
    (IsPolyCoeffNatDegLePred6 : P.natDegree ≤ 10) {v : Fin 20 → F} (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    ∃ e : Fin 3 ↪ Fin 20, ∀ k, P.eval (v (e k)) ≠ 0 := by
  classical
  have witt_subspace_eq_zero_lem_174 := card_nat_deg_eq_zero_lem hP core_arithmetic_eq_lem_15176
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 20))) fun i ↦ P.eval (v i) = 0
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have h_le_hyp_5046 : 3 ≤ (Finset.univ.filter fun i ↦ ¬P.eval (v i) = 0).card := by omega
  obtain ⟨t, primeSpectrumIdealPrimeDef, hcard⟩ := Finset.exists_subset_card_eq h_le_hyp_5046
  refine ⟨(t.orderEmbOfFin hcard).toEmbedding, fun k ↦ ?_⟩
  exact (Finset.mem_filter.1 (primeSpectrumIdealPrimeDef (t.orderEmbOfFin_mem hcard k))).2

private theorem witt_subspace_le_of_log_coeff_lem (witt_subspace_prop_of_mvpoly_poly_lem_138 : CoeffNatDegAbsStruct) {P : F[X]} (hP : P ≠ 0)
    (IsPolyCoeffNatDegLePred6 : P.natDegree ≤ 10) {b : ℕ} (hb : MatrixLinearNs1500 b P) {w : F} (hw : P.eval w = 0) :
    ht w ≤ (2 * (10 + 1) * b + 1 : ℕ) := by
  have h := witt_subspace_prop_of_mvpoly_poly_lem_138 F F P 10 b w hP IsPolyCoeffNatDegLePred6 hb.2 (by rw [coe_aeval_eq_eval]; exact hw)
  exact_mod_cast h

omit [NumberField F] in
private theorem coeff_eq_of_nat_deg_lem_24 {A B : F[X]} (hA : A.natDegree ≤ 1)
    (hB : B.natDegree ≤ 1) (z w : F) :
    abelianHeightsDef_716 A B z w = abelianHeightsDef_602 (A.coeff 1) (A.coeff 0) (B.coeff 1) (B.coeff 0) z w := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hA, eq_X_add_C_of_natDegree_le_one hB]
  simp only [abelianHeightsDef_716, abelianHeightsDef_602, eval_add, eval_mul, eval_C, eval_X]
  ring

private theorem core_arithmetic_le_lem_5008 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (g : ℕ) :
    G^[2] g ≤ G^[5] g ∧ G^[4] g ≤ G^[5] g ∧ 2 * (10 + 1) * G^[3] g + 1 ≤ G^[5] g := by
  have h₃ : 1000 ≤ G^[3] g := h.up (h.core_arithmetic_le_lem_2840 g) (by norm_num)
  have h₄ : 2 * (10 + 1) * G^[3] g ≤ G^[4] g := h.tensor_liouville_le_lem_8 (by omega) le_rfl
  have h₁ : 1 ≤ G^[4] g := h.up (show 1 ≤ G^[3] g by omega) (by norm_num)
  exact ⟨h.core_arithmetic_le_lem_2330 (by norm_num) le_rfl, h.core_arithmetic_le_lem_2330 (by norm_num) le_rfl, h.log_le_lem_14 h₄ h₁⟩

theorem combinatorics_graph_le_lem_2682 : IsAbelianHeightsEqPred892 := by
  classical
  intro G G' hG witt_subspace_prop_of_mvpoly_poly_lem_138 hint h_mem_hyp_2010 hquot log_height_le_lem_26 h_eq_hyp_4600 g F _ _ τ T p hF hT hp hpT hpg
  have h_le_hyp_13138 : g ≤ G g := (hG.1.core_arithmetic_le_lem_36 g).le
  have h_step_hyp_40434 : G g ≤ G (G g) := (hG.1.core_arithmetic_le_lem_36 _).le
  obtain ⟨hN₂, h_le_hyp_8866, log_le_fld_16⟩ := core_arithmetic_le_lem_5008 hG.1 g
  have h_step_hyp_34902 : ∀ i, ht (τ (p i)) ≤ g := fun i ↦ by rw [witt_subspace_eq_lem_2014 F τ]; exact hpg i
  have h_inj_hyp_208 : Function.Injective fun i ↦ τ (p i) := τ.injective.comp hp
  obtain ⟨A, B, hAB, combinatoricsGraphDef_90, h_step_hyp_16512, h_log_hyp_526, h_step_hyp_18248, hL⟩ := hint g F p (fun i ↦ τ (p i)) hpg h_step_hyp_34902
  have hA : A ≠ 0 := by
    rintro rfl
    have hB := hAB.resolve_left (not_not.2 rfl)
    have h := card_nat_deg_eq_zero_lem hB h_inj_hyp_208
    rw [Finset.filter_true_of_mem fun i _ ↦ by simpa [abelianHeightsDef_716] using hL i,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨A', B', hAD, hBD, hunit⟩ := extract_gcd A B
  have h_eq_hyp_8532 : (gcd A B).Monic := by
    rw [← normalize_gcd]
    exact monic_normalize fun h ↦ hA ((gcd_eq_zero_iff A B).1 h).1
  have hcop : IsCoprime A' B' := (gcd_isUnit_iff_isRelPrime.1 hunit).isCoprime
  generalize gcd A B = D at hAD hBD h_eq_hyp_8532
  subst hAD hBD
  obtain ⟨hD0, h_ne_zero_hyp_620⟩ := mul_ne_zero_iff.1 hA
  have h_step_hyp_26510 : D.natDegree + A'.natDegree ≤ 10 := by rw [← natDegree_mul hD0 h_ne_zero_hyp_620]; exact combinatoricsGraphDef_90
  have h_step_hyp_52604 : MatrixLinearNs1500 (G^[2] g) D := log_height_le_lem_26 (G g) F _ D hA h_log_hyp_526 h_eq_hyp_8532 (dvd_mul_right D A')
  have h_step_hyp_3776 : MatrixLinearNs1500 (G^[3] g) A' := h_eq_hyp_4600 (G^[2] g) F D A' hD0 h_step_hyp_52604 (h_log_hyp_526.mono h_step_hyp_40434)
  have h_step_hyp_48248 : MatrixLinearNs1500 (G^[3] g) B' := h_eq_hyp_4600 (G^[2] g) F D B' hD0 h_step_hyp_52604 (h_step_hyp_18248.mono h_step_hyp_40434)
  have hfac : ∀ z w, abelianHeightsDef_716 (D * A') (D * B') z w = D.eval w * abelianHeightsDef_716 A' B' z w := by
    intro z w
    simp only [abelianHeightsDef_716, eval_mul]
    ring
  have hcast : ((G^[5] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hG.le le_rfl (by norm_num)
  have hoff : ∀ z ∈ T, abelianHeightsDef_716 (D * A') (D * B') z (τ z) ≠ 0 → ht z ≤ G^[5] g := by
    intro z hz h_step_hyp_58444
    refine (h_mem_hyp_2010 (G g) F τ T p _ _ (hF.mono h_le_hyp_13138) hT hp hpT
      (fun i ↦ (hpg i).trans (by exact_mod_cast h_le_hyp_13138)) combinatoricsGraphDef_90 h_step_hyp_16512 h_log_hyp_526 h_step_hyp_18248 hL z hz h_step_hyp_58444).trans ?_
    exact_mod_cast hN₂
  have h_step_hyp_62278 : ∀ {P : F[X]} (z : F), P ≠ 0 → P.natDegree ≤ 10 → MatrixLinearNs1500 (G^[3] g) P →
      P.eval (τ z) = 0 → ht z ≤ G^[5] g := by
    intro P z hP IsPolyCoeffNatDegLePred6 hPb hz
    rw [← witt_subspace_eq_lem_2014 F τ z]
    exact (witt_subspace_le_of_log_coeff_lem witt_subspace_prop_of_mvpoly_poly_lem_138 hP IsPolyCoeffNatDegLePred6 hPb hz).trans (by exact_mod_cast log_le_fld_16)
  have h_step_hyp_42302 : MatrixLinearNs1500 (G^[3] g) D := h_step_hyp_52604.mono (hG.1.core_arithmetic_le_lem_36 _).le
  by_cases IsPolyCoeffNatDegLePred6 : A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1
  · right
    refine ⟨A'.coeff 1, A'.coeff 0, B'.coeff 1, B'.coeff 0, ?_, ?_, fun z hz hc ↦ ?_⟩
    · by_contra h
      simp only [ne_eq, not_or, not_not] at h
      apply h_ne_zero_hyp_620
      rw [eq_X_add_C_of_natDegree_le_one IsPolyCoeffNatDegLePred6.1, h.1, h.2.1]
      simp
    · obtain ⟨e, he⟩ := combinatorics_graph_ne_zero_of_inj_nat_deg_lem hD0 (by omega) h_inj_hyp_208
      refine ⟨e, fun k ↦ ?_⟩
      have h := hL (e k)
      rw [hfac, coeff_eq_of_nat_deg_lem_24 IsPolyCoeffNatDegLePred6.1 IsPolyCoeffNatDegLePred6.2] at h
      exact (mul_eq_zero.1 h).resolve_left (he k)
    · refine le_trans ?_ hcast
      by_cases h_step_hyp_58444 : abelianHeightsDef_716 (D * A') (D * B') z (τ z) = 0
      · rw [hfac, coeff_eq_of_nat_deg_lem_24 IsPolyCoeffNatDegLePred6.1 IsPolyCoeffNatDegLePred6.2] at h_step_hyp_58444
        exact h_step_hyp_62278 z hD0 (by omega) h_step_hyp_42302 ((mul_eq_zero.1 h_step_hyp_58444).resolve_right hc)
      · exact hoff z hz h_step_hyp_58444
  · left
    intro z hz
    refine le_trans ?_ hcast
    by_cases h_step_hyp_58444 : abelianHeightsDef_716 (D * A') (D * B') z (τ z) = 0
    swap
    · exact hoff z hz h_step_hyp_58444
    rw [hfac] at h_step_hyp_58444
    by_cases hDz : D.eval (τ z) = 0
    · exact h_step_hyp_62278 z hD0 (by omega) h_step_hyp_42302 hDz
    by_cases h_step_hyp_17798 : A'.eval (τ z) = 0
    · exact h_step_hyp_62278 z h_ne_zero_hyp_620 (by omega) h_step_hyp_3776 h_step_hyp_17798
    have hL' := (mul_eq_zero.1 h_step_hyp_58444).resolve_left hDz
    have hq := hquot (G^[3] g) F A' B' h_step_hyp_3776 h_step_hyp_48248 hcop (τ z) h_step_hyp_17798
    have h_step_hyp_57614 : B'.eval (τ z) / A'.eval (τ z) = -z := by
      rw [div_eq_iff h_step_hyp_17798]
      simp only [abelianHeightsDef_716] at hL'
      linear_combination hL'
    rw [h_step_hyp_57614, log_height_le_lem_20, witt_subspace_eq_lem_2014 F τ] at hq
    have h2 : 2 ≤ max A'.natDegree B'.natDegree :=
      (not_and_or.1 IsPolyCoeffNatDegLePred6).elim (fun h ↦ le_max_of_le_left (by omega))
        fun h ↦ le_max_of_le_right (by omega)
    have h2' : (2 : ℝ) * ht z ≤ (max A'.natDegree B'.natDegree : ℕ) * ht z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (log_height_le_lem_88 z)
    have h4 : ((G (G^[3] g) : ℕ) : ℝ) ≤ G^[5] g := by exact_mod_cast h_le_hyp_8866
    linarith

end Corollaries.AbelianHeightsNs156
