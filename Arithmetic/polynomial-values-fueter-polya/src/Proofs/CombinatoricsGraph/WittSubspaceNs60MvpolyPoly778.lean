module
public import Proofs.ArtinGalois.WittSubspaceNs60MatrixLinearEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610LogHeightFinrank

@[expose] public section

noncomputable section

namespace Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60

open NumberField Height Real Module Polynomial Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeightsRootsNs Corollaries.Curves

namespace CombinatoricsGraphNs292

def mvpolyPolyDef_778 {k : Type} [Field k] (A : k[X][X]) (B : k[X]) (z : ℚ × ℚ) : k :=
  A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)

variable {F : Type} [Field F] [NumberField F]

theorem log_height_finrank_le_lem_16 (q : ℚ) : logHeight₁ (q : F) ≤ 2 * finrank ℚ F * logHeight₁ q := by
  have hR : (1 : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by exact_mod_cast le_max_of_le_right q.den_pos
  have hnum : logHeight₁ (q.num : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine Arithmetic2.AbelianHeightsNs198.AbelianHeightsNs482.log_height_finrank_log_le_lem_4 q.num hR ?_
    have h1 : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast le_max_left _ _
  have hden : logHeight₁ (q.den : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine (Arithmetic2.AbelianHeightsNs198.AbelianHeightsNs482.log_height_finrank_log_le_lem_24 (F := F) q.den).trans ?_
    gcongr
    exact_mod_cast le_max_right _ _
  rw [Rat.cast_def, div_eq_mul_inv, Rat.logHeight₁_eq_log_max]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  linarith

theorem artin_galois_prop_lem_414 {d n : ℕ} {J J' : ℝ} {A : F[X][X]} {B : F[X]}
    (h : ArtinGaloisSpreadNs8 (fun c : F => logHeight₁ c ≤ J) d n A B) (matrix_eq_zero_lem_168 : J ≤ J') :
    ArtinGaloisSpreadNs8 (fun c : F => logHeight₁ c ≤ J') d n A B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i j => (h.2.2.2.2.1 i j).trans matrix_eq_zero_lem_168, fun j => (h.2.2.2.2.2 j).trans matrix_eq_zero_lem_168⟩

variable {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)}

open scoped Classical in
theorem combinatorics_graph_le_lem_2 {k : Type} [Field k] [CharZero k] (common : CoreArithmeticNs3862) (hP : P.Monic)
    (hirr : Irreducible P) (IsPolyCoeffNatDegLePred6 : DegreeLe P n) (hT : IsMatrixLinearEqPred1534 P J T) {H : k[X][X]} (hH : H ≠ 0)
    (hlt : H.natDegree < P.natDegree) (hc : ∀ i, (H.coeff i).natDegree ≤ n) :
    (T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0).card ≤ 16 * n ^ 3 := by
  have h := common k n P H hP hirr IsPolyCoeffNatDegLePred6 hH hlt hc
  have hsub : ((T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0 : Finset _) : Set (ℚ × ℚ)) ⊆
      {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0} := by
    intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨(hT z hz.1).2.2, hz.2⟩
  have := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

theorem card_le_of_irred_nat_deg_lem_2 (common : CoreArithmeticNs3862) (hP : P.Monic) (hirr : Irreducible P) (IsPolyCoeffNatDegLePred6 : DegreeLe P n)
    (hT : IsMatrixLinearEqPred1534 P J T) (hpos : 0 < P.natDegree) (c : ℚ) :
    (T.filter fun z => z.1 = c).card ≤ 16 * n ^ 3 := by
  have hn : 1 ≤ n := hpos.trans_le IsPolyCoeffNatDegLePred6.1
  refine le_trans (Finset.card_le_card ?_) (combinatorics_graph_le_lem_2 (k := ℚ) common hP hirr IsPolyCoeffNatDegLePred6 hT
    (H := C (X - C c)) (C_ne_zero.mpr (X_sub_C_ne_zero _)) (by rw [natDegree_C]; exact hpos) ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [evalEval_C]
    simp [hz.2]
  · intro i
    rw [coeff_C]
    split_ifs
    · rw [natDegree_X_sub_C]; exact hn
    · simp

open scoped Classical in
theorem card_le_of_irred_nat_deg_lem (common : CoreArithmeticNs3862) (hP : P.Monic) (hirr : Irreducible P) (IsPolyCoeffNatDegLePred6 : DegreeLe P n)
    (hT : IsMatrixLinearEqPred1534 P J T) {S : F → Prop} {A : F[X][X]} {B : F[X]} (hAB : ArtinGaloisSpreadNs8 S P.natDegree n A B)
    (hnc : ∀ c, A ≠ C (C c * B)) {s : Finset (ℚ × ℚ)} (hs : s ⊆ T)
    (hB : ∀ z ∈ s, B.eval (z.1 : F) ≠ 0) (c : F) :
    (s.filter fun z => mvpolyPolyDef_778 A B z = c).card ≤ 16 * n ^ 3 := by
  obtain ⟨combinatoricsGraphDef_90, h_step_hyp_34548, -, h_step_hyp_16512, -, -⟩ := hAB
  refine le_trans (Finset.card_le_card ?_) (combinatorics_graph_le_lem_2 common hP hirr IsPolyCoeffNatDegLePred6 hT
    (H := A - C (C c * B)) (sub_ne_zero.mpr (hnc c)) ?_ ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hs hz.1, ?_⟩
    have h := hz.2
    rw [mvpolyPolyDef_778, div_eq_iff (hB z hz.1)] at h
    rw [evalEval_sub, evalEval_C, h]
    simp
  · refine (natDegree_sub_le _ _).trans_lt ?_
    rw [natDegree_C]
    exact max_lt combinatoricsGraphDef_90 (by omega)
  · intro i
    rw [coeff_sub, coeff_C]
    refine (natDegree_sub_le _ _).trans (max_le (h_step_hyp_34548 i) ?_)
    split_ifs
    · exact (natDegree_C_mul_le c B).trans h_step_hyp_16512
    · simp

end CombinatoricsGraphNs292

open CombinatoricsGraphNs292 in
theorem combinatorics_graph_prop_lem_72 (common : CoreArithmeticNs3862) (meet : FinrankStruct154) (G G' : ℕ → ℕ) (hG : Lift G G')
    (line : IsLogHeightCardNeZeroPred G) : CombinatoricsGraphNs292 G' := by
  classical
  intro n J P T F _ _ matrix_eq_zero_lem_168 hP hirr IsPolyCoeffNatDegLePred6 hT hF hD
  obtain ⟨A, A', B, e, E, hA, -, hnc, he, artin_galois_eq_lem_10008, hE, h_ne_zero_hyp_1558⟩ := hD
  have hpos : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hA.1
  have hfin : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF.1
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_log_eq_hyp_6 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_finrank_le_hyp_2 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    simpa using mul_le_mul hfin h_log_eq_hyp_6 (log_nonneg (by norm_num)) hn
  have hq : ∀ q : ℚ, logHeight₁ q ≤ J → logHeight₁ (q : F) ≤ n * (2 * J) := fun q hq' => by
    have h := log_height_finrank_le_lem_16 (F := F) q
    nlinarith [mul_le_mul hfin hq' (zero_le_logHeight₁ q) hn]
  have core_arithmetic_exists_lem_828 : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (he.ne (by decide))
  have h_log_height_hyp_16 : ∀ x a, logHeight₁ (x - e a) ≤ n + logHeight₁ x + J := fun x a => by
    have := logHeight₁_sub_le x (e a)
    rw [totalWeight_eq_finrank] at this
    linarith [artin_galois_eq_lem_10008 a]
  have h_step_hyp_10444 : ∀ x y : F, logHeight₁ (x / y) ≤ logHeight₁ x + logHeight₁ y := fun x y => by
    rw [div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  obtain ⟨J', hJ'⟩ : ∃ J', J' = 20 * ((n : ℝ) + 1) ^ 4 * J := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = 20 * (n + 1) ^ 5 := ⟨_, rfl⟩
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have h_mem_hyp_1250 : (n : ℝ) + J ≤ ((n : ℝ) + 1) ^ 4 * J := by
    have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have h_le_hyp_4674 : J ≤ ((n : ℝ) + 1) ^ 4 * J := le_mul_of_one_le_left h_lt_hyp_1466 polynomial_rings_lt_lem_106
  have hφ : ∀ z ∈ T, logHeight₁ ((mvpolyPolyDef_778 A B z - e 0) / (e 1 - e 0)) ≤ J' := by
    intro z hz
    have hu : logHeight₁ (mvpolyPolyDef_778 A B z) ≤ 8 * ((n : ℝ) + 1) ^ 4 * (2 * J) :=
      CombinatoricsGraphNs876.log_height_le_of_finrank_lem_20 (artin_galois_prop_lem_414 hA (J' := 2 * J) (by linarith)) IsPolyCoeffNatDegLePred6.1 hfin
        (by linarith) (hq _ (hT z hz).1) (hq _ (hT z hz).2.1)
    have h1 := h_log_height_hyp_16 (mvpolyPolyDef_778 A B z) 0
    have h2 := h_log_height_hyp_16 (e 1) 0
    have h3 := h_step_hyp_10444 (mvpolyPolyDef_778 A B z - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [artin_galois_eq_lem_10008 1]
  have val_fld_4140 : logHeight₁ ((e 2 - e 0) / (e 1 - e 0)) ≤ J' := by
    have h1 := h_log_height_hyp_16 (e 2) 0
    have h2 := h_log_height_hyp_16 (e 1) 0
    have h3 := h_step_hyp_10444 (e 2 - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [artin_galois_eq_lem_10008 1, artin_galois_eq_lem_10008 2]
  obtain ⟨T₁, hT₁⟩ : ∃ s, s = T.filter fun z => z.1 ∉ E := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ s, s = T₁.filter fun z => ∏ a, (mvpolyPolyDef_778 A B z - e a) ≠ 0 := ⟨_, rfl⟩
  have hm₁ : ∀ z, z ∈ T₁ ↔ z ∈ T ∧ z.1 ∉ E := fun z => by rw [hT₁, Finset.mem_filter]
  have hm₂ : ∀ z, z ∈ T₂ ↔ z ∈ T₁ ∧ ∏ a, (mvpolyPolyDef_778 A B z - e a) ≠ 0 := fun z => by rw [hT₂, Finset.mem_filter]
  have hsq : ∀ z ∈ T₁, mvpolyPolyDef_778 A' B z ^ 2 = ∏ a, (mvpolyPolyDef_778 A B z - e a) := fun z hz =>
    (h_ne_zero_hyp_1558 z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).2
  have hB₁ : ∀ z ∈ T₁, B.eval (z.1 : F) ≠ 0 := fun z hz => (h_ne_zero_hyp_1558 z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).1
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ z ∈ T₂, prodDef_158 ![1, (e 2 - e 0) / (e 1 - e 0)] ((mvpolyPolyDef_778 A B z - e 0) / (e 1 - e 0)) =
      mvpolyPolyDef_778 A' B z ^ 2 / (e 1 - e 0) ^ 3 := fun z hz => by
    rw [CombinatoricsGraphNs876.prod_eq_lem_510 e core_arithmetic_exists_lem_828, hsq z ((hm₂ z).1 hz).1]
  have core_arithmetic_eq_lem_15176 : ∀ z ∈ T₂, mvpolyPolyDef_778 A' B z ≠ 0 := fun z hz h0 => by
    apply ((hm₂ z).1 hz).2
    rw [← hsq z ((hm₂ z).1 hz).1, h0]
    simp
  have hrn : ∀ z ∈ T₂, prodDef_158 ![1, (e 2 - e 0) / (e 1 - e 0)] ((mvpolyPolyDef_778 A B z - e 0) / (e 1 - e 0)) ≠ 0 :=
    fun z hz => by rw [witt_subspace_prop_of_mvpoly_poly_lem_138 z hz]; exact div_ne_zero (pow_ne_zero _ (core_arithmetic_eq_lem_15176 z hz)) (pow_ne_zero _ core_arithmetic_exists_lem_828)
  have hnn' : n + 1 ≤ n' := by
    have : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have h_card_eq_hyp_30 : ((T₂.image fun z => (mvpolyPolyDef_778 A B z - e 0) / (e 1 - e 0)).card : ℝ) ≤ G n' * exp (J' / (n' + 1)) := by
    refine line 1 n' J' F ![1, (e 2 - e 0) / (e 1 - e 0)] (fun _ => 0) _ (by omega) ⟨hF.1.trans (by omega), ?_⟩
      ?_ (CombinatoricsGraphNs876.combinatorics_graph_prop_of_inj_lem_14 e he) ?_ ?_ ?_
    · rw [hJ']; linarith [hF.2]
    · rw [hJ']; nlinarith
    · intro j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, logHeight₁_one]
        rw [hJ']; positivity
      · simpa using val_fld_4140
    · intro _
      rw [logHeight₁_zero, hJ']
      positivity
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hrn z hz, hφ z ((hm₁ z).1 ((hm₂ z).1 hz).1).1, fun x₀ hx₀ => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx₀
      have hm := meet F 2 1 _ _ _ (mvpolyPolyDef_778 A' B z / mvpolyPolyDef_778 A' B w) (CombinatoricsGraphNs876.combinatorics_graph_prop_of_inj_lem_14 e he) (hrn z hz)
        (hrn w hw) (by rw [witt_subspace_prop_of_mvpoly_poly_lem_138 z hz, witt_subspace_prop_of_mvpoly_poly_lem_138 w hw]; field_simp [core_arithmetic_eq_lem_15176 w hw, core_arithmetic_exists_lem_828])
      norm_num [Nat.choose] at hm
      refine (Arithmetic2.AbelianHeightsRootsNs.WittSubspaceNs850.abelian_heights_le_of_prime_spectrum_lem_22
        ((Arithmetic2.AbelianHeightsRootsNs.WittSubspaceNs850.abelian_heights_finite_lem_6 Arithmetic2.AbelianHeightsNs152.prime_spectrum_eq_lem_6 _ (hrn z hz)).subset
          Set.sdiff_subset) (Set.sdiff_subset_sdiff_right Set.subset_union_left)).trans ?_
      have : (n : ℝ) ≤ n' := by exact_mod_cast (Nat.le_succ n).trans hnn'
      linarith
  have matrix_linear_eq_lem_5150 : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    rw [exp_le_exp, hJ', hn', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hc1 : (T.filter fun z => z.1 ∈ E).card ≤ 16 * n ^ 3 * n := by
    refine (Finset.card_le_mul_card_image (f := fun z : ℚ × ℚ => z.1) _ (16 * n ^ 3)
      fun c _ => ?_).trans ?_
    · refine le_trans (Finset.card_le_card ?_) (card_le_of_irred_nat_deg_lem_2 common hP hirr IsPolyCoeffNatDegLePred6 hT hpos c)
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1.1, hz.2⟩
    · gcongr
      refine (Finset.card_le_card ?_).trans hE
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hz).2
  have norm_le_lem_26 : (T₁.filter fun z => ¬∏ a, (mvpolyPolyDef_778 A B z - e a) ≠ 0).card ≤ 16 * n ^ 3 * 3 := by
    refine (Finset.card_le_mul_card_image (f := fun z => mvpolyPolyDef_778 A B z) _ (16 * n ^ 3) fun c _ => ?_).trans ?_
    · refine card_le_of_irred_nat_deg_lem common hP hirr IsPolyCoeffNatDegLePred6 hT hA hnc ?_ ?_ c
      · intro z hz
        exact ((hm₁ z).1 (Finset.mem_filter.mp hz).1).1
      · intro z hz
        exact hB₁ z (Finset.mem_filter.mp hz).1
    · gcongr
      refine (Finset.card_le_card (t := Finset.univ.image e) ?_).trans (Finset.card_image_le.trans (by simp))
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      have h := (Finset.mem_filter.mp hz).2
      obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp (not_not.mp h)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (sub_eq_zero.mp ha).symm⟩
  have hc3 : T₂.card ≤ 16 * n ^ 3 * (T₂.image fun z => (mvpolyPolyDef_778 A B z - e 0) / (e 1 - e 0)).card := by
    refine Finset.card_le_mul_card_image _ _ fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    refine le_trans (Finset.card_le_card ?_) (card_le_of_irred_nat_deg_lem common hP hirr IsPolyCoeffNatDegLePred6 hT hA hnc
      (s := T₁) (fun z hz => ((hm₁ z).1 hz).1) hB₁ (mvpolyPolyDef_778 A B w))
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨((hm₂ z).1 hz.1).1, ?_⟩
    have h := hz.2
    rwa [div_left_inj' core_arithmetic_exists_lem_828, sub_left_inj] at h
  have hs1 : (T.filter fun z => z.1 ∈ E).card + T₁.card = T.card := by
    rw [hT₁]; exact Finset.card_filter_add_card_filter_not _
  have det_eq_lem_132 : (T₁.filter fun z => ¬∏ a, (mvpolyPolyDef_778 A B z - e a) ≠ 0).card + T₂.card = T₁.card := by
    rw [hT₂, add_comm]; exact Finset.card_filter_add_card_filter_not _
  have hN : (T.card : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
      16 * n ^ 3 * (T₂.image fun z => (mvpolyPolyDef_778 A B z - e 0) / (e 1 - e 0)).card := by
    have : T.card ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
        16 * n ^ 3 * (T₂.image fun z => (mvpolyPolyDef_778 A B z - e 0) / (e 1 - e 0)).card := by linarith
    exact_mod_cast this
  have h_step_hyp_55716 : ((16 * n ^ 3 * n + 16 * n ^ 3 * 3 + 16 * n ^ 3 * G (20 * (n + 1) ^ 5) : ℕ) : ℝ) ≤ G' n := by
    exact_mod_cast CombinatoricsGraphNs876.matrix_linear_le_lem_2 hG n
  push_cast at h_step_hyp_55716
  rw [hn'] at h_card_eq_hyp_30
  have val_fld_2826 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have hX := h_card_eq_hyp_30.trans (mul_le_mul_of_nonneg_left (hn' ▸ matrix_linear_eq_lem_5150) (Nat.cast_nonneg _))
  have hc : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hX hc, mul_le_mul_of_nonneg_right h_step_hyp_55716 (exp_pos (J / (n + 1))).le,
    mul_le_mul_of_nonneg_left val_fld_2826 (by positivity : (0 : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3)]

end Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
