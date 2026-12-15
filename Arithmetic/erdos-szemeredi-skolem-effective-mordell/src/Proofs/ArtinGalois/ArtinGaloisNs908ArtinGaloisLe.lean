module
public import Proofs.ArtinGalois.ArtinGaloisNs908ArtinGaloisEq
public import Proofs.CombinatoricsGraph.ArtinGaloisNs908CombinatoricsGraphDeg

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs908
open Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma artin_galois_le_lem_2514 (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    (1 + g + 2 * g * g) * (2 * g) ≤ G^[6] g := by
  have h1 : (1 + g + 2 * g * g) * (2 * g) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g <;> norm_num
    · calc (1 + g + 2 * g * g) * (2 * g) = 4 * g ^ 3 + 2 * g ^ 2 + 2 * g := by ring
        _ ≤ g ^ 4 + 8 * g ^ 3 + 24 * g ^ 2 + 32 * g + 16 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
        _ = (g + 2) ^ 4 := by ring
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G g ≤ G^[6] g := by
    simpa using (core_arithmetic_eq_lem_4820 G hG).2.2.2.1 1 6 g g (by norm_num) le_rfl
  exact h1.trans ((hG.2 g).trans h2)

omit [NumberField F] in
lemma deriv_prop_lem {P : F[X][X]} {g : ℕ} (hP : DegreeLe P g) :
    DegreeLe (derivative P) g := by
  refine ⟨(natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hP.1), fun i => ?_⟩
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : F[X]) + 1).natDegree = 0 := by
    rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hP.2 _

lemma ncard_abs_le_lem_28 (hV : SchemesCurvesNs258) (hG : CoreArithmeticNs3170 G) {P : F[X][X]} {t y : K} {g : ℕ}
    (hM : IsModel P t y) (hP : DegreeLe P g) {D : Derivation F K K} (hD : D t = 1) :
    {O : points_2 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨hfin, hrank⟩ := IsModel.convex_measure_eq_of_measurable_lem hM
  have matrix_linear_mem_lem_1702 := hM.transcendental
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have h_ne_zero_hyp_500 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have h_nat_deg_le_hyp_44 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  obtain ⟨V, R, h_step_hyp_14068, h_deg_hyp_20, h_step_hyp_47260⟩ :=
    nat_deg_exists_lem_38 hM hP (deriv_prop_lem hP) (deriv_ne_zero_lem_34 hM)
  have h_step_hyp_18170 : mvpolyPolyMvpolyDef_266 t y (V * derivative P) = mvpolyPolyMvpolyDef_266 t y (C R) := by
    simpa [mvpolyPolyMvpolyDef_266, eval₂_mul, eval₂_C] using h_step_hyp_47260
  have hsub : {O : points_2 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ⊆
      ({O : points_2 F K | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (value_2 O t) = 0}) ∪
        {O | R.eval (value_2 O t) = 0} := by
    intro O hO
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hO ⊢
    by_cases h_mem_hyp_2992 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl h_mem_hyp_2992)
    by_cases hl : P.leadingCoeff.eval (value_2 O t) = 0
    · exact Or.inl (Or.inr hl)
    have h_mem_hyp_2612 : y ∈ O.1 := combinatorics_graph_mem_lem_268 hV hM h_mem_hyp_2992 hl
    refine Or.inr ?_
    by_contra h_supp_mem_hyp_58
    apply hO
    refine ⟨h_mem_hyp_2992, h_mem_hyp_2612, artin_galois_mem_of_deriv_lem_2 hV hM hD h_mem_hyp_2992 h_mem_hyp_2612 fun hs => h_supp_mem_hyp_58 ?_⟩
    have e1 := (combinatorics_graph_mem_lem_386 hV h_mem_hyp_2992 h_mem_hyp_2612 (V * derivative P)).2
    have e2 := (combinatorics_graph_mem_lem_386 hV h_mem_hyp_2992 h_mem_hyp_2612 (C R)).2
    have matrix_linear_eq_lem_9940 := (combinatorics_graph_mem_lem_386 hV h_mem_hyp_2992 h_mem_hyp_2612 (derivative P)).2
    calc R.eval (value_2 O t) = (C R).evalEval (value_2 O t) (value_2 O y) := by rw [evalEval_C]
      _ = value_2 O (mvpolyPolyMvpolyDef_266 t y (C R)) := e2.symm
      _ = value_2 O (mvpolyPolyMvpolyDef_266 t y (V * derivative P)) := by rw [h_step_hyp_18170]
      _ = (V * derivative P).evalEval (value_2 O t) (value_2 O y) := e1
      _ = V.evalEval (value_2 O t) (value_2 O y) *
          (derivative P).evalEval (value_2 O t) (value_2 O y) := evalEval_mul _   _ _ _
      _ = 0 := by rw [← matrix_linear_eq_lem_9940, hs, mul_zero]
  have hn : finrank F⟮t⟯ K ≤ g := by rw [hrank]; exact hP.1
  have h_card_hyp_132 : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
      R.natDegree * (2 * finrank F⟮t⟯ K) ≤ G^[6] g := by
    refine le_trans ?_ (artin_galois_le_lem_2514 hG g)
    have e : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
        R.natDegree * (2 * finrank F⟮t⟯ K) =
        (1 + P.leadingCoeff.natDegree + R.natDegree) * (2 * finrank F⟮t⟯ K) := by ring
    rw [e]
    exact Nat.mul_le_mul (add_le_add (add_le_add le_rfl h_nat_deg_le_hyp_44) h_deg_hyp_20) (Nat.mul_le_mul_left 2 hn)
  have h1 := finrank_ncard_abs_le_lem_2 hV matrix_linear_mem_lem_1702 hfin
  have h2 := finrank_ncard_nat_deg_eq_zero_lem hV matrix_linear_mem_lem_1702 hfin h_ne_zero_hyp_500
  have h3 := finrank_ncard_nat_deg_eq_zero_lem hV matrix_linear_mem_lem_1702 hfin h_step_hyp_14068
  refine (Set.encard_le_encard hsub).trans ?_
  refine (Set.encard_union_le _ _).trans ?_
  refine (add_le_add (Set.encard_union_le _ _) h3).trans ?_
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans ?_
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr h_card_hyp_132

lemma artin_galois_eq_lem_5208 (hV : SchemesCurvesNs258) {O : points_2 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : value_2 O (x * z) = value_2 O x * value_2 O z := by
  obtain ⟨φ, hφ, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  simpa using h

lemma artin_galois_le_lem_3060 (hG : CoreArithmeticNs3170 G) (g : ℕ) : 8 * (g + 1) ^ 3 ≤ G^[6] g := by
  have hmono : G^[2] g ≤ G^[6] g := (core_arithmetic_eq_lem_4820 G hG).2.2.2.1 2 6 g g (by norm_num) le_rfl
  have h2 : G^[2] g = G (G g) := rfl
  have h_step_hyp_40434 := hG.2 (G g)
  have h_le_hyp_724 := hG.2 g
  have ideal_mem_lem_130 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
  have h4 : g + 4 ≤ G g + 2 := by omega
  have e1 : (g + 4) ^ 4 ≤ (g + 4) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (g + 4) ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h4 _
  have matrix_linear_eq_lem_9940 : 8 * (g + 1) ^ 3 ≤ (g + 4) ^ 4 := by nlinarith [sq_nonneg (g + 1), sq_nonneg (g + 4)]
  omega

lemma ncard_abs_eq_zero_lem_20 (hV : SchemesCurvesNs258) (hG : CoreArithmeticNs3170 G) {P : F[X][X]} {t y : K} {g : ℕ}
    {H : ℝ} (hM : IsModel P t y) (hP : DegreeLe P g) (h_step_hyp_35220 : height_2 P ≤ H) {a : K}
    (ha : CoreArithmeticNs42 F t y g H a) (ha0 : a ≠ 0) :
    {O : points_2 F K | value_2 O a = 0 ∨
      G^[6] g * (1 + H + ht (value_2 O t) + ht (value_2 O y)) < ht (value_2 O a)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨A, B, hB0, combinatoricsGraphDef_90, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, hrep⟩ := ha
  have hH : 0 ≤ H := (coeff_le_lem_48 P 0 0).1.trans h_step_hyp_35220
  obtain ⟨hfin, hrank⟩ := IsModel.convex_measure_eq_of_measurable_lem hM
  have hng : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have matrix_linear_mem_lem_1702 := hM.transcendental
  have hBt : aeval t B ≠ 0 := fun h => matrix_linear_mem_lem_1702 ⟨B, hB0, h⟩
  have hCB : mvpolyPolyMvpolyDef_266 t y (C B) = aeval t B := by simp [mvpolyPolyMvpolyDef_266]
  have h_eq_hyp_5202 : aeval t B * a = mvpolyPolyMvpolyDef_266 t y A := hrep
  have h_ne_zero_hyp_1368 : mvpolyPolyMvpolyDef_266 t y A ≠ 0 := by rw [← h_eq_hyp_5202]; exact mul_ne_zero hBt ha0
  obtain ⟨V, R, h_step_hyp_14068, h_step_hyp_33862, h_step_hyp_47260⟩ := nat_deg_exists_lem_38 hM hP combinatoricsGraphDef_90 h_ne_zero_hyp_1368
  have zmodDef_324 : mvpolyPolyMvpolyDef_266 t y (C R) = aeval t R := by simp [mvpolyPolyMvpolyDef_266]
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have h_ne_zero_hyp_500 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have h_nat_deg_le_hyp_56 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have hA : CoreArithmeticNs3446 A g H := ⟨combinatoricsGraphDef_90, h_step_hyp_20170⟩
  have hBs : CoreArithmeticNs3446 (C B) g H := combinatorics_graph_prop_of_coeff_nat_deg_lem_4 h_step_hyp_16512 h_mvpoly_poly_ne_zero_hyp hH
  have h_le_hyp_2116 := artin_galois_le_lem_3060 hG g
  have hsub : {O : points_2 F K | value_2 O a = 0 ∨
      G^[6] g * (1 + H + ht (value_2 O t) + ht (value_2 O y)) < ht (value_2 O a)} ⊆
      ({O | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (value_2 O t) = 0}) ∪
      ({O | B.eval (value_2 O t) = 0} ∪ {O | R.eval (value_2 O t) = 0}) := by
    intro O hO
    by_cases h_mem_hyp_2992 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl h_mem_hyp_2992)
    by_cases hlc : P.leadingCoeff.eval (value_2 O t) = 0
    · exact Or.inl (Or.inr hlc)
    by_cases h_step_hyp_31994 : B.eval (value_2 O t) = 0
    · exact Or.inr (Or.inl h_step_hyp_31994)
    by_cases h_supp_mem_hyp_58 : R.eval (value_2 O t) = 0
    · exact Or.inr (Or.inr h_supp_mem_hyp_58)
    exfalso
    have h_mem_hyp_2612 := combinatorics_graph_mem_lem_268 hV hM h_mem_hyp_2992 hlc
    obtain ⟨h_step_hyp_18290, hAv⟩ := combinatorics_graph_mem_lem_386 hV h_mem_hyp_2992 h_mem_hyp_2612 A
    obtain ⟨h_eq_hyp_8564, h_eq_hyp_8422⟩ := combinatorics_graph_mem_lem_386 hV h_mem_hyp_2992 h_mem_hyp_2612 (C B)
    obtain ⟨h_step_hyp_39134, -⟩ := combinatorics_graph_mem_lem_386 hV h_mem_hyp_2992 h_mem_hyp_2612 V
    obtain ⟨-, h_step_hyp_24504⟩ := combinatorics_graph_mem_lem_386 hV h_mem_hyp_2992 h_mem_hyp_2612 (C R)
    rw [hCB, evalEval_C] at h_eq_hyp_8422
    rw [hCB] at h_eq_hyp_8564
    rw [zmodDef_324, evalEval_C] at h_step_hyp_24504
    have h_step_hyp_38734 : A.evalEval (value_2 O t) (value_2 O y) ≠ 0 := by
      intro h0
      apply h_supp_mem_hyp_58
      rw [← h_step_hyp_24504, ← h_step_hyp_47260, artin_galois_eq_lem_5208 hV h_step_hyp_39134 h_step_hyp_18290, hAv, h0, mul_zero]
    obtain ⟨h_step_hyp_17270, h_step_hyp_5756⟩ := artin_galois_mem_lem_462 hV h_eq_hyp_8564 (by rw [h_eq_hyp_8422]; exact h_step_hyp_31994)
    have h_step_hyp_35994 : a = (aeval t B)⁻¹ * mvpolyPolyMvpolyDef_266 t y A := by
      rw [← h_eq_hyp_5202, ← mul_assoc, inv_mul_cancel₀ hBt, one_mul]
    have hva : value_2 O a = (B.eval (value_2 O t))⁻¹ * A.evalEval (value_2 O t) (value_2 O y) := by
      rw [h_step_hyp_35994, artin_galois_eq_lem_5208 hV h_step_hyp_17270 h_step_hyp_18290, h_step_hyp_5756, h_eq_hyp_8422, hAv]
    rcases hO with h0 | hhi
    · rw [hva] at h0
      exact mul_ne_zero (inv_ne_zero h_step_hyp_31994) h_step_hyp_38734 h0
    · rw [hva] at hhi
      have hx := log_height_le_lem_50 (value_2 O t)
      have hz := log_height_le_lem_50 (value_2 O y)
      have e1 := log_height_eq_zero_lem_2 (B.eval (value_2 O t))⁻¹ (A.evalEval (value_2 O t) (value_2 O y))
      rw [log_height_eq_lem_34] at e1
      have e2 := log_le_lem_444 hBs (value_2 O t) (value_2 O y)
      rw [evalEval_C] at e2
      have matrix_linear_eq_lem_9940 := log_le_lem_444 hA (value_2 O t) (value_2 O y)
      have diff_on_diff_exists_lem_8 : Real.log (g + 1) ≤ g := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity)
        linarith
      set c : ℝ := ((G^[6] g : ℕ) : ℝ) with hc
      have h_le_hyp_8446 : (8 * (g + 1) ^ 3 : ℝ) ≤ c := by rw [hc]; exact_mod_cast h_le_hyp_2116
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      have linear_recurrence_eq_lem_486 : (4 * g : ℝ) ≤ c := by nlinarith
      have linear_recurrence_eq_lem_500 : (2 * (g + 1) ^ 2 : ℝ) ≤ c := by nlinarith
      have linear_recurrence_eq_lem_320 : (2 * (g + 1) ^ 2 * g : ℝ) ≤ c := by nlinarith
      have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 hH
      have abelian_heights_eq_lem_2914 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_320 hx
      have val_fld_1812 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_320 hz
      nlinarith
  have h1 := finrank_ncard_abs_le_lem_2 hV matrix_linear_mem_lem_1702 hfin
  have h2 := finrank_ncard_nat_deg_eq_zero_lem hV matrix_linear_mem_lem_1702 hfin h_ne_zero_hyp_500
  have h3 := finrank_ncard_nat_deg_eq_zero_lem hV matrix_linear_mem_lem_1702 hfin hB0
  have h4 := finrank_ncard_nat_deg_eq_zero_lem hV matrix_linear_mem_lem_1702 hfin h_step_hyp_14068
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans
    ((add_le_add ((Set.encard_union_le _ _).trans (add_le_add h1 h2))
      ((Set.encard_union_le _ _).trans (add_le_add h3 h4))).trans ?_))
  norm_cast
  set n := finrank F⟮t⟯ K
  have f2 : P.leadingCoeff.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul h_nat_deg_le_hyp_56 (by omega)
  have linear_recurrence_eq_lem_228 : B.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul h_step_hyp_16512 (by omega)
  have linear_recurrence_eq_lem_836 : R.natDegree * (2 * n) ≤ 2 * g * g * (2 * g) := Nat.mul_le_mul h_step_hyp_33862 (by omega)
  have linear_recurrence_eq_lem_360 : 2 * g + g * (2 * g) + (g * (2 * g) + 2 * g * g * (2 * g)) ≤ 8 * (g + 1) ^ 3 := by
    nlinarith [sq_nonneg g]
  omega

end Corollaries.Curves.ArtinGaloisNs908
