module
public import Proofs.WittSubspace.EffectiveFormCardLePred42
public import Proofs.PolynomialRings.ArtinGaloisNs2802CardLePred110

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceValuesNs
open NumberField MvPolynomial Module Arithmetic2.V.EffectiveForm Height ArtinGaloisNs2802.PolynomialRingsNs1236

section Values
variable {K F γ : Type} [Field K] [Field F]

theorem matrix_linear_eq_lem_226 (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, hx]

theorem artin_galois_mem_lem_24 (z : Arithmetic2.V.CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [matrix_linear_eq_lem_226 z (mul_mem ha hb), matrix_linear_eq_lem_226 z ha, matrix_linear_eq_lem_226 z hb, ← map_mul]
  rfl

theorem mvpoly_poly_mem_lem_304 (z : Arithmetic2.V.CoreArithmeticNs62 K F) {c : γ → K} (hc : ∀ j, c j ∈ z.A) (P : MvPolynomial γ ℤ) :
    aeval c P ∈ z.A ∧ z.val (aeval c P) = aeval (fun j => z.val (c j)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    have hm : (m : K) ∈ z.A := intCast_mem _ m
    refine ⟨by simpa using hm, ?_⟩
    show z.val (aeval c (C m)) = aeval (fun j => z.val (c j)) (C m)
    rw [aeval_C, aeval_C, algebraMap_int_eq, algebraMap_int_eq, eq_intCast, eq_intCast, matrix_linear_eq_lem_226 z hm]
    have e : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [e, map_intCast]
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := hq
    refine ⟨by rw [map_add]; exact add_mem hp1 polynomial_rings_eq_lem_774, ?_⟩
    rw [map_add, map_add, matrix_linear_eq_lem_226 z (add_mem hp1 polynomial_rings_eq_lem_774)]
    have e : (⟨aeval c p + aeval c q, add_mem hp1 polynomial_rings_eq_lem_774⟩ : z.A) = ⟨aeval c p, hp1⟩ + ⟨aeval c q, polynomial_rings_eq_lem_774⟩ := rfl
    rw [e, map_add, ← matrix_linear_eq_lem_226 z hp1, ← matrix_linear_eq_lem_226 z polynomial_rings_eq_lem_774, hp2, norm_le_lem_540]
  | mul_X p j hp =>
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨by rw [map_mul, aeval_X]; exact mul_mem hp1 (hc j), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, artin_galois_mem_lem_24 z hp1 (hc j), hp2]

end Values

section WittSubspaceNs360
variable {F : Type} [Field F] [NumberField F]

theorem fin_place_finite_of_sum_lem (x : F) (V : Finset (FinitePlace F)) :
    ∑ w ∈ V, Real.posLog (w x) ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  have hfin : (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite :=
    (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => by
      simp only [Function.mem_support] at hw
      simp only [Function.mem_mulSupport]
      intro h1
      rw [h1, Real.posLog_one] at hw
      exact hw rfl
  rw [finsum_eq_sum_of_support_subset _ (s := V ∪ hfin.toFinset)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ (hfin.mem_toFinset.2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => Real.posLog_nonneg

theorem inf_place_log_height_le_of_fin_place_lem (x : F) (V : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v.1 x) + ∑ w ∈ V, Real.posLog (w.1 x) ≤ logHeight₁ x := by
  have h := NumberField.logHeight₁_eq x
  have h2 := fin_place_finite_of_sum_lem x V
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) + ∑ w ∈ V, Real.posLog (w x) ≤ _
  linarith

end WittSubspaceNs360

theorem witt_subspace_le_lem_894 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n m : ℕ) :
    ((2 ^ (n + 1) + 1) ^ (n + 1) ^ m) ^ 2 * G n ≤ G^[3] (n + m) := by
  set b := n + m
  have hb := hG.2 b
  have h1 : 2 ^ (n + 1) + 1 ≤ G b := by
    have := Nat.one_le_two_pow (n := n + 1)
    have h3 : 2 ^ (n + 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h4 : 2 ^ (b + 2) ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ 2 (n + 1)] at h3
    omega
  have h2 : (n + 1) ^ m ≤ G b :=
    ((Nat.pow_le_pow_left (by omega : n + 1 ≤ b + 2) m).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hb
  have h_eq_hyp_696 : b < G b := by
    have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    omega
  have hN : (2 ^ (n + 1) + 1) ^ (n + 1) ^ m ≤ G (G b) :=
    calc (2 ^ (n + 1) + 1) ^ (n + 1) ^ m ≤ G b ^ G b :=
          (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
      _ ≤ (G b + 2) ^ (G b + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G b) := hG.2 _
  have h_step_hyp_55716 : G n ≤ G (G b) := hG.1 (by omega)
  have hY : 1 ≤ G (G b) := le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 (G b))
  calc ((2 ^ (n + 1) + 1) ^ (n + 1) ^ m) ^ 2 * G n ≤ G (G b) ^ 2 * G (G b) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) h_step_hyp_55716
    _ = G (G b) ^ 3 := by ring
    _ ≤ (G (G b) + 2) ^ (G (G b) + 2) :=
        (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G b)) := hG.2 _
    _ = G^[3] b := rfl

theorem inf_place_log_le_of_mvpoly_poly_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hq : IsSumLePred28 G) {K F γ : Type} [Field K] [Field F]
    [NumberField F] [Fintype γ] (n : ℕ) (c : γ → K) (z : Arithmetic2.V.CoreArithmeticNs62 K F) (hc : ∀ j, c j ∈ z.A)
    (hden : ∀ b : MvPolynomial γ ℤ, Bounded2 n b → aeval c b ≠ 0 → z.val (aeval c b) ≠ 0) :
    ∃ ν : AbsoluteValue F ℝ → ℝ, (∀ v, 1 ≤ ν v) ∧ (∀ v a, QuotOfSize n c a → a ∈ z.A → v (z.val a) ≤ ν v) ∧
      ∀ V : Finset (FinitePlace F), ∑ v : InfinitePlace F, v.mult * Real.log (ν v.1) + ∑ w ∈ V, Real.log (ν w.1) ≤
        G^[3] (n + Fintype.card γ) * (finrank ℚ F + ∑ j, logHeight₁ (z.val (c j))) := by
  classical
  set submoduleDef_248 : γ → F := fun j => z.val (c j) with hcz
  set ConvexMeasureNs564 := ((IsMvpolyPolyCardLePred38 γ n) ×ˢ (IsMvpolyPolyCardLePred38 γ n)).filter
    (fun p : MvPolynomial γ ℤ × MvPolynomial γ ℤ => Bounded2 n p.1 ∧ Bounded2 n p.2 ∧ aeval c p.2 ≠ 0) with h_step_hyp_17772
  set q : MvPolynomial γ ℤ × MvPolynomial γ ℤ → F := fun p => aeval submoduleDef_248 p.1 / aeval submoduleDef_248 p.2 with h_step_hyp_4582
  refine ⟨fun u => ∏ p ∈ ConvexMeasureNs564, max 1 (u (q p)), fun u => Finset.one_le_prod₀ fun p _ => le_max_left _ _, ?_, ?_⟩
  · rintro u a ⟨A, B, hA, hB, hB0, he⟩ ha
    have hp : (A, B) ∈ ConvexMeasureNs564 :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨supp_mem_of_mvpoly_poly_lem_4 hA, supp_mem_of_mvpoly_poly_lem_4 hB⟩, hA, hB, hB0⟩
    have hAv := mvpoly_poly_mem_lem_304 z hc A
    have h_step_hyp_31994 := mvpoly_poly_mem_lem_304 z hc B
    have hmul : z.val (aeval c B) * z.val a = z.val (aeval c A) := by
      rw [← artin_galois_mem_lem_24 z h_step_hyp_31994.1 ha, he]
    have hva : z.val a = q (A, B) := by
      show _ = aeval submoduleDef_248 A / aeval submoduleDef_248 B
      rw [← hAv.2, ← h_step_hyp_31994.2, eq_div_iff (hden B hB hB0), mul_comm]
      exact hmul
    rw [hva]
    calc u (q (A, B)) ≤ max 1 (u (q (A, B))) := le_max_right _ _
      _ = ∏ p ∈ {(A, B)}, max 1 (u (q p)) := (Finset.prod_singleton _ _).symm
      _ ≤ ∏ p ∈ ConvexMeasureNs564, max 1 (u (q p)) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.2 hp)
            (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _)
  · intro V
    have diff_on_diff_exists_lem_8 : ∀ u : AbsoluteValue F ℝ,
        Real.log (∏ p ∈ ConvexMeasureNs564, max 1 (u (q p))) = ∑ p ∈ ConvexMeasureNs564, Real.posLog (u (q p)) := by
      intro u
      rw [Real.log_prod (fun p _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')]
      exact Finset.sum_congr rfl fun p _ => (Real.posLog_eq_log_max_one (u.nonneg _)).symm
    simp only [diff_on_diff_exists_lem_8]
    have hswap : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ p ∈ ConvexMeasureNs564, Real.posLog (v.1 (q p)) +
        ∑ w ∈ V, ∑ p ∈ ConvexMeasureNs564, Real.posLog (w.1 (q p)) =
        ∑ p ∈ ConvexMeasureNs564, (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v.1 (q p)) +
          ∑ w ∈ V, Real.posLog (w.1 (q p))) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum]
        exact Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have e1 : ∀ x : F, logHeight₁ x = finrank ℚ F * AbcStatement.ht x := fun x => by
      show _ = _ * (logHeight₁ x / finrank ℚ F)
      field_simp
    set X : ℝ := finrank ℚ F + ∑ j, logHeight₁ (submoduleDef_248 j) with hX
    have h_step_hyp_61424 : 0 ≤ X := add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
    have h_le_hyp_5456 : ∀ p ∈ ConvexMeasureNs564, logHeight₁ (q p) ≤ G n * X := by
      intro p hp
      obtain ⟨-, hb1, hb2, polynomial_rings_eq_lem_496⟩ := Finset.mem_filter.1 hp
      have matrix_linear_eq_lem_4296 := mvpoly_poly_mem_lem_304 z hc p.2
      have coeff_ne_zero_of_val_lem : aeval submoduleDef_248 p.2 ≠ 0 := by rw [← matrix_linear_eq_lem_4296.2]; exact hden p.2 hb2 polynomial_rings_eq_lem_496
      have h_eq_hyp_7622 := hq n F γ submoduleDef_248 (q p) ⟨p.1, p.2, hb1, hb2, coeff_ne_zero_of_val_lem, by simp only [h_step_hyp_4582]; field_simp⟩
      calc logHeight₁ (q p) = finrank ℚ F * AbcStatement.ht (q p) := e1 _
        _ ≤ finrank ℚ F * (G n * (1 + ∑ l, AbcStatement.ht (submoduleDef_248 l))) := mul_le_mul_of_nonneg_left h_eq_hyp_7622 hd.le
        _ = G n * (finrank ℚ F + ∑ l, finrank ℚ F * AbcStatement.ht (submoduleDef_248 l)) := by rw [← Finset.mul_sum]; ring
        _ = G n * X := by simp only [hX, e1]
    have h_le_hyp_9248 : ConvexMeasureNs564.card ≤ ((2 ^ (n + 1) + 1) ^ (n + 1) ^ Fintype.card γ) ^ 2 :=
      (Finset.card_filter_le _ _).trans (by
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul card_le_lem_734 card_le_lem_734)
    have polyCoeffSumDef_2 : ConvexMeasureNs564.card * G n ≤ G^[3] (n + Fintype.card γ) :=
      (Nat.mul_le_mul_right _ h_le_hyp_9248).trans (witt_subspace_le_lem_894 hG n _)
    calc _ ≤ ∑ p ∈ ConvexMeasureNs564, logHeight₁ (q p) := Finset.sum_le_sum fun p _ => inf_place_log_height_le_of_fin_place_lem (q p) V
      _ ≤ ∑ _p ∈ ConvexMeasureNs564, (G n * X : ℝ) := Finset.sum_le_sum h_le_hyp_5456
      _ = ((ConvexMeasureNs564.card * G n : ℕ) : ℝ) * X := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ G^[3] (n + Fintype.card γ) * X := mul_le_mul_of_nonneg_right (by exact_mod_cast polyCoeffSumDef_2) h_step_hyp_61424

end Corollaries.LogCotangent.WittSubspaceValuesNs
