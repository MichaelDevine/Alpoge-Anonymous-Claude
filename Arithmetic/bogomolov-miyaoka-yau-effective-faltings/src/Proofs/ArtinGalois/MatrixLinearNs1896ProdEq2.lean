import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def prod_eq_lem_2 (m j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (m - j) + Finsupp.single 1 j

theorem artin_galois_prop_lem_790 {o : artinGaloisDef_192 (Fin 2)} (ho : ArtinGaloisNormNs2 o 0 1) {m k : ℕ} (hk : k ≤ m) :
    IsMvpolyPolyFinrankExistsPred102 o m ((Finset.range (k + 1)).image (prod_eq_lem_2 m)) := fun α hα => by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
  have hj := Finset.mem_range.mp hj
  refine ⟨by simp [prod_eq_lem_2]; omega, fun β hβ h => Finset.mem_image.mpr ⟨β 1, Finset.mem_range.mpr ?_, ?_⟩⟩
  · rw [Fin.sum_univ_two] at hβ
    by_contra hn
    have e1 : prod_eq_lem_2 m j = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp [prod_eq_lem_2]; omega
    have e2 : β = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp; omega
    refine h.not_ge ?_
    rw [e1]
    conv_rhs => rw [e2]
    rw [map_add, map_add o.toSyn (_ + _), map_nsmul, map_nsmul]
    exact add_le_add le_rfl (nsmul_le_nsmul_right (le_of_lt ho) _)
  · rw [Fin.sum_univ_two] at hβ
    ext i; fin_cases i <;> simp [prod_eq_lem_2]; omega

theorem artin_galois_exists_lem_344 : IsArtinGaloisEqPred1910 := by
  intro h_eq_hyp_3940 h_step_hyp_7826 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ o G e M ho hc X h1 h2 h3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 / 2 : ℚ) • (M 1 - M 0) := ⟨_, rfl⟩
  have zmodDef_270 : M 1 - M 0 = Y + Y := by rw [hY]; module
  rw [zmodDef_270] at h2 h3
  simp only [map_add, LinearMap.add_apply] at h2 h3
  choose C hC using h_step_hyp_7826 L Ω K t x ht hx B hB W _ o G e M hc ⟨0⟩
  obtain ⟨m, k, m0, hk, s, hs, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h_eq_hyp_3940 (B X X) (B X Y) (B Y Y) (B (convex_measure_eq_lem_120 K t) X) (B (convex_measure_eq_lem_120 K t) Y)
    (max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1)))) (by linarith) h1 (by linarith)
  obtain ⟨X', x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ : ∃ X', (X' = X ∨ X' = -X) ∧ (∀ Z, B Z X' = s * B Z X) ∧ s * s = 1 := by
    rcases hs with rfl | rfl
    · exact ⟨X, .inl rfl, by simp, by simp⟩
    · exact ⟨-X, .inr rfl, by simp, by simp⟩
  have core_arithmetic_le_lem_306 : C (X' - (1 / 2 : ℚ) • (M 0 + M 1)) ≤
      max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1))) := by
    rcases x1 with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  have coreArithmeticDef_782 : ∀ j ≤ k, mono (fun i => M i + (X' - (1 / 2 : ℚ) • (M 0 + M 1))) (prod_eq_lem_2 m j) =
      (m : ℚ) • X' + (2 * j - m : ℚ) • Y := fun j hj => by
    have a0 : prod_eq_lem_2 m j 0 = m - j := by simp [prod_eq_lem_2]
    have a1 : prod_eq_lem_2 m j 1 = j := by simp [prod_eq_lem_2]
    rw [mono, Fin.sum_univ_two, a0, a1, Nat.cast_sub (hj.trans hk), hY]
    module
  have inj : Function.Injective (prod_eq_lem_2 m) := fun a b h => by simpa [prod_eq_lem_2] using DFunLike.congr_fun h 1
  refine ⟨m, m0, X', x1, hC _ m _ (artin_galois_prop_lem_790 ho hk) (fun α hα => ?_) ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coreArithmeticDef_782 j hj, map_add, map_smul, map_smul, core_arithmetic_le_lem_5742, Rat.smul_def, Rat.smul_def]
    push_cast
    linarith [linear_recurrence_eq_lem_486 j hj]
  · rw [Finset.card_image_of_injective _ inj, Finset.card_range, Finset.sum_image fun a _ b _ h => inj h]
    refine lt_of_le_of_lt (by push_cast; gcongr) (linear_recurrence_eq_lem_500.trans_eq (Finset.sum_congr rfl fun j hj => ?_))
    have mvpoly_poly_eq_lem_1986 : B X' X' = B X X := by rw [core_arithmetic_le_lem_5742, hB.symm X', core_arithmetic_le_lem_5742, ← mul_assoc, core_arithmetic_le_lem_5916, one_mul]
    rw [coreArithmeticDef_782 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, mvpoly_poly_eq_lem_1986, hB.symm X' Y, core_arithmetic_le_lem_5742 Y,
      hB.symm Y X]
    push_cast
    ring

theorem artin_galois_eq_lem_7438 : IsArtinGaloisEqPred2022 := by
  intro h_eq_hyp_2228 h_step_hyp_55878 h_step_hyp_26650 h_step_hyp_6654 h_step_hyp_12804 h_cont_hyp_256 polynomialRingsDef_310 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch polynomial_rings_eq_lem_148 X h2 h1 h3
  have := hx.closed
  obtain ⟨⟨o, ho⟩, -⟩ := h_eq_hyp_2228 2
  obtain ⟨e, he⟩ := h_step_hyp_26650 K W (fun A w => w ∉ A ∧ B (convex_measure_eq_lem_120 K t) (c ⊤ - c A) ≤
    artinGaloisDef_56 A ⊤ * (B (convex_measure_eq_lem_120 K t) (c (A ⊔ K ∙ w) - c A) + B (convex_measure_eq_lem_120 K t) X / 2)) (fun A hA =>
      ((h_step_hyp_12804 L Ω K t x ht hx B hB W G D c ch polynomial_rings_eq_lem_148).2 A hA _ (half_pos h1)).imp fun w h => ⟨h.1, h⟩) 2 h2
  choose M hM using fun i => (h_step_hyp_55878 L Ω K t x ht hx W G _ (e i)).1 polynomial_rings_eq_lem_148.span (he i).1
  have hc : Chain2 L Ω o G e M := fun i => by simpa only [ho] using hM i
  obtain ⟨s1, s2⟩ := h_step_hyp_6654 L Ω K t x ht hx B hB W G D c ch polynomial_rings_eq_lem_148 2 o e M ho hc
  rw [Fin.sum_univ_two] at s1 s2
  have a0 := (he 0).2
  rw [(polynomial_rings_eq_lem_148.step _ _ _ (hM 0)).1.right hB] at a0
  have e0 : Submodule.span K (e '' {j | j < 0}) = ⊥ := by simp
  rw [e0, polynomial_rings_eq_lem_148.bot.1, sub_zero, s1.right hB, artinGaloisDef_56, finrank_top, finrank_bot, h2] at a0
  rw [s1.both hB s1, s2] at h3
  obtain ⟨m, m0, X', x1, φ, h0, hφ⟩ := polynomialRingsDef_310 L Ω K t x ht hx B hB W o G e M ((ho 0 1).mpr (by simp)) hc X h1 (by
    simp only [map_add, map_sub] at a0 ⊢
    push_cast at a0
    linarith) (by
    rw [show M 1 - M 0 = M 1 - D - (M 0 - D) by abel]
    generalize M 0 - D = P, M 1 - D = Q at h3 ⊢
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 ⊢
    linarith)
  obtain ⟨w, N, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h_cont_hyp_256 L Ω K t x ht hx W o G e M hc m _ φ h0 hφ
  have linear_recurrence_eq_lem_320 : PolynomialRingsChainNs4 L Ω (∑ i, c (K ∙ w i)) (∑ i, (N i - D)) := PolynomialRingsChainNs4.core_arithmetic_prop_lem_8 _ fun i _ => by
    simpa [polynomial_rings_eq_lem_148.bot.1] using (polynomial_rings_eq_lem_148.step _ _ _ (linear_recurrence_eq_lem_486 i)).1
  have linear_recurrence_eq_lem_844 : EffectiveForm L Ω (∑ i, c (K ∙ w i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X')) := by
    convert artin_galois_eq_lem_3242 (artin_galois_eq_lem_3242 linear_recurrence_eq_lem_320.artin_galois_prop_lem_2146 linear_recurrence_eq_lem_500) (artin_galois_eq_lem_7022 (q := m / 2) (by positivity) s1.symm.artin_galois_prop_lem_2146) using 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  refine ⟨m, m0, fun i => K ∙ w i, fun i => finrank_span_singleton (by simpa using (linear_recurrence_eq_lem_486 i).1), ?_⟩
  rcases x1 with rfl | rfl
  · exact .inl linear_recurrence_eq_lem_844
  · exact .inr (by simpa only [sub_neg_eq_add] using linear_recurrence_eq_lem_844)

theorem artin_galois_eq_lem_6802 : PolynomialRingsStruct400 := by
  intro ⟨_, hA⟩ hG h_step_hyp_20206 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch polynomial_rings_eq_lem_148
  have g := h_step_hyp_20206 L Ω K t x ht hx B hB W G D c ch polynomial_rings_eq_lem_148
  beta_reduce at g
  have a := (hG Ω K x hx W G).1
  rw [polynomial_rings_eq_lem_148.span] at a
  generalize (fun p : ArtinGaloisDefsNs6 Ω x => expDef_2 p.1 (G : Set W)) = ν at g a
  refine ⟨?_, fun A coeff_ne_zero_of_val_lem ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := (hA.degree Ω K x hx W W W).bounded ν ⊤ a
    refine ⟨submoduleDef_78 ν ⊤ + (|r| + |B (convex_measure_eq_lem_120 K t) D|) * finrank K W, fun A => ?_⟩
    have h1 := hr A le_top
    have h2 : (finrank K A : ℝ) ≤ finrank K W := by exact_mod_cast A.finrank_le
    have h3 : (0 : ℝ) ≤ finrank K A := by positivity
    rw [finrank_top] at h1
    nlinarith [g A, mul_le_mul_of_nonneg_right (le_abs_self r) (sub_nonneg.mpr h2), mul_nonneg (abs_nonneg r) h3,
      mul_le_mul_of_nonneg_left (neg_abs_le (B (convex_measure_eq_lem_120 K t) D)) h3,
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (B (convex_measure_eq_lem_120 K t) D))]
  have hD := hA.degree Ω K x hx W (W ⧸ A) W
  have hQ := hA.degree Ω K x hx (W ⧸ A) W W
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hD.schemes_curves_prop_lem_1224 ν A.mkQ ⊤ a
  rw [Submodule.map_top, A.range_mkQ] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  rw [A.ker_mkQ, top_inf_eq] at core_arithmetic_exists_lem_182
  have := Submodule.Quotient.nontrivial_iff.mpr coeff_ne_zero_of_val_lem
  obtain ⟨v, -, v0, core_arithmetic_eq_lem_15176⟩ := hQ.small _ ⊤ ε witt_subspace_eq_lem_336 top_ne_bot hε
  obtain ⟨w, rfl⟩ := A.mkQ_surjective v
  have polynomial_rings_lt_lem_158 : w ∉ A := fun h => v0 ((Submodule.Quotient.mk_eq_zero A).mpr h)
  obtain ⟨-, matrix_linear_ne_zero_lem_334⟩ := hD.schemes_curves_prop_lem_1224 ν A.mkQ (A ⊔ K ∙ w) (submodule_deg_le_lem hA hx a le_top)
  have e1 : (A ⊔ K ∙ w).map A.mkQ = K ∙ A.mkQ w := by simp [Submodule.map_sup, Submodule.map_span]
  rw [A.ker_mkQ, inf_eq_right.mpr le_sup_left, e1, artin_galois_eq_of_submodule_lem_18 (ν' := fun b => coreArithmeticDef_68 (ν b) A.mkQ ⊤) fun b z hz => by
    unfold coreArithmeticDef_68
    congr 1
    ext s
    refine exists_congr fun u => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    have : u ∈ ((A ⊔ K ∙ w).map A.mkQ).comap A.mkQ := by rw [e1, Submodule.mem_comap, h.2.1]; exact hz
    rwa [Submodule.comap_map_mkQ, ← sup_assoc, sup_idem] at this, (hQ.line _ ⊤ _ witt_subspace_eq_lem_336 trivial v0).2] at matrix_linear_ne_zero_lem_334
  have r1 : (finrank K (⊤ : Submodule K (W ⧸ A)) : ℝ) = artinGaloisDef_56 A ⊤ := by
    rw [artinGaloisDef_56, finrank_top, finrank_top, ← A.finrank_quotient_add_finrank]; push_cast; ring
  have abelianHeightsDef_526 : 0 < artinGaloisDef_56 A ⊤ := by rw [← r1, finrank_top]; exact_mod_cast finrank_pos
  have r2 : finrank K ↥(A ⊔ K ∙ w) = finrank K A + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A (K ∙ w)
    rwa [(Submodule.disjoint_span_singleton_of_notMem polynomial_rings_lt_lem_158).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (fun h => polynomial_rings_lt_lem_158 (by simp [h]))] at this
  refine ⟨w, polynomial_rings_lt_lem_158, ?_⟩
  rw [r1, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, sub_le_iff_le_add, div_le_iff₀ abelianHeightsDef_526, ← g, ← g, ← g, r2] at core_arithmetic_eq_lem_15176
  rw [map_sub, map_sub]
  unfold artinGaloisDef_56 at core_arithmetic_eq_lem_15176 ⊢
  push_cast at core_arithmetic_eq_lem_15176
  linarith

end Arithmetic2.Parshin.MatrixLinearNs1896
