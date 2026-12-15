import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3486

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix PolynomialRingsNs1366

variable {g k q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (PolynomialRingsStruct384 (Fin g))} {Γ : Subgroup (RingAut ℂ)}
  {F₁ F₂ G₁ G₂ F₁' F₂' val_fld_2232 h_step_hyp_16126 : V (Fin g) → ℂ}

def convexMeasureDef_116 (F₁ F₂ G₁ G₂ : V (Fin g) → ℂ) (x y : V (Fin g)) : ℂ :=
  F₁ (x + y) * F₂ (x + y) * (G₁ (x - y) * G₂ (x - y))

structure IsWittSubspacePropPred28 (X : PolynomialRingsNs1366 g k Γ) (σ : Γ) (q : ℕ) (F F' : V (Fin g) → ℂ) : Prop where
  form : MatrixLinearNs1424 X.Ω X.lattice q F
  sum_eq_lem_1672 : MatrixLinearNs1424 X.Ω X.lattice q F'
  conj : CoreArithmeticNs1308 σ.1 (X.action σ) F F'

theorem core_arithmetic_eq_lem_8294 (c : ℝ) (y : V (Fin g)) :
    (fun x => convexMeasureDef_116 F₁ F₂ G₁ G₂ x y) = mvpoly_poly_eq_lem_4 c y F₁ * mvpoly_poly_eq_lem_4 c y F₂ * (mvpoly_poly_eq_lem_4 c (-y) G₁ * mvpoly_poly_eq_lem_4 c (-y) G₂) := by
  funext x
  have e : ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)) = 1 := by
    rw [← PolynomialRingsNs1402.artin_galois_eq_lem_10166, PolynomialRingsNs1402.matrix_linear_eq_lem_13944]
    push_cast
    ring_nf
    exact PolynomialRingsNs1402.torus_fourier_ne_zero_lem
  simp only [convexMeasureDef_116, mvpoly_poly_eq_lem_4, Pi.mul_apply, sub_eq_add_neg]
  linear_combination (-(F₁ (x + y) * F₂ (x + y) * (G₁ (x + -y) * G₂ (x + -y))) *
    (1 + ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)))) * e

theorem schemes_curves_prop_of_matrix_lem_10 {c c' : ℝ} {F G : V (Fin g) → ℂ} (h : ComplexAnalyticNs154 Ω c F) (h' : ComplexAnalyticNs154 Ω c' G) : ComplexAnalyticNs154 Ω (c + c') (F * G) := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨f', hf', e'⟩ := h'
  refine ⟨f * f', hf.mul hf', fun x => ?_⟩
  simp only [Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, PolynomialRingsNs1402.artin_galois_eq_lem_10166]
  ring

theorem core_arithmetic_eq_lem_25516 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h₁ : MatrixLinearNs1424 Ω L q F₁) (h₂ : MatrixLinearNs1424 Ω L q F₂)
    (h₃ : MatrixLinearNs1424 Ω L q G₁) (h₄ : MatrixLinearNs1424 Ω L q G₂) (y : V (Fin g)) :
    MatrixLinearNs1424 Ω L (4 * q) fun x => convexMeasureDef_116 F₁ F₂ G₁ G₂ x y := by
  have artin_galois_prop_lem_1672 : ComplexAnalyticNs154 Ω ((4 * q : ℕ) : ℝ) fun x => convexMeasureDef_116 F₁ F₂ G₁ G₂ x y := by
    rw [core_arithmetic_eq_lem_8294 (q : ℝ) y, show ((4 * q : ℕ) : ℝ) = (q : ℝ) + q + (q + q) by push_cast; ring]
    exact schemes_curves_prop_of_matrix_lem_10 (schemes_curves_prop_of_matrix_lem_10 (h₁.1.mvpoly_poly_eq_lem_4 h_step_hyp_61992 y) (h₂.1.mvpoly_poly_eq_lem_4 h_step_hyp_61992 y)) (schemes_curves_prop_of_matrix_lem_10 (h₃.1.mvpoly_poly_eq_lem_4 h_step_hyp_61992 (-y)) (h₄.1.mvpoly_poly_eq_lem_4 h_step_hyp_61992 (-y)))
  refine ⟨artin_galois_prop_lem_1672, fun l hl => funext fun x => ?_⟩
  have e₁ := congrFun (h₁.2 l hl) (x + y)
  have e₂ := congrFun (h₂.2 l hl) (x + y)
  have e₃ := congrFun (h₃.2 l hl) (x - y)
  have e₄ := congrFun (h₄.2 l hl) (x - y)
  simp only [mvpoly_poly_eq_lem_4] at e₁ e₂ e₃ e₄ ⊢
  have s : sym (linear_recurrence_eq_of_computable_lem l) (x + y) + sym (linear_recurrence_eq_of_computable_lem l) (x - y) = 2 * sym (linear_recurrence_eq_of_computable_lem l) x := by
    simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, dotProduct_add, dotProduct_sub]
    ring
  have key : ex ((((4 * q : ℕ) : ℝ) : ℂ) * ((sym (linear_recurrence_eq_of_computable_lem l) x : ℝ) : ℂ)) =
      ex (((q : ℝ) : ℂ) * ((sym (linear_recurrence_eq_of_computable_lem l) (x + y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (linear_recurrence_eq_of_computable_lem l) (x + y) : ℝ) : ℂ)) *
        (ex (((q : ℝ) : ℂ) * ((sym (linear_recurrence_eq_of_computable_lem l) (x - y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (linear_recurrence_eq_of_computable_lem l) (x - y) : ℝ) : ℂ))) := by
    rw [← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166]
    congr 1
    have s' := congrArg (fun t : ℝ => (t : ℂ)) s
    push_cast at s' ⊢
    linear_combination (-2 * (q : ℂ)) * s'
  simp only [convexMeasureDef_116]
  rw [← e₁, ← e₂, ← e₃, ← e₄, key, show x + linear_recurrence_eq_of_computable_lem l + y = x + y + linear_recurrence_eq_of_computable_lem l by abel,
    show x + linear_recurrence_eq_of_computable_lem l - y = x - y + linear_recurrence_eq_of_computable_lem l by abel]
  ring

theorem core_arithmetic_eq_lem_9998 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h₁ : MatrixLinearNs1424 Ω L q F₁) (h₂ : MatrixLinearNs1424 Ω L q F₂)
    (h₃ : MatrixLinearNs1424 Ω L q G₁) (h₄ : MatrixLinearNs1424 Ω L q G₂) (x : V (Fin g)) :
    MatrixLinearNs1424 Ω L (4 * q) fun y => convexMeasureDef_116 F₁ F₂ G₁ G₂ x y := by
  have e : (fun y => convexMeasureDef_116 F₁ F₂ G₁ G₂ x y) = fun y => convexMeasureDef_116 F₁ F₂ (fun z => G₁ (-z)) (fun z => G₂ (-z)) y x := by
    funext y
    simp only [convexMeasureDef_116, add_comm x y, neg_sub]
  rw [e]
  exact core_arithmetic_eq_lem_25516 h_step_hyp_61992 h₁ h₂ h₃.matrix_linear_eq_lem_158 h₄.matrix_linear_eq_lem_158 x

theorem core_arithmetic_prop_lem_196 {u : AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ L)} {n : ℕ} {t t' : PolynomialRingsStruct384 (Fin g)} (h : ConvexMeasureNs1152 u n t t') :
    ConvexMeasureNs1152 u n (-t) (-t') := by
  rw [ConvexMeasureNs1152, smul_neg, smul_neg, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg, map_neg, h]

theorem core_arithmetic_eq_lem_3008 {X : PolynomialRingsNs1366 g k Γ} {σ : Γ} (p₁ : IsWittSubspacePropPred28 X σ q F₁ F₁') (p₂ : IsWittSubspacePropPred28 X σ q F₂ F₂')
    (p₃ : IsWittSubspacePropPred28 X σ q G₁ val_fld_2232) (p₄ : IsWittSubspacePropPred28 X σ q G₂ h_step_hyp_16126) {n : ℕ} {t t' : PolynomialRingsStruct384 (Fin g)} (n₀ : n ≠ 0)
    (ht : n • t ∈ X.lattice) (m : ConvexMeasureNs1152 (X.action σ) (2 * n) t t') :
    CoreArithmeticNs1308 σ.1 (X.action σ) (fun x => convexMeasureDef_116 F₁ F₂ G₁ G₂ x (linear_recurrence_eq_of_computable_lem t)) fun x => convexMeasureDef_116 F₁' F₂' val_fld_2232 h_step_hyp_16126 x (linear_recurrence_eq_of_computable_lem t') := by
  have hn : n • (-t) ∈ X.lattice := by rw [smul_neg]; exact neg_mem ht
  have mvpolyPolySumDef_62 := core_arithmetic_prop_lem_196 m
  have r : linear_recurrence_eq_of_computable_lem (-t) = -linear_recurrence_eq_of_computable_lem t := map_neg matrixLinearDef_536 t
  have r' : linear_recurrence_eq_of_computable_lem (-t') = -linear_recurrence_eq_of_computable_lem t' := map_neg matrixLinearDef_536 t'
  rw [core_arithmetic_eq_lem_8294 (q : ℝ) (linear_recurrence_eq_of_computable_lem t), core_arithmetic_eq_lem_8294 (q : ℝ) (linear_recurrence_eq_of_computable_lem t'), ← r, ← r']
  exact core_arithmetic_prop_lem_2156 (core_arithmetic_prop_lem_2156 (core_arithmetic_prop_lem_3394 p₁.sum_eq_lem_1672 p₁.conj n₀ ht m)
      (core_arithmetic_prop_lem_3394 p₂.sum_eq_lem_1672 p₂.conj n₀ ht m))
    (core_arithmetic_prop_lem_2156 (core_arithmetic_prop_lem_3394 p₃.sum_eq_lem_1672 p₃.conj n₀ hn mvpolyPolySumDef_62) (core_arithmetic_prop_lem_3394 p₄.sum_eq_lem_1672 p₄.conj n₀ hn mvpolyPolySumDef_62))

theorem core_arithmetic_ne_zero_lem_148 {X : PolynomialRingsNs1366 g k Γ} {σ : Γ} {a a' : V (Fin g)} (h : X.IsArtinGaloisExistsPred326 σ a a') {r : ℕ} (r₀ : r ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' val_fld_2232 h_step_hyp_16126 (n : ℕ) (t t' : PolynomialRingsStruct384 (Fin g)),
      IsWittSubspacePropPred28 X σ (r ^ 2) F₁ F₁' → IsWittSubspacePropPred28 X σ (r ^ 2) F₂ F₂' → IsWittSubspacePropPred28 X σ (r ^ 2) G₁ val_fld_2232 → IsWittSubspacePropPred28 X σ (r ^ 2) G₂ h_step_hyp_16126 →
        n ≠ 0 → n • t ∈ X.lattice → ConvexMeasureNs1152 (X.action σ) (2 * n) t t' →
          σ.1 (convexMeasureDef_116 F₁ F₂ G₁ G₂ a (linear_recurrence_eq_of_computable_lem t)) = κ * convexMeasureDef_116 F₁' F₂' val_fld_2232 h_step_hyp_16126 a' (linear_recurrence_eq_of_computable_lem t') := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := h (2 * r) (mul_ne_zero two_ne_zero r₀) (even_two_mul r)
  refine ⟨κ, inf_place_fld_8, fun F₁ F₂ G₁ G₂ F₁' F₂' val_fld_2232 h_step_hyp_16126 n t t' p₁ p₂ p₃ p₄ n₀ ht m => ?_⟩
  rw [d] at hκ
  exact hκ _ _ (core_arithmetic_eq_lem_25516 X.absDef_314 p₁.form p₂.form p₃.form p₄.form _)
    (core_arithmetic_eq_lem_25516 X.absDef_314 p₁.sum_eq_lem_1672 p₂.sum_eq_lem_1672 p₃.sum_eq_lem_1672 p₄.sum_eq_lem_1672 _) (core_arithmetic_eq_lem_3008 p₁ p₂ p₃ p₄ n₀ ht m)

theorem core_arithmetic_ne_zero_lem_766 {X : PolynomialRingsNs1366 g k Γ} {σ : Γ} {a a' b b' : V (Fin g)} (ha : X.IsArtinGaloisExistsPred326 σ a a')
    (hb : X.IsArtinGaloisExistsPred326 σ b b') {r : ℕ} (r₀ : r ≠ 0) : ∃ K : ℂ, K ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' val_fld_2232 h_step_hyp_16126,
      IsWittSubspacePropPred28 X σ (r ^ 2) F₁ F₁' → IsWittSubspacePropPred28 X σ (r ^ 2) F₂ F₂' → IsWittSubspacePropPred28 X σ (r ^ 2) G₁ val_fld_2232 → IsWittSubspacePropPred28 X σ (r ^ 2) G₂ h_step_hyp_16126 →
        σ.1 (convexMeasureDef_116 F₁ F₂ G₁ G₂ a b) = K * convexMeasureDef_116 F₁' F₂' val_fld_2232 h_step_hyp_16126 a' b' := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have r₁ : 2 * r ≠ 0 := mul_ne_zero two_ne_zero r₀
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := core_arithmetic_ne_zero_lem_148 ha r₀
  obtain ⟨μ, μ₀, hμ⟩ := hb (2 * r) r₁ (even_two_mul r)
  refine ⟨μ * κ, mul_ne_zero μ₀ inf_place_fld_8, fun F₁ F₂ G₁ G₂ F₁' F₂' val_fld_2232 h_step_hyp_16126 p₁ p₂ p₃ p₄ => ?_⟩
  rw [d] at hμ
  have hΨ := core_arithmetic_eq_lem_9998 X.absDef_314 p₁.form p₂.form p₃.form p₄.form a
  have hP := core_arithmetic_eq_lem_9998 X.absDef_314 p₁.sum_eq_lem_1672 p₂.sum_eq_lem_1672 p₃.sum_eq_lem_1672 p₄.sum_eq_lem_1672 a'
  obtain ⟨h_step_hyp_19362, h_le_hyp_12496, c⟩ := matrix_linear_exists_lem_1342 σ r₁ (even_two_mul r) (d ▸ hΨ)
  rw [d] at h_le_hyp_12496
  have z := matrix_linear_ne_zero_lem_384 X.absDef_314 (h_le_hyp_12496.1.add (hP.1.smul (-κ))) fun t' => by
    obtain ⟨n, n₀, hn⟩ := X.abs_ne_zero_of_finrank_lem t'
    obtain ⟨t, m, deriv_norm_integral_le_lem_2⟩ := core_arithmetic_mem_lem_496 (X := X) σ (n := 2 * n) (by positivity) t'
    have ht := deriv_norm_integral_le_lem_2 n hn
    have e₁ := core_arithmetic_eq_lem_3816 h_le_hyp_12496 c n₀ ht m
    have e₂ := hκ F₁ F₂ G₁ G₂ F₁' F₂' val_fld_2232 h_step_hyp_16126 n t t' p₁ p₂ p₃ p₄ n₀ ht m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e₁, e₂]
    ring
  have eq : h_step_hyp_19362 b' = κ * convexMeasureDef_116 F₁' F₂' val_fld_2232 h_step_hyp_16126 a' b' := by
    have := congrFun z b'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  rw [hμ _ _ hΨ h_le_hyp_12496 c, eq, mul_assoc]

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3486
