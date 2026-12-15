import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (ConvexMeasureNs106)

section MatrixLinearNs1572
variable {L : Type} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_le_lem_3200 (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊔ b) (a' ⊔ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  have h := ConvexMeasureNs2062.convex_measure_le_lem_3904 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ConvexMeasureNs2062.convex_measure_le_lem_3904 a a' b]

private theorem convex_measure_le_lem_920 (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊓ b) (a' ⊓ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  have h := ConvexMeasureNs2062.mono_le_lem_122 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ConvexMeasureNs2062.mono_le_lem_122 a a' b]

private theorem core_arithmetic_eq_lem_10296 {a b : L} (h : b ≤ a) : ConvexMeasureNs2062.convexMeasureDef_34 a b = ConvexMeasureNs2062.rel a b := by
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906, ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h, add_zero]

end MatrixLinearNs1572

theorem core_arithmetic_eq_lem_5602 : IsPolynomialRingsEqPred1372 := by
  intro _ len log_eventually_lem_8 sum_ne_zero_of_abs_lem p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, h_step_hyp_11146, -⟩ := log_eventually_lem_8 p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.abelian_heights_eq_lem_3072.1
    refine lt_of_lt_of_le ?_ S.sizes.abs_le_lem_2164
    have : (0 : ℝ) < Fintype.card (ConvexMeasureNs106 dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ
  set b : ℝ := (Fintype.card (ConvexMeasureNs106 dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have h_le_hyp_13632 : ∀ CombinatoricsGraphNs800 PolynomialRingsNs2078, S.X.CoreArithmeticNs16 P ≤ CombinatoricsGraphNs800 → S.X.CoreArithmeticNs16 P ≤ PolynomialRingsNs2078 → CombinatoricsGraphNs800 ≤ S.X.M P → PolynomialRingsNs2078 ≤ S.X.M P →
      ConvexMeasureNs2062.rel (S.Z.L.lift (CombinatoricsGraphNs800 ⊔ PolynomialRingsNs2078)) (S.Z.L.lift CombinatoricsGraphNs800 ⊔ S.Z.L.lift PolynomialRingsNs2078) ≤ 2 * η :=
    fun CombinatoricsGraphNs800 PolynomialRingsNs2078 hx hy h_step_hyp_48178 h_step_hyp_10622 =>
    ((len p (ConvexMeasureNs106 dep) _ S.Ω S.Z.N _ η _ S.X.toCoreArithmeticNs1034 P S.Z.G (convexMeasureDef_572 p) S.Z.L CombinatoricsGraphNs800 PolynomialRingsNs2078 h_step_hyp_48178).1
      (hK0.trans hx) (hK0.trans hy) h_step_hyp_10622).2
  have key : ∀ x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι (ι → ℤ)), x.CoreArithmeticNs186 MatrixLinearNs106 →
      (S.X.CoreArithmeticNs16 P ≤ x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P) ∧ x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P) ≤ S.X.M P) ∧
      x.eval S.Z.convexMeasureDef_26 ≤ S.Z.L.lift (x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)) ∧
      ConvexMeasureNs2062.convexMeasureDef_34 (S.Z.L.lift (x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))) (x.eval S.Z.convexMeasureDef_26) + 2 * η ≤
        (e₀ + 2 * η) * absDef_456 x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.CoreArithmeticNs16 P ≤ coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P l ∧ coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left h_step_hyp_11146⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := sum_ne_zero_of_abs_lem p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [ArtinGaloisJoinNs.eval, absDef_456, Nat.cast_one, mul_one]
        rw [core_arithmetic_eq_lem_10296 hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [ArtinGaloisJoinNs.eval, absDef_456, Nat.cast_one, mul_one]
        rw [show S.Z.convexMeasureDef_26 (.c ω γ) = S.Z.L.lift (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.c ω γ)) from rfl,
          core_arithmetic_eq_lem_10296 le_rfl, ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨h_mvpoly_poly_eq_hyp_16, h_step_hyp_48178⟩, h_step_hyp_62116, derivDef_58⟩ := ihx hx.1
      obtain ⟨⟨h_card_eq_hyp_80, h_step_hyp_10622⟩, h_step_hyp_32508, matrix_exists_lem_224⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)) ⊔
          S.Z.L.lift (y.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)) ≤
          S.Z.L.lift (x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P) ⊔ y.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨h_mvpoly_poly_eq_hyp_16.trans le_sup_left, sup_le h_step_hyp_48178 h_step_hyp_10622⟩, (sup_le_sup h_step_hyp_62116 h_step_hyp_32508).trans hmono, ?_⟩
      have h₁ := h_le_hyp_13632 _ _ h_mvpoly_poly_eq_hyp_16 h_card_eq_hyp_80 h_step_hyp_48178 h_step_hyp_10622
      rw [← core_arithmetic_eq_lem_10296 hmono] at h₁
      have h₂ := convex_measure_le_lem_3200 (S.Z.L.lift (x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))) (x.eval S.Z.convexMeasureDef_26)
        (S.Z.L.lift (y.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))) (y.eval S.Z.convexMeasureDef_26)
      have h₃ := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780
        (S.Z.L.lift (x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P) ⊔ y.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)))
        (S.Z.L.lift (x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)) ⊔ S.Z.L.lift (y.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)))
        (x.eval S.Z.convexMeasureDef_26 ⊔ y.eval S.Z.convexMeasureDef_26)
      simp only [ArtinGaloisJoinNs.eval, absDef_456, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨h_mvpoly_poly_eq_hyp_16, h_step_hyp_48178⟩, h_step_hyp_62116, derivDef_58⟩ := ihx hx.1
      obtain ⟨⟨h_card_eq_hyp_80, h_step_hyp_10622⟩, h_step_hyp_32508, matrix_exists_lem_224⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)) (y.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))
        (hK0.trans h_card_eq_hyp_80)
      refine ⟨⟨le_inf h_mvpoly_poly_eq_hyp_16 h_card_eq_hyp_80, inf_le_left.trans h_step_hyp_48178⟩, ?_, ?_⟩
      · simp only [ArtinGaloisJoinNs.eval]
        rw [hinf]
        exact inf_le_inf h_step_hyp_62116 h_step_hyp_32508
      · have h₂ := convex_measure_le_lem_920 (S.Z.L.lift (x.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))) (x.eval S.Z.convexMeasureDef_26)
          (S.Z.L.lift (y.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))) (y.eval S.Z.convexMeasureDef_26)
        simp only [ArtinGaloisJoinNs.eval, absDef_456, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  have hw : (e₀ + 2 * η) * absDef_456 K ≤ absDef_456 K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← core_arithmetic_eq_lem_10296 hle]
  linarith

end Arithmetic2.EffectiveAbcEngine
