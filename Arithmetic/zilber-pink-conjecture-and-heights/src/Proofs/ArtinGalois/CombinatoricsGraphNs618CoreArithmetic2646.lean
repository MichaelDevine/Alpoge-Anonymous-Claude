module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic60
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart3
public import Proofs.CombinatoricsGraph.ArtinGaloisNs3154SumExists126
public import Proofs.CoreArithmetic.ArtinGaloisNs3154CoreArithmetic388
public import Proofs.ConvexMeasure.FieldZmod366
public import Proofs.CombinatoricsGraph.FieldCombinatoricsGraphEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3132
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

theorem core_arithmetic_prop_lem_2646 {Γ Δ : Type} {Y : towerBound → Δ} {Z : towerBound → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    IsConvexMeasureEqPred184 Y Z := by
  intro ω ω' hz
  rw [h, h, hz]

theorem core_arithmetic_eq_lem_4472 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {X : towerBound → A} {Y : towerBound → B} {Z : towerBound → C}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Y) Z)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Z) Y) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    ((Equiv.prodAssoc A B C).trans
      ((Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C)).trans (Equiv.prodAssoc A C B).symm))

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3132

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field
open AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3154 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3132

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_10540 (hH : IsExpGaloisExistsPred L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.ConvexMeasureNs1540 N), (∀ α, K.SchemesCurvesNs40 (N α)) →
    ∀ CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α), MatrixLinearNs1134 (fun o α => CoreArithmeticNs428 α o) →
    ∀ {Δ : Type} (W : towerBound → Δ), Loc W →
      Indep (artinGaloisDef_854 p (CoreArithmeticNs428 α₀)) (fun o => (W o, fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o)) →
    ∃ L₀ : towerBound → convexMeasureDef_696 w.D (N α₀), MatrixLinearNs1134 L₀ ∧ artinGaloisDef_854 p L₀ = artinGaloisDef_854 p (CoreArithmeticNs428 α₀) ∧
      Indep L₀ (fun o => (W o, fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o)) ∧
      dist (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN (Function.update CoreArithmeticNs428 α₀ L₀))) (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) ≤
        6 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨cm, abs_eq_lem_1044⟩ := artin_galois_ne_lem_164 hH
  refine ⟨max cm 1, fun c hc cF w sc g val_fld_3224 σ p κ _ _ K α₀ N _ hN h_step_hyp_57970 CoreArithmeticNs428 h_le_hyp_1048 Δ W hW hE => ?_⟩
  have mv := abs_eq_lem_1044 c (le_trans (le_max_left _ _) hc) cF w sc g val_fld_3224 σ p κ K α₀
  have hY : 1 ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  obtain ⟨N₁, ρ, hsN, h_dvd_hyp_234, h_lt_hyp_108, h_norm_hyp_6, prop_fld_1538, h_step_hyp_11812, h_step_hyp_29566, h_step_hyp_25174, h_step_hyp_15502, h_step_hyp_19412, h_step_hyp_21168, h_step_hyp_16168, h_step_hyp_29532, h_step_hyp_40164, hls, h_step_hyp_36288⟩ :=
    card_le_lem_134 K (le_trans (le_max_right _ _) hc) (h_step_hyp_57970 α₀) hY
  haveI : NeZero N₁ := ⟨h_step_hyp_25174.1⟩
  haveI : NeZero ρ := ⟨h_step_hyp_15502.1⟩
  haveI : NeZero (N α₀ / K.Γ ^ 2) := ⟨h_step_hyp_19412.1⟩
  haveI : NeZero (N₁ / K.Γ ^ 2) := ⟨Nat.pos_iff_ne_zero.1 h_step_hyp_11812⟩
  haveI h_step_hyp_62912 : ∀ α, NeZero (Function.update N α₀ N₁ α) := core_arithmetic_prop_lem_410 N α₀ N₁
  have hS0 : ∀ α, K.IsLogCardNeZeroPred2 (N α) := fun α => K.artin_galois_eq_lem_3100 (h_step_hyp_57970 α)
  have hS1 : ∀ α, K.IsLogCardNeZeroPred2 (Function.update N α₀ N₁ α) := by
    intro α
    by_cases h : α = α₀
    · subst h; rw [Function.update_self]; exact h_step_hyp_25174
    · rw [Function.update_of_ne h]; exact hS0 α
  have hA1 : K.U.ConvexMeasureNs1540 (Function.update N α₀ N₁) := K.artin_galois_prop_lem_2710 hS1
  have hoff : ∀ α, α ≠ α₀ → N α = Function.update N α₀ N₁ α := fun α h => (Function.update_of_ne h _ _).symm
  have hsplit := convex_measure_eq_lem_2132 α₀ h_le_hyp_1048
  obtain ⟨h_step_hyp_10218, hOu, h_step_hyp_52242⟩ := convex_measure_iff_lem_102.1 hsplit
  obtain ⟨R₁, h_step_hyp_9382, h_step_hyp_18324⟩ := sum_eq_zero_of_submodule_card_lem (convexMeasureDef_696 w.D (N₁ / K.Γ ^ 2)) h_le_hyp_1048.1
  have h_step_hyp_16698 : Indep R₁ (mvpoly_poly_eq_lem_28 (CoreArithmeticNs428 α₀) (IsAbsNePred CoreArithmeticNs428 α₀)) :=
    h_step_hyp_18324.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (core_arithmetic_prop_lem_2646 (fun t => (t α₀, fun α : {α // α ≠ α₀} => t α))
      fun _ => rfl)
  have hasc := h_step_hyp_16698.convex_measure_eq_lem_18 h_step_hyp_52242
  have h_step_hyp_46804 : Indep (CoreArithmeticNs428 α₀) R₁ :=
    (h_step_hyp_16698.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)).symm
  have h_step_hyp_13156 : Indep (mvpoly_poly_eq_lem_28 (CoreArithmeticNs428 α₀) R₁) (IsAbsNePred CoreArithmeticNs428 α₀) :=
    hasc.1.mono (core_arithmetic_prop_lem_2646 (fun t => (t.2, t.1)) fun _ => rfl) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  set X₁ : towerBound → convexMeasureDef_696 w.D N₁ := fun ω => zmodDef_366 (K.Γ ^ 2) (N₁ := N₁) (CoreArithmeticNs428 α₀ ω) (R₁ ω) with hX₁
  set CoreArithmeticNs1934 : towerBound → convexMeasureDef_696 w.D (N α₀ / K.Γ ^ 2) := fun ω => IsZmodLtPred10 (K.Γ ^ 2) (N₁ := N₁) (CoreArithmeticNs428 α₀ ω) (R₁ ω) with h_step_hyp_32580
  obtain ⟨h_step_hyp_35808, h_step_hyp_51830⟩ := convex_measure_eq_lem_2756 hsN h_dvd_hyp_234 h_step_hyp_10218 h_step_hyp_9382 h_step_hyp_46804 h_step_hyp_13156
  set T1 := IsCoreArithmeticPropPred42 CoreArithmeticNs428 α₀ X₁ with val_fld_5822
  have h_step_hyp_59302 : MatrixLinearNs1134 fun o => ((fun α => T1 α o), CoreArithmeticNs1934 o) :=
    core_arithmetic_prop_lem_158 CoreArithmeticNs428 α₀ (convex_measure_iff_lem_102.2 ⟨h_step_hyp_35808, hOu, h_step_hyp_51830⟩)
  have h_step_hyp_55250 : p.1.ι (σ • (((K.Γ ^ 2 : ℕ) : 𝓞 L))) = 0 := by
    obtain ⟨k, hk⟩ := K.prop_fld_772
    have schemes_curves_mem_lem_272 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have h0 : p.1.ι (((p.1.P : ℕ) : 𝓞 L)) = 0 := RingHom.mem_ker.1 (prime_mem_lem_20 p.1.ι)
    have hP0 : (p.1.P : ℕ) ≠ 0 := p.1.P.2.ne_zero
    rw [K.frob, hk]
    simp only [artinGaloisDef_310]
    rw [← pow_mul, Nat.cast_pow, map_pow, h0]
    simp [schemes_curves_mem_lem_272, hP0]
  have h_ne_hyp_448 : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (CoreArithmeticNs428 α₀) o ≠ w.artinGaloisDef_1058 1 (T1 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 1 CoreArithmeticNs1934 o) ≤
      sc.τ / 4 := by
    have e := core_arithmetic_eq_lem_15272 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) CoreArithmeticNs428 α₀ X₁
    have hp := card_ne_lem_24 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) hsN h_dvd_hyp_234 h_step_hyp_10218 h_step_hyp_9382 h_step_hyp_46804
    refine le_trans (le_of_eq ?_) (hp.trans h_step_hyp_29532)
    congr 1
    funext o
    rw [show w.artinGaloisDef_1058 1 (T1 α₀) o = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X₁ o) from congrFun e o]
  have dA := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff T1 CoreArithmeticNs428
    (fun α h => (core_arithmetic_prop_lem_3164 CoreArithmeticNs428 α₀ X₁ h).symm) (N α₀ / K.Γ ^ 2) CoreArithmeticNs1934 h_step_hyp_19412 (by rw [Function.update_self]; exact h_step_hyp_21168)
    h_step_hyp_59302 h_le_hyp_1048 _ h_step_hyp_55250 hls h_ne_hyp_448
  obtain ⟨π, h_mem_hyp_518, h_step_hyp_19106, h_step_hyp_60918⟩ := matrix_linear_exists_lem_444 w.toConvexMeasureReductionNs w.val_fld_6436.short w.val_fld_6436.val_fld_5288 w.val_fld_6436.val_fld_1710 p
    (by simpa [artinGaloisDef_310] using K.val_fld_6314)
  have hπ' : Ideal.span {π, ((K.Γ ^ 2 : ℕ) : 𝓞 L)} = RingHom.ker p.1.ι := by
    obtain ⟨k, hk⟩ := K.prop_fld_772
    have schemes_curves_mem_lem_272 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have := h_step_hyp_60918 (k * 2) (by omega)
    rw [hk, ← pow_mul, Nat.cast_pow]
    exact this
  have h_step_hyp_28154 : Loc (mvpoly_poly_eq_lem_28 W (mvpoly_poly_eq_lem_28 (fun o α => CoreArithmeticNs428 α o) R₁)) := hW.mvpoly_poly_eq_lem_28 (h_le_hyp_1048.1.mvpoly_poly_eq_lem_28 h_step_hyp_9382.1)
  obtain ⟨CoreArithmeticNs1006, h_step_hyp_15572, h_step_hyp_52414⟩ := sum_eq_zero_of_submodule_card_lem (convexMeasureDef_696 w.D ρ × convexMeasureDef_696 w.D (N α₀ / K.Γ ^ 2)) h_step_hyp_28154
  set R : towerBound → convexMeasureDef_696 w.D ρ := fun ω => (CoreArithmeticNs1006 ω).1 with hR
  set Z' : towerBound → convexMeasureDef_696 w.D (N α₀ / K.Γ ^ 2) := fun ω => (CoreArithmeticNs1006 ω).2 with hZ'
  have h_step_hyp_21552 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 R Z') := h_step_hyp_15572
  obtain ⟨h_step_hyp_18228, h_step_hyp_35998, h_step_hyp_44420⟩ := convex_measure_iff_lem_102.1 h_step_hyp_21552
  have h_step_hyp_1942 : Indep R (mvpoly_poly_eq_lem_28 W (mvpoly_poly_eq_lem_28 (fun o α => CoreArithmeticNs428 α o) R₁)) :=
    h_step_hyp_52414.mono (core_arithmetic_prop_lem_2646 (fun t => t.1) fun _ => rfl) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have h_step_hyp_9628 : Indep (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 W (mvpoly_poly_eq_lem_28 (fun o α => CoreArithmeticNs428 α o) R₁)) R) Z' :=
    ((show Indep (mvpoly_poly_eq_lem_28 W (mvpoly_poly_eq_lem_28 (fun o α => CoreArithmeticNs428 α o) R₁)) (mvpoly_poly_eq_lem_28 R Z') from h_step_hyp_52414.symm).convex_measure_eq_lem_18 h_step_hyp_44420).1
  set X₂ : towerBound → convexMeasureDef_696 w.D N₁ := fun ω => coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X₁ ω) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (R ω)) with hX₂
  have h_step_hyp_20730 : Indep X₁ (IsAbsNePred CoreArithmeticNs428 α₀) := h_step_hyp_51830.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have h_step_hyp_42156 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X₁ (IsAbsNePred CoreArithmeticNs428 α₀)) := convex_measure_iff_lem_102.2 ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_35808, hOu, h_step_hyp_20730⟩
  have hQR : Indep (mvpoly_poly_eq_lem_28 X₁ (IsAbsNePred CoreArithmeticNs428 α₀)) R :=
    (h_step_hyp_1942.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
      (core_arithmetic_prop_lem_2646 (fun b => (zmodDef_366 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2,
        fun α : {α // α ≠ α₀} => b.2.1 α)) fun _ => rfl)).symm
  have h_step_hyp_53184 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X₂ (IsAbsNePred CoreArithmeticNs428 α₀)) :=
    (Indep.wittSubspaceDef_454 h_step_hyp_42156 hQR fun r => Equiv.prodCongr
      (Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₁ (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) r))) (Equiv.refl _)).1
  have h_step_hyp_41190 : MatrixLinearNs1134 fun o => ((fun α => T1 α o), R o) :=
    core_arithmetic_prop_lem_158 CoreArithmeticNs428 α₀ (core_arithmetic_eq_lem_4472 (convex_measure_iff_lem_102.2 ⟨h_step_hyp_42156, h_step_hyp_18228, hQR⟩))
  set MatrixLinearNs352 := IsCoreArithmeticPropPred42 CoreArithmeticNs428 α₀ X₂ with val_fld_6406
  have h_step_hyp_32286 : MatrixLinearNs1134 fun o α => MatrixLinearNs352 α o := core_arithmetic_prop_lem_1386 CoreArithmeticNs428 α₀ h_step_hyp_53184
  have h_step_hyp_60638 : p.1.ι (σ • π) = 0 := by
    rw [K.frob, RingHom.mem_ker.1 h_mem_hyp_518]
    exact zero_pow p.1.P.2.ne_zero
  have h_log_hyp_160 : Real.log (1 + NumberField.house (π : L)) ≤ sc.T ^ 2 := by
    refine le_trans (Real.log_le_log (by linarith [NumberField.house_nonneg (π : L)]) ?_) h_step_hyp_36288
    have : NumberField.house (π : L) ≤ w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ) := by simpa [artinGaloisDef_310] using h_step_hyp_19106
    linarith
  have prop_fld_2202 : 0 ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have hB : ∀ ω j, |(((w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (R ω)) j : ℤ) : ℝ)| ≤
      w.artinGaloisDef_1328 * ((w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ)) * (w.artinGaloisDef_1328 * Fintype.card w.D * ρ)) := by
    intro ω j
    have h1 := (w.val_fld_6436.house 1 (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (R ω))).1 j
    have h2 : NumberField.house (((π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (R ω) : 𝓞 L)) : L) ≤
        NumberField.house (π : L) * NumberField.house ((core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (R ω) : 𝓞 L) : L) := by
      push_cast
      exact NumberField.house_mul_le _ _
    have h3 := CombinatoricsGraphNs232.card_le_lem_210 w 1 (R ω)
    have h_ideal_norm_ideal_eq_hyp_4 : NumberField.house (π : L) ≤ w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ) := by simpa [artinGaloisDef_310] using h_step_hyp_19106
    have h4 : NumberField.house (π : L) * NumberField.house ((core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (R ω) : 𝓞 L) : L) ≤
        (w.artinGaloisDef_1328 * (artinGaloisDef_310 p : ℕ)) * (w.artinGaloisDef_1328 * Fintype.card w.D * ρ) :=
      mul_le_mul h_ideal_norm_ideal_eq_hyp_4 h3 (NumberField.house_nonneg _) (by positivity)
    calc _ ≤ w.artinGaloisDef_1328 * NumberField.house (((π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (R ω) : 𝓞 L)) : L) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h4) prop_fld_2202
  have h_step_hyp_54636 : Indep X₁ fun ω => π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (R ω) :=
    h_step_hyp_1942.symm.mono (core_arithmetic_prop_lem_2646 (fun b => zmodDef_366 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2) fun _ => rfl)
      (core_arithmetic_prop_lem_2646 (fun r => π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) r) fun _ => rfl)
  have h_step_hyp_41594 : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (MatrixLinearNs352 α₀) o ≠ w.artinGaloisDef_1058 1 (T1 α₀) o + π * w.artinGaloisDef_1058 1 R o) ≤ sc.τ / 4 := by
    have e1 := core_arithmetic_eq_lem_15272 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) CoreArithmeticNs428 α₀ X₁
    have e2 := core_arithmetic_eq_lem_15272 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) CoreArithmeticNs428 α₀ X₂
    have hp := ArtinGaloisNs3154.card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_35808) h_step_hyp_54636 hB
    refine le_trans (le_of_eq ?_) (hp.trans h_step_hyp_40164)
    congr 1
    funext o
    rw [show w.artinGaloisDef_1058 1 (T1 α₀) o = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X₁ o) from congrFun e1 o,
      show w.artinGaloisDef_1058 1 (MatrixLinearNs352 α₀) o = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X₂ o) from congrFun e2 o]
  have h_le_hyp_2858 := mv (Function.update N α₀ N₁) (Function.update N α₀ N₁) hA1 hA1 hS1 hS1 (fun α _ => rfl) T1 MatrixLinearNs352
    (fun α h => (core_arithmetic_prop_lem_3164 CoreArithmeticNs428 α₀ X₂ h).trans (core_arithmetic_prop_lem_3164 CoreArithmeticNs428 α₀ X₁ h).symm) ρ R h_step_hyp_15502
    (by rw [Function.update_self]; exact h_step_hyp_16168) h_step_hyp_41190 h_step_hyp_32286 π h_step_hyp_60638 h_log_hyp_160 h_step_hyp_41594
  have hNM : N α₀ = K.Γ ^ 2 * (N α₀ / K.Γ ^ 2) := (Nat.mul_div_cancel' hsN).symm
  have hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) = (((CoreArithmeticNs428 α₀ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) :=
    fun ω j => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (convex_measure_eq_lem_5228 hsN h_dvd_hyp_234 _ _ j)
  set L₀ : towerBound → convexMeasureDef_696 w.D (N α₀) := fun ω => combinatoricsGraphDef_448 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) π (K.Γ ^ 2) (N α₀) (X₁ ω) (R ω) (Z' ω) with h_lt_hyp_1648
  have hi : Indep (fun ω => (R ω, Z' ω))
      (fun ω => ((W ω, fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α ω), CoreArithmeticNs428 α₀ ω, X₁ ω)) :=
    h_step_hyp_52414.mono (core_arithmetic_prop_lem_2646 (fun t => (t.1, t.2)) fun _ => rfl)
      (core_arithmetic_prop_lem_2646 (fun b => ((b.1, fun α : {α // α ≠ α₀} => b.2.1 α), b.2.1 α₀,
        zmodDef_366 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2)) fun _ => rfl)
  obtain ⟨h_step_hyp_34388, h_step_hyp_7578⟩ := combinatorics_graph_prop_of_ideal_zmod_lem p.1.ι (w.matrix_linear_eq_of_mvpoly_poly_lem 1) hπ' hNM h_dvd_hyp_234 h_lt_hyp_108 h_step_hyp_10218 hX h_step_hyp_21552 hE.2.1 hi hE
  have h_step_hyp_58790 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L₀ (IsAbsNePred CoreArithmeticNs428 α₀)) :=
    convex_measure_iff_lem_102.2 ⟨h_step_hyp_34388, hOu, h_step_hyp_7578.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.inj_eq_lem_156 W _)⟩
  have h_lt_hyp_20 := matrix_linear_eq_lem_8256 CoreArithmeticNs428 α₀ h_step_hyp_58790
  have h_step_hyp_14760 : Indep (mvpoly_poly_eq_lem_28 X₂ (IsAbsNePred CoreArithmeticNs428 α₀)) Z' :=
    h_step_hyp_9628.mono (core_arithmetic_prop_lem_2646 (fun v => (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_366 (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2)
      (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v.2), fun α : {α // α ≠ α₀} => v.1.2.1 α)) fun _ => rfl) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have h_step_hyp_58536 : MatrixLinearNs1134 fun o => ((fun α => MatrixLinearNs352 α o), Z' o) :=
    core_arithmetic_prop_lem_158 CoreArithmeticNs428 α₀ (core_arithmetic_eq_lem_4472 (convex_measure_iff_lem_102.2 ⟨h_step_hyp_53184, h_step_hyp_35998, h_step_hyp_14760⟩))
  have h_step_hyp_7348 : Indep Z' fun ω => (X₁ ω, R ω) :=
    (h_step_hyp_9628.mono (core_arithmetic_prop_lem_2646 (fun v => (zmodDef_366 (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2, v.2)) fun _ => rfl)
      (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)).symm
  have h_sum_ne_hyp_2 : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (Function.update CoreArithmeticNs428 α₀ L₀ α₀) o ≠
      w.artinGaloisDef_1058 1 (MatrixLinearNs352 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 1 Z' o) ≤ sc.τ / 4 := by
    have e2 := core_arithmetic_eq_lem_15272 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) CoreArithmeticNs428 α₀ X₂
    have hp := card_ne_lem_14 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) π hNM h_dvd_hyp_234 h_step_hyp_35998 h_step_hyp_7348
    refine le_trans (le_of_eq ?_) (hp.trans h_step_hyp_29532)
    congr 1
    funext o
    rw [Function.update_self, show w.artinGaloisDef_1058 1 (MatrixLinearNs352 α₀) o = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X₂ o) from congrFun e2 o]
  have discrDef_14 := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff MatrixLinearNs352 (Function.update CoreArithmeticNs428 α₀ L₀)
    (fun α h => by rw [Function.update_of_ne h]; exact (core_arithmetic_prop_lem_3164 CoreArithmeticNs428 α₀ X₂ h).symm) (N α₀ / K.Γ ^ 2) Z' h_step_hyp_19412
    (by rw [Function.update_self]; exact h_step_hyp_21168) h_step_hyp_58536 h_lt_hyp_20 _ h_step_hyp_55250 hls h_sum_ne_hyp_2
  refine ⟨L₀, h_step_hyp_34388, ?_, h_step_hyp_7578, ?_⟩
  · funext o
    exact combinatorics_graph_eq_of_ideal_zmod_lem p.1.ι (w.matrix_linear_eq_of_mvpoly_poly_lem 1) hπ' hNM h_dvd_hyp_234 (hX o) (R o) (Z' o)
  · have t1 := dist_triangle (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN (Function.update CoreArithmeticNs428 α₀ L₀)))
      (w.primeDef_126 p (K.U.artinGaloisDef_1594 (Function.update N α₀ N₁) hA1 MatrixLinearNs352)) (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428))
    have t2 := dist_triangle (w.primeDef_126 p (K.U.artinGaloisDef_1594 (Function.update N α₀ N₁) hA1 MatrixLinearNs352))
      (w.primeDef_126 p (K.U.artinGaloisDef_1594 (Function.update N α₀ N₁) hA1 T1)) (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428))
    rw [dist_comm] at dA
    linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
