module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs764ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

namespace ConvexMeasureNs1258

theorem convex_measure_prop_lem_214 {h_step_hyp_44734 h_step_hyp_59700 : Type} {Z : towerBound → h_step_hyp_44734} {Z' : towerBound → h_step_hyp_59700}
    (h : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω') {u : w.A.M.F} (hu : MatrixLinearNs370.ConvexMeasureConeNs2 Z u) : MatrixLinearNs370.ConvexMeasureConeNs2 Z' u := by
  intro g hg
  apply hu g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem convex_measure_eq_of_bij_lem_10 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : towerBound → Γ} {X : towerBound → Δ}
    (h : MatrixLinearNs1134 fun o => (A o, X o)) : MatrixLinearNs1134 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact MatrixLinearNs1134.comp h (convex_measure_eq_lem_4216 (Equiv.ofBijective _ hg))

theorem card_le_lem_1186 {Θ : Type} [Fintype Θ] {T : towerBound → Θ} (hT : MatrixLinearNs1134 T) (P : Θ → Prop)
    [DecidablePred P] {τ : ℝ} (h_step_hyp_15398 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Θ) : card_abs_prod_le_lem (fun o => P (T o)) ≤ τ := by
  classical
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hT P, ComplexAnalyticNs196.card_abs_prod_le_lem]
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact h_step_hyp_15398
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    convert h using 3
    ext x
    simp only [Finset.mem_filter]

theorem IsMvpolyPolyEqPred34 {h_step_hyp_44734 h_step_hyp_59700 : Type} {Z₁ : towerBound → h_step_hyp_44734} {Z₂ : towerBound → h_step_hyp_59700} (hi : MatrixLinearNs370.Indep Z₁ Z₂) {a p v : w.A.M.F}
    (ha : MatrixLinearNs370.ConvexMeasureConeNs2 Z₁ a) (hp : MatrixLinearNs370.ConvexMeasureConeNs2 Z₁ p) (core_arithmetic_eq_lem_15176 : MatrixLinearNs370.ConvexMeasureConeNs2 Z₂ v) (ha0 : a.integrable_integral_eq_of_tendsto_lem = 0) (hp0 : p.integrable_integral_eq_of_tendsto_lem = 0) :
    (a ⊞₂ v) ⊞₂ p = (a ⊞₂ p) ⊞₂ v := by
  have hap : (a ⊞₂ p).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, ha0, hp0, add_zero]
  have h := (convex_measure_eq_lem_7626 hi (convex_measure_mem_lem_406 w.A.prod ha0) (convex_measure_mem_lem_406 w.A.prod hp0)
    (convex_measure_mem_lem_406 w.A.prod hap) ha hp core_arithmetic_eq_lem_15176 (fun g _ => convex_measure_eq_zero_lem_972 g)).2.2
  rwa [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at h

end ConvexMeasureNs1258

variable {ConvexMeasureNs1494 Γ Γ' Δ : Type} [Fintype ConvexMeasureNs1494] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Nonempty ConvexMeasureNs1494]

open Classical in
theorem computable_abs_le_lem {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} (h_step_hyp_40870 : ∀ d, Function.Bijective fun b => act' b d)
    {j : ConvexMeasureNs1494 × Γ' → Γ} (hj : CoreArithmeticNs118 j) (ρ : ℝ≥0) {ξ : ConvexMeasureNs1988 w Γ} {val_fld_48 : ConvexMeasureNs1988 w Γ'} {y : ConvexMeasureNs1988 w Δ}
    {δ e e' S Λ τ : ℝ}
    (hn : MatrixLinearExpansionNs (convex_measure_prop_lem_130 ρ Prod.fst (tensorLiouvilleDef_10 j hj ξ)) (convex_measure_prop_lem_130 ρ Prod.fst (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 val_fld_48)) e)
    (hM : TensorLiouvilleNs16 ξ S Λ e') (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ConvexMeasureNs1494 × Γ' × Δ =>
        act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card ConvexMeasureNs1494 * Fintype.card Γ' * Fintype.card Δ))
    (h : Le act ξ y δ) : Le act' val_fld_48 y (δ + 2 * e + e' + Λ * artinGaloisDef_72 τ S) := by
  refine ⟨h_step_hyp_40870, fun B X hBX => ?_⟩
  obtain ⟨U, hT⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.convex_measure_eq_lem_214 (Θ := ConvexMeasureNs1494) (fun o => (B o, X o)) hBX
  have hT₂ : MatrixLinearNs1134 fun o => ((U o, B o), X o) := by
    let eq : (Γ' × Δ) × ConvexMeasureNs1494 ≃ (ConvexMeasureNs1494 × Γ') × Δ :=
      { toFun := fun p => ((p.2, p.1.1), p.1.2), invFun := fun q => ((q.1.2, q.2), q.1.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact MatrixLinearNs1134.comp hT (convex_measure_eq_lem_4216 eq)
  have hT₃ : MatrixLinearNs1134 fun o => (U o, B o, X o) := MatrixLinearNs1134.comp hT₂ (convex_measure_eq_lem_4216 (Equiv.prodAssoc _ _ _))
  have hT₄ : MatrixLinearNs1134 fun o => ((U o, act' (B o) (X o)), X o) := by
    have hg : Function.Bijective fun p : (ConvexMeasureNs1494 × Γ') × Δ => ((p.1.1, act' p.1.2 p.2), p.2) := by
      constructor
      · rintro ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, h1⟩, rfl⟩ := he
        rw [(h_step_hyp_40870 d).1 h1]
      · rintro ⟨⟨a, c⟩, d⟩
        obtain ⟨b, hb⟩ := (h_step_hyp_40870 d).2 c
        exact ⟨((a, b), d), by simp only at hb ⊢; rw [hb]⟩
    exact MatrixLinearNs1134.comp hT₂ (convex_measure_eq_lem_4216 (Equiv.ofBijective _ hg))
  obtain ⟨h_step_hyp_6948, hX, h_step_hyp_10346⟩ := convex_measure_iff_lem_102.1 hT₂
  obtain ⟨h_step_hyp_46536, -, h_step_hyp_402⟩ := convex_measure_iff_lem_102.1 hT₄
  obtain ⟨-, hU, hiV⟩ := convex_measure_iff_lem_102.1 hT
  obtain ⟨hB, -, -⟩ := convex_measure_iff_lem_102.1 hBX
  obtain ⟨-, hB₂, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_46536
  have hV₂ : MatrixLinearNs1134 fun o => (act' (B o) (X o), X o) := ConvexMeasureNs1258.convex_measure_eq_of_bij_lem_10 h_step_hyp_40870 hBX
  have hA : MatrixLinearNs1134 fun o => j (U o, B o) := MatrixLinearNs1134.comp h_step_hyp_6948 hj
  have hA₂ : MatrixLinearNs1134 fun o => j (U o, act' (B o) (X o)) := MatrixLinearNs1134.comp h_step_hyp_46536 hj
  have h_log_hyp_334 : MatrixLinearNs1134 fun o => (j (U o, B o), X o) :=
    convex_measure_iff_lem_102.2 ⟨hA, hX, h_step_hyp_10346.mono (fun _ _ h => congrArg j h) (fun _ _ h => h)⟩
  have hA₁ : MatrixLinearNs1134 fun o => act (j (U o, B o)) (X o) := (convex_measure_iff_lem_102.1 (ConvexMeasureNs1258.convex_measure_eq_of_bij_lem_10 h.1 h_log_hyp_334)).1
  have hδ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X)
      (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ≤ δ := h.2 _ X h_log_hyp_334
  have hpr : card_abs_prod_le_lem (fun o => act (j (U o, B o)) (X o) ≠ j (U o, act' (B o) (X o))) ≤ τ :=
    ConvexMeasureNs1258.card_le_lem_1186 hT₃
      (fun p : ConvexMeasureNs1494 × Γ' × Δ => act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)) h_step_hyp_15398
      (by rw [Fintype.card_prod, Fintype.card_prod]; push_cast; convert hτ using 1; ring)
  have absDef_164 : dist (ξ.Y fun o => act (j (U o, B o)) (X o)) (ξ.Y fun o => j (U o, act' (B o) (X o))) ≤
      e' + Λ * artinGaloisDef_72 τ S := hM _ _ hA₁ hA₂ τ h_step_hyp_15398 hτ₁ hpr
  have hn₁ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
      (val_fld_48.Y B ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) ≤ e := hn _ h_step_hyp_6948
  have hn₂ : dist (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
      (val_fld_48.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) ≤ e := hn _ h_step_hyp_46536
  have hF₁ : MatrixLinearNs370.ConvexMeasureConeNs2 (fun o => (U o, B o)) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) ∧
      (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U).integrable_integral_eq_of_tendsto_lem = 0 := by
    have hf := convex_measure_eq_lem_3496 ρ Prod.fst (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (ConvexMeasureNs1494 × Γ')) _ h_step_hyp_6948
    have hm := convex_measure_eq_zero_lem_760 ρ Prod.fst (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (ConvexMeasureNs1494 × Γ')) _ h_step_hyp_6948
    simp only [mvpoly_poly_eq_lem_20, convex_measure_eq_lem_2438] at hf hm
    exact ⟨hf, hm⟩
  have hF₂ : MatrixLinearNs370.ConvexMeasureConeNs2 (fun o => (U o, act' (B o) (X o))) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) := by
    have hf := convex_measure_eq_lem_3496 ρ Prod.fst (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (ConvexMeasureNs1494 × Γ')) _ h_step_hyp_46536
    simp only [mvpoly_poly_eq_lem_20, convex_measure_eq_lem_2438] at hf
    exact hf
  have h_step_hyp_61286 : MatrixLinearNs370.ConvexMeasureConeNs2 U (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) := fun g hg => by
    rw [smul_comm, convex_measure_eq_lem_6708 (W := w.A.toConvexMeasureNs210) (convex_measure_iff_lem_102.1 h_step_hyp_6948).1.1 g hg]
  have core_arithmetic_eq_lem_15176 := y.fix X hX
  have r₀ := ConvexMeasureNs1258.IsMvpolyPolyEqPred34 h_step_hyp_10346 (ConvexMeasureNs1258.convex_measure_prop_lem_214 (fun _ _ h => congrArg Prod.snd h) (val_fld_48.fix B hB))
    hF₁.1 core_arithmetic_eq_lem_15176 (val_fld_48.mean B hB) hF₁.2
  have r₁ := ConvexMeasureNs1258.IsMvpolyPolyEqPred34 h_step_hyp_10346 (ConvexMeasureNs1258.convex_measure_prop_lem_214 (fun _ _ h => congrArg j h) (ξ.fix _ hA))
    hF₁.1 core_arithmetic_eq_lem_15176 (ξ.mean _ hA) hF₁.2
  have r₂ := ConvexMeasureNs1258.IsMvpolyPolyEqPred34 h_step_hyp_402 (ConvexMeasureNs1258.convex_measure_prop_lem_214 (fun _ _ h => congrArg j h) (ξ.fix _ hA₂))
    hF₂ core_arithmetic_eq_lem_15176 (ξ.mean _ hA₂) hF₁.2
  have r₃ := ConvexMeasureNs1258.IsMvpolyPolyEqPred34 h_step_hyp_402
    (ConvexMeasureNs1258.convex_measure_prop_lem_214 (fun _ _ h => congrArg Prod.snd h) (val_fld_48.fix _ hB₂)) hF₂ core_arithmetic_eq_lem_15176 (val_fld_48.mean _ hB₂) hF₁.2
  have h_step_hyp_57770 := (ConvexMeasureNs1988.box val_fld_48 y).fix _ hBX
  have h_eq_hyp_252 := ConvexMeasureNs1258.convex_measure_prop_lem_214 (Z := fun o => (act' (B o) (X o), X o)) (Z' := fun o => (B o, X o))
    (fun _ _ h => by simp only [Prod.mk.injEq] at h ⊢; rw [h.1, h.2]; exact ⟨rfl, rfl⟩) ((ConvexMeasureNs1988.box val_fld_48 y).fix _ hV₂)
  have iso := convex_measure_eq_lem_4378 hBX.1 hU.1 hiV h_step_hyp_57770 h_eq_hyp_252 h_step_hyp_61286 ((ConvexMeasureNs1988.box val_fld_48 y).mean _ hBX)
    ((ConvexMeasureNs1988.box val_fld_48 y).mean _ hV₂) hF₁.2
  simp only [ConvexMeasureNs1988.box, ConvexMeasureNs1988.convexMeasureDef_108] at iso
  rw [← iso]
  have t₁ := convex_measure_eq_lem_7224 (val_fld_48.Y B ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) (y.Y X)
    (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) (y.Y X)
  have t₂ := convex_measure_eq_lem_7224 (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
    (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
  have t₃ := convex_measure_eq_lem_7224 (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
    (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
  have h_eq_hyp_7816 := convex_measure_eq_lem_7224 (ξ.Y (fun o => act (j (U o, B o)) (X o))) (y.Y X)
    (ξ.Y (fun o => j (U o, act' (B o) (X o)))) (y.Y X)
  have t₄ := convex_measure_eq_lem_7224 (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) (y.Y X)
    (val_fld_48.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) (y.Y X)
  rw [dist_self, add_zero] at t₁ t₂ t₃ h_eq_hyp_7816 t₄
  rw [dist_comm] at hn₁
  calc _ ≤ dist ((val_fld_48.Y B ⊞₂ y.Y X) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
          ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) +
        dist ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
          ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) +
        dist ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
          ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) +
        dist ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U)
          ((val_fld_48.Y (fun o => act' (B o) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle4 _ _ _ _) le_rfl)
    _ ≤ e + δ + (e' + Λ * artinGaloisDef_72 τ S) + e := by
        rw [← r₀, ← r₁] at t₁
        rw [← r₂, ← r₃] at t₄
        linarith
    _ = δ + 2 * e + e' + Λ * artinGaloisDef_72 τ S := by ring

end PolynomialRingsNs52

end ArtinDedekindLSeries
