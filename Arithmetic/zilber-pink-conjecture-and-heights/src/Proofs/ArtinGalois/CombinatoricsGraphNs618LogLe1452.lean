module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe1548
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart5
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart3
public import Proofs.CoreArithmetic.ArtinGaloisNs3154CoreArithmetic388

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs782

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

theorem log_le_lem_1452 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have val_fld_2864 : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos val_fld_2864
  push_cast at h2
  nlinarith

theorem convex_measure_eq_lem_5874 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {Z : towerBound → (A × B) × C} (h : MatrixLinearNs1134 Z) :
    MatrixLinearNs1134 (fun o => ((Z o).2, (Z o).1.1, (Z o).1.2)) := by
  let e : (A × B) × C ≃ C × A × B :=
    { toFun := fun s => (s.2, s.1.1, s.1.2)
      invFun := fun s => ((s.2.1, s.2.2), s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e

theorem convex_measure_eq_lem_4406 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [AddGroup A] {Z : towerBound → (A × B) × C}
    (h : MatrixLinearNs1134 Z) (f : B → A) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) := by
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun s => ((s.1.1 + f s.1.2, s.2), s.1.2)
      invFun := fun s => ((s.1.1 - f s.2, s.2), s.1.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) (fun o => (Z o).1.2)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h2

variable {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

def injDef_122 (pos : κ → ν) (α₀ : κ) (y : ν) : Option (Option {α // α ≠ α₀}) → ν :=
  fun β => β.elim y fun β' => β'.elim (pos α₀) fun α => pos α.1

theorem inj_prop_lem_146 {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ} {y : ν} (hy : y ∉ Set.range pos) :
    Function.Injective (injDef_122 pos α₀ y) := by
  intro β β' h
  rcases β with _ | _ | a <;> rcases β' with _ | _ | b <;> (try simp only [injDef_122, Option.elim] at h)
  all_goals first
    | rfl
    | exact absurd (Set.mem_range.mpr ⟨_, h.symm⟩) hy
    | exact absurd (Set.mem_range.mpr ⟨_, h⟩) hy
    | exact absurd (hpos h) (Ne.symm b.2)
    | exact absurd (hpos h) a.2
    | exact congrArg (fun z => some (some z)) (Subtype.ext (hpos h))

theorem artin_galois_eq_lem_598 (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, towerBound → convexMeasureDef_696 D (AlgebraicNumbers γ)) (h : MatrixLinearNs1134 (fun o γ => X γ o)) :
    MatrixLinearNs1134 (fun o => ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} => X (pos α.1) o)) := by
  have h1 := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs2178.artin_galois_eq_of_inj_lem_6 AlgebraicNumbers (injDef_122 pos α₀ y) (inj_prop_lem_146 hpos hy) X h
  let e : (∀ β, convexMeasureDef_696 D (AlgebraicNumbers (injDef_122 pos α₀ y β))) ≃
      ((convexMeasureDef_696 D (AlgebraicNumbers (pos α₀)) × convexMeasureDef_696 D (AlgebraicNumbers y)) × ∀ α : {α // α ≠ α₀}, convexMeasureDef_696 D (AlgebraicNumbers (pos α.1))) :=
    { toFun := fun t => ((t (some none), t none), fun α => t (some (some α)))
      invFun := fun s β => match β with
        | none => s.1.2
        | some none => s.1.1
        | some (some α) => s.2 α
      left_inv := fun t => by funext β; rcases β with _ | _ | a <;> rfl
      right_inv := fun _ => rfl }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h1 e

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs782

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs172.artin_galois_le_lem_130 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'),
    ∀ (h_step_hyp_50238 : L ≃ₐ[ℚ] L) (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238) (q : ℕ), 2 * IsArtinGaloisEqPred842 sc g ≤ q →
      (w.res p).CoreArithmeticNs28 AbelianHeightsNs314.E.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ AbelianHeightsNs314.E.witt_subspace_eq_lem_2268 (6 * AbelianHeightsNs314.E.artinGaloisDef_346 * √sc.T) := by
  obtain ⟨c₂, hc₂⟩ := artin_galois_le_lem_3724 hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF _ w sc g val_fld_3224 σ p κ h_step_hyp_41016 val_fld_2694 K ν h_step_hyp_9640 h_step_hyp_14764 AlgebraicNumbers mvpolyPolyLogDef_4 a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I h_step_hyp_50238 AbelianHeightsNs314 q hq
  have hx0 : pos α₀ = x := I.val_fld_2528
  subst hx0
  have h_le_hyp_13692 : 100 ≤ sc.T := by
    rw [K.T_eq]
    have h := K.prop_fld_1224
    calc (100 : ℝ) ≤ val_fld_3224 := h
      _ ≤ val_fld_3224 ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
  have val_fld_2864 : 0 < sc.T := by linarith
  have hC : 1 < Fintype.card AbelianHeightsNs314.C := by
    have coeff_ne_zero_of_val_lem : RingHom.ker p.1.ι ≠ ⊤ := RingHom.ker_ne_top _
    haveI : Nontrivial (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr coeff_ne_zero_of_val_lem
    have hpos : 0 < Fintype.card AbelianHeightsNs314.C := Fintype.card_pos_iff.mpr ⟨AbelianHeightsNs314.D.c₀⟩
    have h1 := AbelianHeightsNs314.D.card_eq
    haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker p.1.ι)
    omega
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card hC AbelianHeightsNs314.D.c₀
  have hu : p.1.ι (AbelianHeightsNs314.D.ul w₀) ≠ 0 := by
    intro h0
    have hτ : AbelianHeightsNs314.E.MatrixLinearNs2022.τ = σ := AbelianHeightsNs314.hE.1
    have key : p.1.ι (AbelianHeightsNs314.E.MatrixLinearNs2022.τ • AbelianHeightsNs314.E.ul w₀) = p.1.ι (AbelianHeightsNs314.E.MatrixLinearNs2022.τ • AbelianHeightsNs314.E.ul AbelianHeightsNs314.E.c₀) := by
      rw [hτ, K.frob, K.frob, AbelianHeightsNs314.E.val_fld_3358, AbelianHeightsNs314.val_fld_4746, h0, map_zero]
    have := AbelianHeightsNs314.E.inj key
    rw [AbelianHeightsNs314.val_fld_5774] at this
    exact hw₀ this
  have hh : Real.log (1 + NumberField.house ((AbelianHeightsNs314.D.ul w₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    ArtinGaloisNs782.log_le_lem_1452 h_le_hyp_13692 (NumberField.house_nonneg _) (AbelianHeightsNs314.D.inf_place_exp_le_lem_6 w₀)
  have hDX : AbelianHeightsNs314.D.MatrixLinearNs2022.X = X (pos α₀) := AbelianHeightsNs314.hD.2.2.1
  have h_step_hyp_3816 : AbelianHeightsNs314.D.MatrixLinearNs2022.U (.inr ()) = X y := AbelianHeightsNs314.hD.2.2.2.2.2.1
  have h_step_hyp_42726 : AbelianHeightsNs314.E.MatrixLinearNs2022.X = X (pos α₀) := AbelianHeightsNs314.hE.2.2.1
  have hT := ArtinGaloisNs782.artin_galois_eq_lem_598 AlgebraicNumbers I.matrix_linear_eq_lem_8496 (α₀ := α₀) I.val_fld_2062 X I.deriv_norm_eventually_lem
  have h_lt_hyp_20 : MatrixLinearNs1134 (fun o => ((fun α : {α // α ≠ α₀} => Function.update X (pos α₀) (AbelianHeightsNs314.D.zmodDef_102 w₀) (pos α.1) o),
      AbelianHeightsNs314.D.MatrixLinearNs2022.X o, AbelianHeightsNs314.D.Y o)) := by
    have h := ArtinGaloisNs782.convex_measure_eq_lem_5874 hT
    have e1 : ∀ α : {α // α ≠ α₀}, Function.update X (pos α₀) (AbelianHeightsNs314.D.zmodDef_102 w₀) (pos α.1) = X (pos α.1) :=
      fun α => Function.update_of_ne (I.matrix_linear_eq_lem_8496.ne α.2) _ _
    simp only [e1, ArtinGaloisNs750.Y, hDX, h_step_hyp_3816]
    exact h
  have h_step_hyp_57576 : MatrixLinearNs1134 (fun t α => Function.update X (pos α₀) (AbelianHeightsNs314.D.zmodDef_102 w₀) (pos α) t) := by
    have hb := ArtinGaloisNs782.convex_measure_eq_lem_4406 hT
      (fun b => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (AlgebraicNumbers (pos α₀)) (AbelianHeightsNs314.D.ul w₀ * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) b))
    have h_step_hyp_14060 : AbelianHeightsNs314.D.zmodDef_102 w₀ = fun o => X (pos α₀) o + zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (AlgebraicNumbers (pos α₀)) (AbelianHeightsNs314.D.ul w₀ * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X y o)) := by
      funext o
      simp only [ArtinGaloisNs750.zmodDef_102, ArtinGaloisNs750.Y, hDX, h_step_hyp_3816]
      rfl
    have hb' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (AbelianHeightsNs314.D.zmodDef_102 w₀) (ArtinGaloisNs3154.IsAbsNePred (fun α => X (pos α)) α₀)) := by
      rw [h_step_hyp_14060]; exact hb
    have h2 := ArtinGaloisNs3154.matrix_linear_eq_lem_8256 (fun α => X (pos α)) α₀ hb'
    have h_eq_hyp_9734 := Function.update_comp_eq_of_injective' X I.matrix_linear_eq_lem_8496 α₀ (AbelianHeightsNs314.D.zmodDef_102 w₀)
    have he : (fun t α => Function.update X (pos α₀) (AbelianHeightsNs314.D.zmodDef_102 w₀) (pos α) t) =
        fun t α => Function.update (fun i => X (pos i)) α₀ (AbelianHeightsNs314.D.zmodDef_102 w₀) α t := by
      funext t α; exact congrFun (congrFun h_eq_hyp_9734 α) t
    rw [he]; exact h2
  have hus : AbelianHeightsNs314.core_arithmetic_le_lem_22 w₀ = K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 fun α => I.ok.2 (pos α))
      (fun α => Function.update X (pos α₀) (AbelianHeightsNs314.D.zmodDef_102 w₀) (pos α)) := AbelianHeightsNs314.prop_fld_98 _ h_step_hyp_57576
  have hfo := hc₂ c ((le_max_left _ _).trans hc) cF w sc g val_fld_3224 σ p κ K α₀ (fun α => AlgebraicNumbers (pos α))
    (K.artin_galois_prop_lem_2710 fun α => I.ok.2 (pos α)) I.prop_fld_2228 (fun α => Function.update X (pos α₀) (AbelianHeightsNs314.D.zmodDef_102 w₀) (pos α))
    (AlgebraicNumbers y) AbelianHeightsNs314.D.MatrixLinearNs2022.X AbelianHeightsNs314.D.Y I.val_fld_4378 (by exact_mod_cast I.ratio) h_lt_hyp_20 (AbelianHeightsNs314.D.ul w₀) hu hh
    (by show Function.update X (pos α₀) (AbelianHeightsNs314.D.zmodDef_102 w₀) (pos α₀) = _; rw [Function.update_self]; rfl)
  have hθ : tensorLiouvilleDef_126 (w.primeDef_126 p (AbelianHeightsNs314.core_arithmetic_le_lem_22 w₀)) (AbelianHeightsNs314.E.CoreArithmeticNs2796 AbelianHeightsNs314.E.MatrixLinearNs2022.X) ≤ 6 * AbelianHeightsNs314.E.artinGaloisDef_346 * √sc.T := by
    rw [hus, h_step_hyp_42726, ← hDX]
    exact hfo
  have hθ₀ : 0 ≤ 6 * AbelianHeightsNs314.E.artinGaloisDef_346 * √sc.T := by
    have h_eq_hyp_32 := zpow_nonneg val_fld_2864.le (-9 : ℤ)
    unfold ArtinGaloisNs750.artinGaloisDef_346
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h_eq_hyp_32)) (Real.sqrt_nonneg _)
  obtain ⟨V₀, h_step_hyp_53970, hpr, hxn⟩ := AbelianHeightsNs314.artin_galois_eq_lem_4814 w₀
  have h_not_hyp_156 : card_abs_prod_le_lem (fun o => V₀ o ≠ AbelianHeightsNs314.E.MatrixLinearNs2022.V none o + AbelianHeightsNs314.E.ul w₀ * AbelianHeightsNs314.E.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4 := by
    rw [AbelianHeightsNs314.val_fld_4746]; exact hpr
  exact AbelianHeightsNs314.E.artin_galois_le_lem_1566 w₀ V₀ h_step_hyp_53970 h_not_hyp_156 (AbelianHeightsNs314.core_arithmetic_le_lem_22 w₀) hxn _ hθ₀ hθ q hq

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
