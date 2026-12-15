module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ConvexMeasure.ConvexMeasureNs700Zmod394
public import Proofs.ArtinGalois.ArtinGaloisNs2014CardNe4
public import Proofs.ConvexMeasure.ConvexMeasureNs622CoreArithmeticExists
public import Proofs.CoreArithmetic.FieldDigitsZmodZmodLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {D : Type} [Fintype D] [DecidableEq D]

theorem zmod_iff_lem_8 {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : towerBound → convexMeasureDef_696 D (Ω * M)) :
    MatrixLinearNs1134 X ↔ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o j => (((X o j).val : ℕ) : ZMod Ω)) (fun o j => (((X o j).val / Ω : ℕ) : ZMod M))) := by
  have hb := CoreArithmeticDigitsNs2.bij_eq_lem_44 D Ω M (q := Ω * M) rfl
  constructor
  · intro hX
    exact CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 hX hb
  · intro h
    let e := Equiv.ofBijective _ hb
    have h2 := CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 h e.symm.bijective
    convert h2 using 1
    funext o
    exact (e.symm_apply_apply (X o)).symm

theorem CardStruct108 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : towerBound → convexMeasureDef_696 D q₁)
    (hX : MatrixLinearNs1134 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : towerBound → Θ) (f : convexMeasureDef_696 D q₁ → Θ → convexMeasureDef_696 D q₂),
      Indep X W ∧ MatrixLinearNs1134 (fun o => f (X o) (W o)) ∧
        card_abs_prod_le_lem (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, coeff_ne_zero_of_val_lem, f, hf⟩ := ConvexMeasureNs700.CardStruct118 (D := D) h
  obtain ⟨W, hW, hi⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem Θ hX.1
  have h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X W) := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, h_witt_ne_hyp⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem Unit h_le_hyp_4652.1
  have h3 := hf X W V (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨h_le_hyp_4652, hV, h_witt_ne_hyp.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h3.1, h3.2⟩

theorem CardStruct96 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : towerBound → convexMeasureDef_696 D q₂)
    (hX : MatrixLinearNs1134 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : towerBound → Θ) (f : convexMeasureDef_696 D q₂ → Θ → convexMeasureDef_696 D q₁),
      Indep X W ∧ MatrixLinearNs1134 (fun o => f (X o) (W o)) ∧
        card_abs_prod_le_lem (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, coeff_ne_zero_of_val_lem, f, hf⟩ := ConvexMeasureNs700.CardStruct142 (D := D) h
  obtain ⟨W, hW, hi⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem Θ hX.1
  have h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X W) := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, h_witt_ne_hyp⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem Unit h_le_hyp_4652.1
  have h3 := hf X W V (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨h_le_hyp_4652, hV, h_witt_ne_hyp.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h3.1, h3.2⟩

theorem CardStruct6 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : convexMeasureDef_696 D q₁ → Θ → convexMeasureDef_696 D q₂),
      ∀ (X : towerBound → convexMeasureDef_696 D q₁) (W : towerBound → Θ) {Γ : Type} [Fintype Γ] (V : towerBound → Γ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X W) V) →
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => f (X o) (W o)) V) ∧
          card_abs_prod_le_lem (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact ConvexMeasureNs700.CardStruct118 h

theorem CardStruct44 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : convexMeasureDef_696 D q₂ → Θ → convexMeasureDef_696 D q₁),
      ∀ (X : towerBound → convexMeasureDef_696 D q₂) (W : towerBound → Θ) {Γ : Type} [Fintype Γ] (V : towerBound → Γ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X W) V) →
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => f (X o) (W o)) V) ∧
          card_abs_prod_le_lem (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact ConvexMeasureNs700.CardStruct142 h

theorem artin_galois_prop_of_card_lem_82 {k M : ℕ} [NeZero k] [NeZero M] (E : towerBound → convexMeasureDef_696 D k) (MatrixLinearNs1188 : towerBound → convexMeasureDef_696 D M)
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E MatrixLinearNs1188)) :
    MatrixLinearNs1134 (fun o j => (((E o j).val + k * (MatrixLinearNs1188 o j).val : ℕ) : ZMod (k * M))) ∧
      ∀ o j, (((((E o j).val + k * (MatrixLinearNs1188 o j).val : ℕ) : ZMod (k * M)).val : ℕ) : ZMod k) = E o j := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hlt : ∀ (a : ZMod k) (b : ZMod M), a.val + k * b.val < k * M := by
    intro a b
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    calc a.val + k * b.val < k + k * b.val := by omega
      _ = k * (b.val + 1) := by ring
      _ ≤ k * M := Nat.mul_le_mul_left _ (by omega)
  have zmodDef_48 : ∀ (a : ZMod k) (b : ZMod M),
      (((a.val + k * b.val : ℕ) : ZMod (k * M))).val = a.val + k * b.val :=
    fun a b => ZMod.val_cast_of_lt (hlt a b)
  have hbij : Function.Bijective (fun p : convexMeasureDef_696 D k × convexMeasureDef_696 D M =>
      (fun j => (((p.1 j).val + k * (p.2 j).val : ℕ) : ZMod (k * M)) : convexMeasureDef_696 D (k * M))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p p' hpp => ?_, ?_⟩
    · have hj : ∀ j, (p.1 j).val + k * (p.2 j).val = (p'.1 j).val + k * (p'.2 j).val := by
        intro j
        have := congrArg ZMod.val (congrFun hpp j)
        simpa only [zmodDef_48] using this
      have h1 : ∀ j, (p.1 j).val = (p'.1 j).val := by
        intro j
        have := congrArg (· % k) (hj j)
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
        exact this
      have h2 : ∀ j, (p.2 j).val = (p'.2 j).val := by
        intro j
        have := congrArg (· / k) (hj j)
        simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
        exact this
      exact Prod.ext (funext fun j => ZMod.val_injective _ (h1 j))
        (funext fun j => ZMod.val_injective _ (h2 j))
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
  refine ⟨CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 h hbij, fun o j => ?_⟩
  rw [zmodDef_48, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem artin_galois_eq_lem_1820 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} (Z : ∀ i, towerBound → Γ i)
    (IsConvexMeasureExistsPred82 : ∀ i, Loc (Z i)) (Θ : Type) [Fintype Θ] [Nonempty Θ] :
    ∃ W : towerBound → Θ, MatrixLinearNs1134 W ∧ Indep (fun o i => Z i o) W := by
  obtain ⟨W, hW, hi⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem Θ (PlacedTensorLiouville.MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82)
  exact ⟨W, hW, hi.symm⟩

theorem core_arithmetic_exists_lem_1018 {Θ Γ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype Γ] [DecidableEq Γ] (W : towerBound → Θ)
    (hW : MatrixLinearNs1134 W) (h : Θ → Γ) (hH : MatrixLinearNs1134 (fun o => h (W o))) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (C : Θ → Ξ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => h (W o)) (fun o => C (W o))) ∧
      Function.Injective (fun θ => (h θ, C θ)) := by
  exact ConvexMeasureNs622.core_arithmetic_exists_lem_1018 W hW h hH

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L}

theorem card_ne_lem_4 {q : ℕ} [NeZero q] (X : towerBound → convexMeasureDef_696 w.D q) {Δ : Type} [Fintype Δ] (Z : towerBound → Δ)
    (hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Z)) (inf_place_fld_8 : Δ → 𝓞 L) {ArtinGaloisNs2372 : ℕ} (hB : ∀ δ, coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (inf_place_fld_8 δ) ≤ ArtinGaloisNs2372) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (w.zmodDef_188 1 X (inf_place_fld_8 ∘ Z)) Z) ∧
      card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 X (inf_place_fld_8 ∘ Z)) o ≠ w.artinGaloisDef_1058 1 X o + inf_place_fld_8 (Z o)) ≤ Fintype.card w.D * ArtinGaloisNs2372 / q := by
  exact ArtinGaloisNs2014.card_ne_lem_4 X Z hXZ inf_place_fld_8 hB

end ArtinDedekindLSeries.ArtinGaloisNs36
