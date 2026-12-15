module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ConvexMeasureNs700
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {D : Type} [Fintype D] [DecidableEq D]

def zmodDef_394 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) : ZMod q₁ × ZMod q₂ ≃ ZMod q₂ × ZMod q₁ where
  toFun p := if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1)
  invFun p := if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1)
  left_inv := by
    rintro ⟨a, u⟩
    by_cases hu : u.val < q₁
    · have ha : ((a.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)]; exact a.val_lt
      simp only [hu, if_true]
      rw [if_pos ha]
      refine Prod.ext ?_ ?_
      · show (((a.val : ZMod q₂)).val : ZMod q₁) = a
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h), ZMod.natCast_zmod_val]
      · show (((u.val : ZMod q₁)).val : ZMod q₂) = u
        rw [ZMod.val_cast_of_lt hu, ZMod.natCast_zmod_val]
    · simp only [hu, if_false]
  right_inv := by
    rintro ⟨c, b⟩
    by_cases hc : c.val < q₁
    · have hb : ((b.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h)]; exact b.val_lt
      simp only [hc, if_true]
      rw [if_pos hb]
      refine Prod.ext ?_ ?_
      · show (((c.val : ZMod q₁)).val : ZMod q₂) = c
        rw [ZMod.val_cast_of_lt hc, ZMod.natCast_zmod_val]
      · show (((b.val : ZMod q₂)).val : ZMod q₁) = b
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h), ZMod.natCast_zmod_val]
    · simp only [hc, if_false]

theorem zmod_lt_lem_26 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₁ × ZMod q₂) :
    zmodDef_394 h p = if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1) := rfl

theorem zmod_lt_lem_10 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₂ × ZMod q₁) :
    (zmodDef_394 h).symm p = if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1) := rfl

theorem convex_measure_eq_of_zmod_lem_20 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (a : ZMod q₁) (u : ZMod q₂)
    (hu : u.val < q₁) : (zmodDef_394 h (a, u)).1.val = a.val := by
  rw [zmod_lt_lem_26, if_pos hu]
  exact ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)

theorem convex_measure_eq_of_zmod_lem_184 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (x : ZMod q₂) (u : ZMod q₁)
    (hx : x.val < q₁) : ((zmodDef_394 h).symm (x, u)).1.val = x.val := by
  rw [zmod_lt_lem_10, if_pos hx]
  exact ZMod.val_cast_of_lt hx

def IsConvexMeasureEqPred198 {α β γ δ : Type} (σ : α × β ≃ γ × δ) : (D → α) × (D → β) ≃ (D → γ) × (D → δ) where
  toFun p := (fun j => (σ (p.1 j, p.2 j)).1, fun j => (σ (p.1 j, p.2 j)).2)
  invFun p := (fun j => (σ.symm (p.1 j, p.2 j)).1, fun j => (σ.symm (p.1 j, p.2 j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp

def IsMvpolyPolyEqPred34 {α β γ δ Γ : Type} (σ : α × β ≃ γ × δ) :
    ((D → α) × (D → β)) × Γ ≃ ((D → γ) × Γ) × (D → δ) where
  toFun z := (((IsConvexMeasureEqPred198 σ z.1).1, z.2), (IsConvexMeasureEqPred198 σ z.1).2)
  invFun y := ((IsConvexMeasureEqPred198 σ).symm (y.1.1, y.2), y.1.2)
  left_inv z := by simp
  right_inv y := by simp

theorem convex_measure_eq_lem_3142 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (σ : α × β ≃ γ × δ)
    (X : towerBound → D → α) (W : towerBound → D → β) {Γ : Type} [Fintype Γ] (V : towerBound → Γ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X W) V)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o j => (σ (X o j, W o j)).1) V) := by
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (IsMvpolyPolyEqPred34 (D := D) (Γ := Γ) σ)
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o => (IsMvpolyPolyEqPred34 (D := D) (Γ := Γ) σ (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X W) V o)).1)
    (E' := fun o => (IsMvpolyPolyEqPred34 (D := D) (Γ := Γ) σ (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X W) V o)).2) h1

theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem sum_exists_lem_184 (A : D → towerBound → Prop) : card_abs_prod_le_lem (fun o => ∃ j, A j o) ≤ ∑ j, card_abs_prod_le_lem (A j) := by
  have hs : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by ext; simp
  unfold card_abs_prod_le_lem
  rw [hs]
  exact measureReal_iUnion_fintype_le _

theorem convex_measure_le_of_zmod_lem_62 {q₁ q₂ : ℕ} [NeZero q₂] (h : q₁ ≤ q₂) {E : towerBound → ZMod q₂} (hE : MatrixLinearNs1134 E) :
    card_abs_prod_le_lem (fun o => ¬ (E o).val < q₁) ≤ ((q₂ : ℝ) - q₁) / q₂ := by
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hE (fun u => ¬ u.val < q₁)]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sub h]
  have key : ∀ s : Finset (ZMod q₂), (∀ u ∈ s, ¬ u.val < q₁) → s.card ≤ q₂ - q₁ := by
    intro s hs
    calc s.card = (s.image ZMod.val).card := (Finset.card_image_of_injective _ (ZMod.val_injective q₂)).symm
      _ ≤ (Finset.Ico q₁ q₂).card := by
          refine Finset.card_le_card fun n hn => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_Ico.mpr ⟨not_lt.mp (hs a ha), a.val_lt⟩
      _ = q₂ - q₁ := Nat.card_Ico _ _
  exact Nat.cast_le.mpr (key _ fun u hu => by simp only [Finset.mem_filter] at hu; exact hu.2)

theorem combinatorics_graph_prop_of_card_sum_lem_4 {q₁ q₂ : ℕ} : ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ = Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem CardStruct118 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : convexMeasureDef_696 D q₁ → Θ → convexMeasureDef_696 D q₂),
      ∀ (X : towerBound → convexMeasureDef_696 D q₁) (W : towerBound → Θ) {Γ : Type} [Fintype Γ] (V : towerBound → Γ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X W) V) →
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => f (X o) (W o)) V) ∧
          card_abs_prod_le_lem (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₂, inferInstance, inferInstance, fun x w j => (zmodDef_394 h (x j, w j)).1, ?_⟩
  intro X W Γ _ V h_step_hyp_57062
  refine ⟨convex_measure_eq_lem_3142 (zmodDef_394 h) X W V h_step_hyp_57062, ?_⟩
  have hW : MatrixLinearNs1134 W := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_57062)
  have h_eq_hyp_2492 : ∀ j, MatrixLinearNs1134 fun o => W o j := fun j => ((convex_measure_iff_lem_316 (E := fun j o => W o j)).mp hW).1 j
  calc _ ≤ card_abs_prod_le_lem (fun o => ∃ j, ¬ (W o j).val < q₁) :=
        artin_galois_le_lem_270 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (convex_measure_eq_of_zmod_lem_20 h _ _ hlt)⟩
    _ ≤ ∑ j, card_abs_prod_le_lem (fun o => ¬ (W o j).val < q₁) := sum_exists_lem_184 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => convex_measure_le_of_zmod_lem_62 h (h_eq_hyp_2492 j)
    _ = _ := combinatorics_graph_prop_of_card_sum_lem_4

theorem CardStruct142 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : convexMeasureDef_696 D q₂ → Θ → convexMeasureDef_696 D q₁),
      ∀ (X : towerBound → convexMeasureDef_696 D q₂) (W : towerBound → Θ) {Γ : Type} [Fintype Γ] (V : towerBound → Γ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X W) V) →
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => f (X o) (W o)) V) ∧
          card_abs_prod_le_lem (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₁, inferInstance, inferInstance, fun x w j => ((zmodDef_394 h).symm (x j, w j)).1, ?_⟩
  intro X W Γ _ V h_step_hyp_57062
  refine ⟨convex_measure_eq_lem_3142 (zmodDef_394 h).symm X W V h_step_hyp_57062, ?_⟩
  have hX : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_57062)
  have h_step_hyp_25760 : ∀ j, MatrixLinearNs1134 fun o => X o j := fun j => ((convex_measure_iff_lem_316 (E := fun j o => X o j)).mp hX).1 j
  calc _ ≤ card_abs_prod_le_lem (fun o => ∃ j, ¬ (X o j).val < q₁) :=
        artin_galois_le_lem_270 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (convex_measure_eq_of_zmod_lem_184 h _ _ hlt)⟩
    _ ≤ ∑ j, card_abs_prod_le_lem (fun o => ¬ (X o j).val < q₁) := sum_exists_lem_184 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => convex_measure_le_of_zmod_lem_62 h (h_step_hyp_25760 j)
    _ = _ := combinatorics_graph_prop_of_card_sum_lem_4

end ArtinDedekindLSeries.ArtinGaloisNs36.ConvexMeasureNs700

end
