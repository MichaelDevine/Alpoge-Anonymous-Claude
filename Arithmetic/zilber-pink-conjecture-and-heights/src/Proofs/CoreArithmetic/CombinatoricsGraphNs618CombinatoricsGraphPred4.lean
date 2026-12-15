module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs3052

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def IsCombinatoricsGraphPropPred4 (h D : ι → ℕ) (V₀ : towerBound → ∀ α, ZMod (h α ^ 2)) (Y₀ : towerBound → ∀ α, ZMod (D α)) :
    towerBound → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => (((V₀ ω α).val * D α + (Y₀ ω α).val : ℕ) : ZMod (D α * h α ^ 2))

def IsCombinatoricsGraphPropPred8 (h D : ι → ℕ) (H : towerBound → ∀ α, ZMod (h α)) (L : towerBound → ∀ α, ZMod (D α)) (Y₀ : towerBound → ∀ α, ZMod (D α)) :
    towerBound → ∀ α, ZMod (h α * D α) :=
  fun ω α => (((H ω α).val * D α + (L ω α).val : ℕ) : ZMod (h α * D α)) - (((Y₀ ω α).val : ℕ) : ZMod (h α * D α))

def IsCombinatoricsGraphPropPred22 (q val_fld_1148 h D : ι → ℕ) (P : ℕ) (X : towerBound → ∀ α, ZMod (q α)) (U : towerBound → ∀ α, ZMod (val_fld_1148 α))
    (IsArtinGaloisLtPred22 : towerBound → ∀ α, ZMod (D α * h α ^ 2)) : towerBound → ∀ α, ZMod (q α) :=
  fun ω α => X ω α + ((P * (IsArtinGaloisLtPred22 ω α).val : ℕ) : ZMod (q α)) - (((U ω α).val : ℕ) : ZMod (q α))

def IsCombinatoricsGraphPropPred (q val_fld_1148 h D : ι → ℕ) (P : ℕ) (Z : towerBound → ∀ α, ZMod (q α)) (U : towerBound → ∀ α, ZMod (val_fld_1148 α))
    (V₀ : towerBound → ∀ α, ZMod (h α ^ 2)) : towerBound → ∀ α, ZMod (q α) :=
  fun ω α => Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * D α * (V₀ ω α).val : ℕ) : ZMod (q α))

def IsCombinatoricsGraphPropPred18 (h D : ι → ℕ) (IsArtinGaloisLtPred22 : towerBound → ∀ α, ZMod (D α * h α ^ 2)) (W : towerBound → ∀ α, ZMod (h α * D α)) :
    towerBound → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => IsArtinGaloisLtPred22 ω α + (((W ω α).val : ℕ) : ZMod (D α * h α ^ 2))

theorem core_arithmetic_lt_lem_840 {m D a b : ℕ} (ha : a < m) (hb : b < D) : a * D + b < D * m := by
  calc a * D + b < a * D + D := by omega
    _ = (a + 1) * D := by ring
    _ ≤ m * D := Nat.mul_le_mul_right _ ha
    _ = D * m := mul_comm _ _

theorem core_arithmetic_eq_lem_11150 {D a a' b b' : ℕ} (hb : b < D) (hb' : b' < D) (h : a * D + b = a' * D + b') :
    a = a' ∧ b = b' := by
  have hD : 0 < D := by omega
  have e : b + D * a = b' + D * a' := by linarith
  have witt_subspace_eq_lem_336 : (b + D * a) / D = a := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb, zero_add]
  have core_arithmetic_exists_lem_182 : (b' + D * a') / D = a' := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb', zero_add]
  have r1 : (b + D * a) % D = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have r2 : (b' + D * a') % D = b' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
  exact ⟨by rw [← witt_subspace_eq_lem_336, ← core_arithmetic_exists_lem_182, e], by rw [← r1, ← r2, e]⟩

theorem zmod_eq_lem_632 {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (D * m)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (core_arithmetic_lt_lem_840 (ZMod.val_lt a) (ZMod.val_lt b))]

theorem zmod_eq_lem_260 {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (m * D)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (core_arithmetic_lt_lem_840 (ZMod.val_lt a) (ZMod.val_lt b)) (mul_comm D m))]

theorem core_arithmetic_eq_of_zmod_lem_46 {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (D * m)) = (((a'.val * D + b'.val : ℕ)) : ZMod (D * m))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [zmod_eq_lem_632, zmod_eq_lem_632] at h'
  obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_11150 (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem core_arithmetic_eq_of_zmod_lem_168 {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (m * D)) = (((a'.val * D + b'.val : ℕ)) : ZMod (m * D))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [zmod_eq_lem_260, zmod_eq_lem_260] at h'
  obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_11150 (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem core_arithmetic_eq_of_zmod_lem_120 (h D : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] (V₀ : towerBound → ∀ α, ZMod (h α ^ 2))
    (Y₀ : towerBound → ∀ α, ZMod (D α)) (ω : towerBound) (α : ι) :
    (IsCombinatoricsGraphPropPred4 h D V₀ Y₀ ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val :=
  zmod_eq_lem_632 _ _

end CoreArithmeticNs3052

open CoreArithmeticNs3052 in
theorem core_arithmetic_prop_of_zmod_lem_60 {ι : Type} [Fintype ι] [DecidableEq ι] (q val_fld_1148 h D v : ι → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (val_fld_1148 α)] [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] [∀ α, NeZero (v α)] (P : ℕ)
    (X : towerBound → ∀ α, ZMod (q α)) (Rx : towerBound → ∀ α, Fin (v α)) (U : towerBound → ∀ α, ZMod (val_fld_1148 α))
    (V₀ : towerBound → ∀ α, ZMod (h α ^ 2)) (H : towerBound → ∀ α, ZMod (h α)) (L : towerBound → ∀ α, ZMod (D α))
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))))) :
    ∃ Y₀ : towerBound → ∀ α, ZMod (D α),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀)) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred22 q val_fld_1148 h D P X U (IsCombinatoricsGraphPropPred4 h D V₀ Y₀)) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀)) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred22 q val_fld_1148 h D P X U (IsCombinatoricsGraphPropPred4 h D V₀ Y₀))
        (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred4 h D V₀ Y₀) (IsCombinatoricsGraphPropPred8 h D H L Y₀)))) ∧
      IsConvexMeasureEqPred184 U (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) ∧
      IsConvexMeasureEqPred184 (IsCombinatoricsGraphPropPred4 h D V₀ Y₀) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀) ∧
      IsConvexMeasureEqPred184 (IsCombinatoricsGraphPropPred8 h D H L Y₀) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀) ∧
      (∀ ω α, X ω α = IsCombinatoricsGraphPropPred22 q val_fld_1148 h D P X U (IsCombinatoricsGraphPropPred4 h D V₀ Y₀) ω α + (((U ω α).val : ℕ) : ZMod (q α)) -
        ((P * (IsCombinatoricsGraphPropPred4 h D V₀ Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      (∀ ω α, X ω α = IsCombinatoricsGraphPropPred q val_fld_1148 h D P (IsCombinatoricsGraphPropPred22 q val_fld_1148 h D P X U (IsCombinatoricsGraphPropPred4 h D V₀ Y₀)) U V₀ ω α -
        ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => ((IsCombinatoricsGraphPropPred q val_fld_1148 h D P (IsCombinatoricsGraphPropPred22 q val_fld_1148 h D P X U (IsCombinatoricsGraphPropPred4 h D V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L)))) ∧
      ∃ σ : convexMeasureDef_312, convex_measure_eq_lem_1760 σ (IsCombinatoricsGraphPropPred22 q val_fld_1148 h D P X U (IsCombinatoricsGraphPropPred4 h D V₀ Y₀)) = IsCombinatoricsGraphPropPred22 q val_fld_1148 h D P X U (IsCombinatoricsGraphPropPred4 h D V₀ Y₀) ∧
        convex_measure_eq_lem_1760 σ U = U ∧ convex_measure_eq_lem_1760 σ (IsCombinatoricsGraphPropPred8 h D H L Y₀) = IsCombinatoricsGraphPropPred8 h D H L Y₀ ∧
        convex_measure_eq_lem_1760 σ (IsCombinatoricsGraphPropPred4 h D V₀ Y₀) = IsCombinatoricsGraphPropPred18 h D (IsCombinatoricsGraphPropPred4 h D V₀ Y₀) (IsCombinatoricsGraphPropPred8 h D H L Y₀) := by
  open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 in
  set G := mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L)) with hG
  obtain ⟨Y₀, h_step_hyp_18576, iY⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (D α)) hU.1
  have core_arithmetic_mem_lem_1174 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) Y₀) := convex_measure_iff_lem_102.mpr ⟨hU, h_step_hyp_18576, iY.symm⟩
  have u1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 G Y₀)) := convex_measure_eq_lem_4042 core_arithmetic_mem_lem_1174 (Equiv.prodAssoc _ _ _)
  obtain ⟨h_step_hyp_26000, h_step_hyp_56222, h_step_hyp_5012⟩ := convex_measure_iff_lem_102.mp u1
  have h_step_hyp_17554 : MatrixLinearNs1134 X := convex_measure_eq_lem_6298 h_step_hyp_26000
  have iX : Indep X (mvpoly_poly_eq_lem_28 G Y₀) := h_step_hyp_5012.mono (convex_measure_eq_lem_7102 X Rx) (core_arithmetic_eq_lem_17244 _)
  set IsArtinGaloisLtPred22 := IsCombinatoricsGraphPropPred4 h D V₀ Y₀ with h_step_hyp_5208
  set Z := IsCombinatoricsGraphPropPred22 q val_fld_1148 h D P X U IsArtinGaloisLtPred22 with IsConvexMeasureExistsPred82
  set W := IsCombinatoricsGraphPropPred8 h D H L Y₀ with hW
  let c : ((∀ α, ZMod (val_fld_1148 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) ×
      (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) := fun gy α =>
    ((P * ((((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2))).val : ℕ) : ZMod (q α)) -
      (((gy.1.1 α).val : ℕ) : ZMod (q α))
  obtain ⟨h_step_hyp_31226, h_step_hyp_41524⟩ := Indep.wittSubspaceDef_454 h_step_hyp_17554 iX (fun gy => Equiv.addRight (c gy))
  have eZ : (fun ω => Equiv.addRight (c (mvpoly_poly_eq_lem_28 G Y₀ ω)) (X ω)) = Z := by
    funext ω α
    simp only [Equiv.coe_addRight, Pi.add_apply, c, IsConvexMeasureExistsPred82, IsCombinatoricsGraphPropPred22, h_step_hyp_5208, IsCombinatoricsGraphPropPred4, hG, mvpoly_poly_eq_lem_28]
    abel
  rw [eZ] at h_step_hyp_31226 h_step_hyp_41524
  have core_arithmetic_eq_lem_20322 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 G Y₀)) := convex_measure_iff_lem_102.mpr ⟨h_step_hyp_31226, h_step_hyp_56222, h_step_hyp_41524⟩
  let linear_recurrence_eq_lem_228 : (∀ α, ZMod (q α)) × (((∀ α, ZMod (val_fld_1148 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) ×
      (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (val_fld_1148 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) :=
    fun p => (p.1, (p.2.1.1, (fun α => (((p.2.1.2.1 α).val * D α + (p.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2)),
      fun α => (((p.2.1.2.2.1 α).val * D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (h α * D α)))))
  have inj_abs_le_lem_8 : Function.Injective linear_recurrence_eq_lem_228 := by
    rintro ⟨z, ⟨u, v, hh, l⟩, y⟩ ⟨z', ⟨u', v', hh', l'⟩, y'⟩ e
    simp only [linear_recurrence_eq_lem_228, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e1, e2⟩ := e
    have hvy : ∀ α, v α = v' α ∧ y α = y' α := fun α => core_arithmetic_eq_of_zmod_lem_46 (congrFun e1 α)
    have hy : y = y' := funext fun α => (hvy α).2
    subst hy
    have h_step_hyp_60428 : ∀ α, hh α = hh' α ∧ l α = l' α := fun α => core_arithmetic_eq_of_zmod_lem_168 (sub_left_inj.mp (congrFun e2 α))
    have core_arithmetic_eq_lem_15176 : v = v' := funext fun α => (hvy α).1
    have h_log_height_hyp : hh = hh' := funext fun α => (h_step_hyp_60428 α).1
    have hl : l = l' := funext fun α => (h_step_hyp_60428 α).2
    subst core_arithmetic_eq_lem_15176 h_log_height_hyp hl
    rfl
  have h_bij_hyp_2 : Function.Bijective linear_recurrence_eq_lem_228 := (Fintype.bijective_iff_injective_and_card linear_recurrence_eq_lem_228).mpr ⟨inj_abs_le_lem_8, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_mul_distrib, Finset.prod_pow]; ring⟩
  have wittMvpolyPolyDef_84 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 IsArtinGaloisLtPred22 W))) := core_arithmetic_eq_lem_20322.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective linear_recurrence_eq_lem_228 h_bij_hyp_2))
  have h_step_hyp_34018 : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (IsArtinGaloisLtPred22 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [IsConvexMeasureExistsPred82, IsCombinatoricsGraphPropPred22]
    abel
  have h_step_hyp_46460 : ∀ ω α, X ω α = IsCombinatoricsGraphPropPred q val_fld_1148 h D P Z U V₀ ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    have core_arithmetic_eq_lem_15176 : (IsArtinGaloisLtPred22 ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val := core_arithmetic_eq_of_zmod_lem_120 h D V₀ Y₀ ω α
    simp only [IsCombinatoricsGraphPropPred, IsConvexMeasureExistsPred82, IsCombinatoricsGraphPropPred22]
    rw [core_arithmetic_eq_lem_15176]
    push_cast
    ring
  let core_arithmetic_eq_lem_20046 : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (val_fld_1148 α)) × ((∀ α, ZMod (h α ^ 2)) ×
      ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, (ZMod (q α) × ZMod (D α)) × Fin (v α)) ×
      ((∀ α, ZMod (val_fld_1148 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) :=
    fun p => (fun α => ((p.1.1 α + ((P * (p.2.2 α).val : ℕ) : ZMod (q α)), p.2.2 α), p.1.2 α), p.2.1)
  have h_inj_hyp_166 : Function.Injective core_arithmetic_eq_lem_20046 := by
    rintro ⟨⟨x, r⟩, g, y⟩ ⟨⟨x', r'⟩, g', y'⟩ e
    simp only [core_arithmetic_eq_lem_20046, Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    have e2 := fun α => congrFun e1 α
    simp only [Prod.mk.injEq] at e2
    have hy : y = y' := funext fun α => (e2 α).1.2
    subst hy
    have hr : r = r' := funext fun α => (e2 α).2
    have hx : x = x' := funext fun α => add_right_cancel (e2 α).1.1
    subst hr hx
    rfl
  have h_bij_hyp : Function.Bijective core_arithmetic_eq_lem_20046 := (Fintype.bijective_iff_injective_and_card core_arithmetic_eq_lem_20046).mpr ⟨h_inj_hyp_166, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib]; ring⟩
  have h_le_hyp_15110 := u1.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective core_arithmetic_eq_lem_20046 h_bij_hyp))
  have core_arithmetic_eq_lem_2660 : (fun ω α => ((IsCombinatoricsGraphPropPred q val_fld_1148 h D P Z U V₀ ω α, Y₀ ω α), Rx ω α)) =
      fun ω α => ((X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)), Y₀ ω α), Rx ω α) := by
    funext ω α
    rw [← eq_sub_iff_add_eq.mp (h_step_hyp_46460 ω α)]
  let artin_galois_ne_zero_lem_828 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (val_fld_1148 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) ≃
      (∀ α, ZMod (D α * h α ^ 2)) × ((∀ α, ZMod (q α)) × ((∀ α, ZMod (val_fld_1148 α)) × (∀ α, ZMod (h α * D α)))) :=
    { toFun := fun p => (p.2.2.1, (p.1, (p.2.1, p.2.2.2)))
      invFun := fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_eq_hyp_4160 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisLtPred22 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U W))) := convex_measure_eq_lem_4042 wittMvpolyPolyDef_84 artin_galois_ne_zero_lem_828
  obtain ⟨h_step_hyp_15510, -, core_arithmetic_le_lem_6098⟩ := convex_measure_iff_lem_102.mp h_eq_hyp_4160
  obtain ⟨σ, hσ1, hσ2⟩ := combinatorics_graph_eq_lem_4516 h_step_hyp_15510 core_arithmetic_le_lem_6098
    (fun h_step_hyp_31404 => Equiv.addRight (fun α => (((h_step_hyp_31404.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2))))
  refine ⟨Y₀, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, convex_measure_eq_lem_7102 U _, ?_, ?_, h_step_hyp_34018, h_step_hyp_46460, ?_, σ, ?_, ?_, ?_, ?_⟩
  · exact convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 G Y₀)
      (fun gy α => (((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2)))
  · exact convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 G Y₀)
      (fun gy α => (((gy.1.2.2.1 α).val * D α + (gy.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((gy.2 α).val : ℕ) : ZMod (h α * D α)))
  · rw [core_arithmetic_eq_lem_2660]
    exact h_le_hyp_15110
  · funext ω
    exact congrArg Prod.fst (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.1) (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.2) (congrFun hσ2 ω)
  · funext ω
    rw [hσ1]
    rfl

end AnalyticZeroFree
