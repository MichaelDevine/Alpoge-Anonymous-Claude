module

public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

@[expose] public section


noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CombinatoricsGraphNs48

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def IsCombinatoricsGraphPropPred4 (h n : ι → ℕ) (V₀ : towerBound → ∀ α, convexMeasureDef_696 D (h α ^ 2)) (Y₀ : towerBound → ∀ α, convexMeasureDef_696 D (n α)) :
    towerBound → ∀ α, convexMeasureDef_696 D (n α * h α ^ 2) :=
  fun ω α j => (((V₀ ω α j).val * n α + (Y₀ ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

def IsCombinatoricsGraphPropPred8 (h n : ι → ℕ) (H : towerBound → ∀ α, convexMeasureDef_696 D (h α)) (L : towerBound → ∀ α, convexMeasureDef_696 D (n α))
    (Y₀ : towerBound → ∀ α, convexMeasureDef_696 D (n α)) : towerBound → ∀ α, convexMeasureDef_696 D (h α * n α) :=
  fun ω α j => (((H ω α j).val * n α + (L ω α j).val : ℕ) : ZMod (h α * n α)) -
    (((Y₀ ω α j).val : ℕ) : ZMod (h α * n α))

def IsCombinatoricsGraphPropPred22 (b : Module.Basis D ℤ O) (q val_fld_1148 h n : ι → ℕ) (π : ι → O) (X : towerBound → ∀ α, convexMeasureDef_696 D (q α))
    (U : towerBound → ∀ α, convexMeasureDef_696 D (val_fld_1148 α)) (IsArtinGaloisLtPred22 : towerBound → ∀ α, convexMeasureDef_696 D (n α * h α ^ 2)) : towerBound → ∀ α, convexMeasureDef_696 D (q α) :=
  fun ω α => X ω α + zmodDef_370 b (q α) (π α * core_arithmetic_iff_lem_206 b (IsArtinGaloisLtPred22 ω α)) - zmodDef_370 b (q α) (core_arithmetic_iff_lem_206 b (U ω α))

def IsCombinatoricsGraphPropPred (b : Module.Basis D ℤ O) (q val_fld_1148 h n : ι → ℕ) (π : ι → O) (Z : towerBound → ∀ α, convexMeasureDef_696 D (q α))
    (U : towerBound → ∀ α, convexMeasureDef_696 D (val_fld_1148 α)) (V₀ : towerBound → ∀ α, convexMeasureDef_696 D (h α ^ 2)) : towerBound → ∀ α, convexMeasureDef_696 D (q α) :=
  fun ω α => Z ω α + zmodDef_370 b (q α) (core_arithmetic_iff_lem_206 b (U ω α)) - zmodDef_370 b (q α) (π α * (n α • core_arithmetic_iff_lem_206 b (V₀ ω α)))

def IsCombinatoricsGraphPropPred18 (h n : ι → ℕ) (IsArtinGaloisLtPred22 : towerBound → ∀ α, convexMeasureDef_696 D (n α * h α ^ 2)) (W : towerBound → ∀ α, convexMeasureDef_696 D (h α * n α)) :
    towerBound → ∀ α, convexMeasureDef_696 D (n α * h α ^ 2) :=
  fun ω α j => IsArtinGaloisLtPred22 ω α j + (((W ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

theorem combinatorics_graph_eq_lem_4812 (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : towerBound → ∀ α, convexMeasureDef_696 D (h α ^ 2)) (Y₀ : towerBound → ∀ α, convexMeasureDef_696 D (n α)) (ω : towerBound) (α : ι) (j : D) :
    (IsCombinatoricsGraphPropPred4 h n V₀ Y₀ ω α j).val = (V₀ ω α j).val * n α + (Y₀ ω α j).val := by
  unfold IsCombinatoricsGraphPropPred4
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 := ZMod.val_lt (V₀ ω α j)
  have h2 := ZMod.val_lt (Y₀ ω α j)
  have h3 : (V₀ ω α j).val + 1 ≤ h α ^ 2 := h1
  calc (V₀ ω α j).val * n α + (Y₀ ω α j).val < (V₀ ω α j).val * n α + n α := by omega
    _ = ((V₀ ω α j).val + 1) * n α := by ring
    _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
    _ = n α * h α ^ 2 := by ring

theorem combinatorics_graph_eq_lem_5758 (b : Module.Basis D ℤ O) (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : towerBound → ∀ α, convexMeasureDef_696 D (h α ^ 2)) (Y₀ : towerBound → ∀ α, convexMeasureDef_696 D (n α)) (ω : towerBound) (α : ι) :
    core_arithmetic_iff_lem_206 b (IsCombinatoricsGraphPropPred4 h n V₀ Y₀ ω α) = n α • core_arithmetic_iff_lem_206 b (V₀ ω α) + core_arithmetic_iff_lem_206 b (Y₀ ω α) := by
  unfold core_arithmetic_iff_lem_206
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [combinatorics_graph_eq_lem_4812]
  push_cast
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul]

theorem combinatorics_graph_eq_lem_3650 (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) : zmodDef_370 b q (s + t) = zmodDef_370 b q s + zmodDef_370 b q t := by
  funext j
  simp [zmodDef_370, map_add]

def IsCombinatoricsGraphPropPred28 (h n : ι → ℕ) {val_fld_1148 : ι → ℕ}
    (p : ((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × (∀ α, convexMeasureDef_696 D (h α ^ 2)) × (∀ α, convexMeasureDef_696 D (h α)) × (∀ α, convexMeasureDef_696 D (n α))) ×
      (∀ α, convexMeasureDef_696 D (n α))) :
    (∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × (∀ α, convexMeasureDef_696 D (n α * h α ^ 2)) × (∀ α, convexMeasureDef_696 D (h α * n α)) :=
  (p.1.1, fun α j => (((p.1.2.1 α j).val * n α + (p.2 α j).val : ℕ) : ZMod (n α * h α ^ 2)),
    fun α j => (((p.1.2.2.1 α j).val * n α + (p.1.2.2.2 α j).val : ℕ) : ZMod (h α * n α)) -
      (((p.2 α j).val : ℕ) : ZMod (h α * n α)))

theorem bij_prop_lem_44 (h n : ι → ℕ) (val_fld_1148 : ι → ℕ) [∀ α, NeZero (val_fld_1148 α)] [∀ α, NeZero (h α)]
    [∀ α, NeZero (n α)] : Function.Bijective (IsCombinatoricsGraphPropPred28 (D := D) h n (val_fld_1148 := val_fld_1148)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨u, v, hh, l⟩, y⟩ ⟨⟨u', v', hh', l'⟩, y'⟩ heq
    simp only [IsCombinatoricsGraphPropPred28, Prod.mk.injEq] at heq
    obtain ⟨hu, hyv, hw⟩ := heq
    have key : ∀ α j, v α j = v' α j ∧ y α j = y' α j := by
      intro α j
      have e := congrArg ZMod.val (congrFun (congrFun hyv α) j)
      have polynomial_rings_eq_lem_4406 := ZMod.val_lt (y α j)
      have h_eq_hyp_4788 := ZMod.val_lt (y' α j)
      have lt : ∀ (a : ZMod (h α ^ 2)) (c : ZMod (n α)), a.val * n α + c.val < n α * h α ^ 2 := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α ^ 2 := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
          _ = n α * h α ^ 2 := by ring
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have mvpolyPolyMvpolyDef_202 : (y α j).val = (y' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt polynomial_rings_eq_lem_4406,
          Nat.mod_eq_of_lt h_eq_hyp_4788] using this
      have ev : (v α j).val = (v' α j).val := by
        rw [mvpolyPolyMvpolyDef_202] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ ev, ZMod.val_injective _ mvpolyPolyMvpolyDef_202⟩
    have core_arithmetic_eq_lem_15176 : v = v' := funext fun α => funext fun j => (key α j).1
    have hy : y = y' := funext fun α => funext fun j => (key α j).2
    subst core_arithmetic_eq_lem_15176 hy
    have core_arithmetic_eq_of_matrix_lem_356 : ∀ α j, hh α j = hh' α j ∧ l α j = l' α j := by
      intro α j
      have e0 := congrFun (congrFun hw α) j
      have e := congrArg ZMod.val (sub_left_injective e0)
      have lt : ∀ (a : ZMod (h α)) (c : ZMod (n α)), a.val * n α + c.val < h α * n α := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α * n α := Nat.mul_le_mul_right _ h3
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have polynomial_rings_eq_lem_4406 := ZMod.val_lt (l α j)
      have h_eq_hyp_4788 := ZMod.val_lt (l' α j)
      have el : (l α j).val = (l' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt polynomial_rings_eq_lem_4406,
          Nat.mod_eq_of_lt h_eq_hyp_4788] using this
      have artin_galois_eq_lem_8148 : (hh α j).val = (hh' α j).val := by
        rw [el] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ artin_galois_eq_lem_8148, ZMod.val_injective _ el⟩
    have h_log_height_hyp : hh = hh' := funext fun α => funext fun j => (core_arithmetic_eq_of_matrix_lem_356 α j).1
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : l = l' := funext fun α => funext fun j => (core_arithmetic_eq_of_matrix_lem_356 α j).2
    subst hu h_log_height_hyp polynomial_rings_mem_of_mvpoly_poly_lem_170
    rfl
  · simp only [convexMeasureDef_696, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    ring

end CombinatoricsGraphNs48

open CombinatoricsGraphNs48 in
theorem combinatorics_graph_prop_lem_340 {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (q val_fld_1148 h n : ι → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (val_fld_1148 α)]
    [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] {Γ : ι → Type} [∀ α, Fintype (Γ α)] [∀ α, Nonempty (Γ α)]
    (π : ι → O) (X : towerBound → ∀ α, convexMeasureDef_696 D (q α)) (Rx : towerBound → ∀ α, Γ α) (U : towerBound → ∀ α, convexMeasureDef_696 D (val_fld_1148 α))
    (V₀ : towerBound → ∀ α, convexMeasureDef_696 D (h α ^ 2)) (H : towerBound → ∀ α, convexMeasureDef_696 D (h α)) (L : towerBound → ∀ α, convexMeasureDef_696 D (n α))
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))))) :
    ∃ Y₀ : towerBound → ∀ α, convexMeasureDef_696 D (n α),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀)) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred22 b q val_fld_1148 h n π X U (IsCombinatoricsGraphPropPred4 h n V₀ Y₀)) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀)) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred22 b q val_fld_1148 h n π X U (IsCombinatoricsGraphPropPred4 h n V₀ Y₀))
        (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) (IsCombinatoricsGraphPropPred8 h n H L Y₀)))) ∧
      IsConvexMeasureEqPred184 U (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) ∧
      IsConvexMeasureEqPred184 (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀) ∧
      IsConvexMeasureEqPred184 (IsCombinatoricsGraphPropPred8 h n H L Y₀) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀) ∧
      (∀ ω α, X ω α = IsCombinatoricsGraphPropPred22 b q val_fld_1148 h n π X U (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) ω α + zmodDef_370 b (q α) (core_arithmetic_iff_lem_206 b (U ω α)) -
        zmodDef_370 b (q α) (π α * core_arithmetic_iff_lem_206 b (IsCombinatoricsGraphPropPred4 h n V₀ Y₀ ω α))) ∧
      (∀ ω α, X ω α = IsCombinatoricsGraphPropPred b q val_fld_1148 h n π (IsCombinatoricsGraphPropPred22 b q val_fld_1148 h n π X U (IsCombinatoricsGraphPropPred4 h n V₀ Y₀)) U V₀ ω α -
        zmodDef_370 b (q α) (π α * core_arithmetic_iff_lem_206 b (Y₀ ω α))) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => ((IsCombinatoricsGraphPropPred b q val_fld_1148 h n π (IsCombinatoricsGraphPropPred22 b q val_fld_1148 h n π X U (IsCombinatoricsGraphPropPred4 h n V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L)))) ∧
      ∃ σ : convexMeasureDef_312, convex_measure_eq_lem_1760 σ (IsCombinatoricsGraphPropPred22 b q val_fld_1148 h n π X U (IsCombinatoricsGraphPropPred4 h n V₀ Y₀)) =
          IsCombinatoricsGraphPropPred22 b q val_fld_1148 h n π X U (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) ∧
        convex_measure_eq_lem_1760 σ U = U ∧ convex_measure_eq_lem_1760 σ (IsCombinatoricsGraphPropPred8 h n H L Y₀) = IsCombinatoricsGraphPropPred8 h n H L Y₀ ∧
        convex_measure_eq_lem_1760 σ (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) = IsCombinatoricsGraphPropPred18 h n (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) (IsCombinatoricsGraphPropPred8 h n H L Y₀) := by
  classical
  obtain ⟨Y₀, h_mem_hyp_3916, h_step_hyp_31232⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, convexMeasureDef_696 D (n α)) hU.1
  have zmodZmodDef_176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L)))) Y₀) :=
    convex_measure_iff_lem_102.2 ⟨hU, h_mem_hyp_3916, h_step_hyp_31232.symm⟩
  have c1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 zmodZmodDef_176 (Equiv.prodAssoc _ _ _)
  have h_eq_hyp_2988 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (mvpoly_poly_eq_lem_28 Rx (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀))) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 c1 (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, h_step_hyp_38860, h_step_hyp_24612⟩ := convex_measure_iff_lem_102.1 h_eq_hyp_2988
  obtain ⟨h_step_hyp_37832, h_step_hyp_59642, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_38860
  let e : ((∀ α, Γ α) × (((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × (∀ α, convexMeasureDef_696 D (h α ^ 2)) × (∀ α, convexMeasureDef_696 D (h α)) ×
      (∀ α, convexMeasureDef_696 D (n α))) × (∀ α, convexMeasureDef_696 D (n α)))) → ((∀ α, convexMeasureDef_696 D (q α)) ≃ (∀ α, convexMeasureDef_696 D (q α))) := fun p =>
    Equiv.addRight (fun α => zmodDef_370 b (q α) (π α * core_arithmetic_iff_lem_206 b (fun j =>
      ((((p.2.1.2.1 α j).val * n α + (p.2.2 α j).val : ℕ) : ZMod (n α * h α ^ 2))))) -
      zmodDef_370 b (q α) (core_arithmetic_iff_lem_206 b (p.2.1.1 α)))
  obtain ⟨h_step_hyp_21332, h_step_hyp_14122⟩ := Indep.wittSubspaceDef_454 hX h_step_hyp_24612 e
  have h_step_hyp_1654 : (fun ω => e (mvpoly_poly_eq_lem_28 Rx (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀) ω) (X ω)) =
      IsCombinatoricsGraphPropPred22 b q val_fld_1148 h n π X U (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) := by
    funext ω α
    simp only [e, Equiv.coe_addRight, Pi.add_apply, IsCombinatoricsGraphPropPred22, IsCombinatoricsGraphPropPred4]
    exact (add_sub_assoc _ _ _).symm
  rw [h_step_hyp_1654] at h_step_hyp_21332 h_step_hyp_14122
  set IsArtinGaloisMemPred14 := IsCombinatoricsGraphPropPred22 b q val_fld_1148 h n π X U (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) with h_eq_hyp_2662
  have c2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisMemPred14 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀)) :=
    convex_measure_iff_lem_102.2 ⟨h_step_hyp_21332, h_step_hyp_59642, h_step_hyp_14122.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.inj_eq_lem_156 _ _)⟩
  have h_step_hyp_8994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) (IsCombinatoricsGraphPropPred8 h n H L Y₀))) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_59642 (Equiv.ofBijective _ (bij_prop_lem_44 (D := D) h n val_fld_1148))
  have h_step_hyp_58400 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) (IsCombinatoricsGraphPropPred8 h n H L Y₀)))
      (mvpoly_poly_eq_lem_28 Rx (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀)) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨-, ⟨hu, core_arithmetic_eq_lem_15176, hh, hl⟩, hy⟩ := hω
    show (U ω, IsCombinatoricsGraphPropPred4 h n V₀ Y₀ ω, IsCombinatoricsGraphPropPred8 h n H L Y₀ ω) = (U ω', IsCombinatoricsGraphPropPred4 h n V₀ Y₀ ω', IsCombinatoricsGraphPropPred8 h n H L Y₀ ω')
    unfold IsCombinatoricsGraphPropPred4 IsCombinatoricsGraphPropPred8
    rw [hu, core_arithmetic_eq_lem_15176, hh, hl, hy]
  have matrix_linear_eq_lem_12938 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisMemPred14 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) (IsCombinatoricsGraphPropPred8 h n H L Y₀)))) :=
    convex_measure_iff_lem_102.2 ⟨h_step_hyp_21332, h_step_hyp_8994, h_step_hyp_14122.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) h_step_hyp_58400⟩
  have f1 : IsConvexMeasureEqPred184 U (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have f2 : IsConvexMeasureEqPred184 (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, core_arithmetic_eq_lem_15176, -, -⟩, hy⟩ := hω
    show IsCombinatoricsGraphPropPred4 h n V₀ Y₀ ω = IsCombinatoricsGraphPropPred4 h n V₀ Y₀ ω'
    unfold IsCombinatoricsGraphPropPred4
    rw [core_arithmetic_eq_lem_15176, hy]
  have linear_recurrence_eq_lem_228 : IsConvexMeasureEqPred184 (IsCombinatoricsGraphPropPred8 h n H L Y₀) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, -, hh, hl⟩, hy⟩ := hω
    show IsCombinatoricsGraphPropPred8 h n H L Y₀ ω = IsCombinatoricsGraphPropPred8 h n H L Y₀ ω'
    unfold IsCombinatoricsGraphPropPred8
    rw [hh, hl, hy]
  have core_arithmetic_le_lem_4728 : ∀ ω α, X ω α = IsArtinGaloisMemPred14 ω α + zmodDef_370 b (q α) (core_arithmetic_iff_lem_206 b (U ω α)) -
      zmodDef_370 b (q α) (π α * core_arithmetic_iff_lem_206 b (IsCombinatoricsGraphPropPred4 h n V₀ Y₀ ω α)) := by
    intro ω α
    simp only [h_eq_hyp_2662, IsCombinatoricsGraphPropPred22]
    abel
  have core_arithmetic_le_lem_2850 : ∀ ω α, X ω α = IsCombinatoricsGraphPropPred b q val_fld_1148 h n π IsArtinGaloisMemPred14 U V₀ ω α - zmodDef_370 b (q α) (π α * core_arithmetic_iff_lem_206 b (Y₀ ω α)) := by
    intro ω α
    simp only [h_eq_hyp_2662, IsCombinatoricsGraphPropPred, IsCombinatoricsGraphPropPred22]
    rw [combinatorics_graph_eq_lem_5758, mul_add, combinatorics_graph_eq_lem_3650]
    abel
  let e2 : ((∀ α, Γ α) × (((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × (∀ α, convexMeasureDef_696 D (h α ^ 2)) × (∀ α, convexMeasureDef_696 D (h α)) ×
      (∀ α, convexMeasureDef_696 D (n α))) × (∀ α, convexMeasureDef_696 D (n α)))) → ((∀ α, convexMeasureDef_696 D (q α)) ≃ (∀ α, convexMeasureDef_696 D (q α))) := fun p =>
    Equiv.addRight (fun α => zmodDef_370 b (q α) (π α * core_arithmetic_iff_lem_206 b (p.2.2 α)))
  obtain ⟨h_step_hyp_49382, h_step_hyp_53362⟩ := Indep.wittSubspaceDef_454 hX h_step_hyp_24612 e2
  have h_eq_hyp_7522 : (fun ω => e2 (mvpoly_poly_eq_lem_28 Rx (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀) ω) (X ω)) =
      IsCombinatoricsGraphPropPred b q val_fld_1148 h n π IsArtinGaloisMemPred14 U V₀ := by
    funext ω α
    simp only [e2, Equiv.coe_addRight, Pi.add_apply]
    rw [core_arithmetic_le_lem_2850 ω α]
    exact sub_add_cancel _ _
  rw [h_eq_hyp_7522] at h_step_hyp_49382 h_step_hyp_53362
  have h_step_hyp_902 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred b q val_fld_1148 h n π IsArtinGaloisMemPred14 U V₀) (mvpoly_poly_eq_lem_28 Rx (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀))) :=
    convex_measure_iff_lem_102.2 ⟨h_step_hyp_49382, h_step_hyp_38860, h_step_hyp_53362⟩
  let matrix_linear_eq_lem_9940 : ((∀ α, convexMeasureDef_696 D (q α)) × (∀ α, Γ α) × (((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × (∀ α, convexMeasureDef_696 D (h α ^ 2)) ×
      (∀ α, convexMeasureDef_696 D (h α)) × (∀ α, convexMeasureDef_696 D (n α))) × (∀ α, convexMeasureDef_696 D (n α)))) ≃
      ((∀ α, (convexMeasureDef_696 D (q α) × convexMeasureDef_696 D (n α)) × Γ α) × ((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × (∀ α, convexMeasureDef_696 D (h α ^ 2)) ×
      (∀ α, convexMeasureDef_696 D (h α)) × (∀ α, convexMeasureDef_696 D (n α)))) :=
    { toFun := fun p => (fun α => ((p.1 α, p.2.2.2 α), p.2.1 α), p.2.2.1)
      invFun := fun p => (fun α => (p.1 α).1.1, fun α => (p.1 α).2, p.2, fun α => (p.1 α).1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have matrix_linear_eq_lem_12148 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_902 matrix_linear_eq_lem_9940
  have hF : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisMemPred14 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred8 h n H L Y₀) (IsCombinatoricsGraphPropPred4 h n V₀ Y₀)))) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 matrix_linear_eq_lem_12938 (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm _ _)))
  let φ : ((∀ α, convexMeasureDef_696 D (q α)) × (∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × (∀ α, convexMeasureDef_696 D (h α * n α)) ×
      (∀ α, convexMeasureDef_696 D (n α * h α ^ 2))) ≃
      ((∀ α, convexMeasureDef_696 D (q α)) × (∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × (∀ α, convexMeasureDef_696 D (h α * n α)) ×
      (∀ α, convexMeasureDef_696 D (n α * h α ^ 2))) :=
    { toFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      invFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j - (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      left_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp
      right_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp }
  have hF' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisMemPred14 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 (IsCombinatoricsGraphPropPred8 h n H L Y₀)
      (IsCombinatoricsGraphPropPred18 h n (IsCombinatoricsGraphPropPred4 h n V₀ Y₀) (IsCombinatoricsGraphPropPred8 h n H L Y₀))))) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hF φ
  obtain ⟨g, hg⟩ := conj' hF.1 hF'.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hF hF')
  refine ⟨Y₀, c1, c2, matrix_linear_eq_lem_12938, f1, f2, linear_recurrence_eq_lem_228, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, matrix_linear_eq_lem_12148, g, ?_, ?_, ?_, ?_⟩
  · funext ω
    exact congrArg Prod.fst (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.2) (congrFun hg ω)

end AnalyticZeroFree.Field
