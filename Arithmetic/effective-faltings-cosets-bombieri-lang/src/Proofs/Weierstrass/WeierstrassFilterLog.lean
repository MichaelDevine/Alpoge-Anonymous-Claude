module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

@[expose] public section

namespace AuxNs3019

open Filter Topology

noncomputable def weierstrassFilterDef_2 {W : WeierstrassCurve ℚ} (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m

def weierstrassLogDef_3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ weierstrassFilterDef_2 P

def auxDef_5594 : Prop := auxDef_9751 → weierstrassLogDef_3

def weierstrassDef_46 : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    ∃ e : W.toAffine.Point ≃+ (C • W).toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (C • W).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h'

def weierstrassLogDef_2 : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∃ A B : ℤ, aux_sym_2112 A B ≠ 0 ∧ aux_sym_1463 A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(aux_sym_2112 A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ auxDef_2138 A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (weierstrassDef_71 A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def auxDef_1182 : Prop := weierstrassDef_67 → weierstrassDef_46 → weierstrassLogDef_2

def auxDef_4639 : Prop :=
  ∀ a b : ℚ, a ≠ 0 → ∃ C : ℝ, ∀ x : ℚ, |Height.logHeight₁ (a * x + b) - Height.logHeight₁ x| ≤ C

def auxDef_1507 : Prop :=
  auxDef_12976 → weierstrassLogDef_2 → auxDef_10552 → auxDef_4639 → weierstrassLogDef_3

theorem aux_lem_24523 (hL : auxDef_347) (hS : auxDef_1182)
    (hM : weierstrassDef_67) (hV : weierstrassDef_46) (hH : auxDef_10552)
    (hA : auxDef_4639) (hC : auxDef_1507) : auxDef_5594 :=
  fun h_step_7039 ↦ hC (hL h_step_7039) (hS hM hV) hH hA

end AuxNs3019
