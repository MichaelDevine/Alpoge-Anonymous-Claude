module

public import Proofs.General.AuxModule46

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

variable {ι : Type} [Fintype ι]

def auxDef_5545 (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem aux_le_lem_6035 (f : ι → ℝ) : 0 ≤ auxDef_5545 f := Real.sqrt_nonneg _

theorem aux_eq_lem_346 (f : ι → ℝ) : auxDef_5545 f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem aux_le_lem_2893 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : auxDef_5545 f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem aux_le_lem_7732 {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : auxDef_5545 f ≤ auxDef_5545 g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)

theorem aux_eq_lem_5747 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : auxDef_5545 (fun _ : ι => c) = c := by
  rw [auxDef_5545, Fintype.expect_const, Real.sqrt_sq hc]

theorem aux_eq_lem_12743 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : auxDef_5545 (fun i => c * f i) = c * auxDef_5545 f := by
  simp only [auxDef_5545, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem aux_le_lem_3154 (f g : ι → ℝ) : auxDef_5545 (fun i => f i + g i) ≤ auxDef_5545 f + auxDef_5545 g := by
  refine aux_le_lem_2893 (add_nonneg (aux_le_lem_6035 f) (aux_le_lem_6035 g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ auxDef_5545 f * auxDef_5545 g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (aux_le_lem_6035 f) (aux_le_lem_6035 g))).2
    rw [mul_pow, aux_eq_lem_346, aux_eq_lem_346]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, aux_eq_lem_346]
  linarith

theorem aux_le_lem_10492 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : auxDef_5545 f ≤ auxDef_5545 g + (c + auxDef_5545 e) :=
  calc auxDef_5545 f ≤ auxDef_5545 fun i => g i + (c + e i) := aux_le_lem_7732 h₀ h
    _ ≤ auxDef_5545 g + auxDef_5545 fun i => c + e i := aux_le_lem_3154 _ _
    _ ≤ auxDef_5545 g + (auxDef_5545 (fun _ : ι => c) + auxDef_5545 e) := by gcongr; exact aux_le_lem_3154 _ _
    _ = auxDef_5545 g + (c + auxDef_5545 e) := by rw [aux_eq_lem_5747 hc]

end aux_sym_4249.aux_sym_1256.AuxNs4126
