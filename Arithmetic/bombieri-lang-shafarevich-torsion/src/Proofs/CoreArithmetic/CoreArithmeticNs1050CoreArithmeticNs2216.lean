module

public import Proofs.CoreArithmetic.CoreArithmeticNs1050CoreArithmeticEq
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.CoreArithmeticNs1050
open Polynomial
open scoped NNReal

variable {N : Type*} [Field N] (w : Valuation N ℝ≥0)

abbrev CoreArithmeticNs2216 := IsLocalRing.ResidueField ↥w.valuationSubring

def reduce (x : N) : CoreArithmeticNs2216 w :=
  if h : w x ≤ 1 then IsLocalRing.residue _ ⟨x, (w.mem_valuationSubring_iff x).2 h⟩ else 0

variable {w}

theorem core_arithmetic_eq_lem_24928 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x + y) = reduce w x + reduce w y := by
  unfold reduce
  rw [dite_eq_left (w.map_add_le hx hy), dite_eq_left hx, dite_eq_left hy, ← map_add]
  rfl

theorem matrix_linear_mem_of_mvpoly_poly_lem_108 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x * y) = reduce w x * reduce w y := by
  have hxy : w (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  unfold reduce
  rw [dite_eq_left hxy, dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

theorem val_sum_le_lem_14 : reduce w (1 : N) = 1 := by
  unfold reduce
  rw [dite_eq_left (by simp), ← map_one (IsLocalRing.residue w.valuationSubring)]
  rfl

theorem sum_mem_lem_1574 {ι : Type*} (s : Finset ι) (f : ι → N) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    reduce w (∑ i ∈ s, f i) = ∑ i ∈ s, reduce w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold reduce
    rw [Finset.sum_empty, Finset.sum_empty, dite_eq_left (by simp)]
    exact map_zero (IsLocalRing.residue w.valuationSubring)
  | insert a s convex_measure_prop_lem_1812 ih =>
    have hs : ∀ i ∈ s, w (f i) ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert convex_measure_prop_lem_1812, Finset.sum_insert convex_measure_prop_lem_1812,
      core_arithmetic_eq_lem_24928 (h a (Finset.mem_insert_self a s)) (w.map_sum_le hs), ih hs]

theorem mvpoly_poly_val_iff_lem_4 {x : N} (hx : w x ≤ 1) : reduce w x = 0 ↔ w x < 1 := by
  unfold reduce
  rw [dite_eq_left hx, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem core_arithmetic_eq_lem_18418 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x - y) = reduce w x - reduce w y := by
  rw [eq_sub_iff_add_eq, ← core_arithmetic_eq_lem_24928 (w.map_sub_le hx hy) hy, sub_add_cancel]

theorem core_arithmetic_iff_lem_520 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w x = reduce w y ↔ w (x - y) < 1 := by
  rw [← sub_eq_zero, ← core_arithmetic_eq_lem_18418 hx hy, mvpoly_poly_val_iff_lem_4 (w.map_sub_le hx hy)]

variable {E : Type*} [Field E] [Algebra E N]

variable (E w) in
private def coreArithmeticDef_2868 : Submonoid N where
  carrier := {x | w x ≤ 1 ∧ ∀ ι ∈ val_lt_lem_298 E w, ι x = x}
  one_mem' := ⟨by simp, fun ι _ => map_one ι⟩
  mul_mem' {x y} hx hy := by
    refine ⟨?_, fun ι hι => ?_⟩
    · rw [map_mul]; exact mul_le_one' hx.1 hy.1
    · rw [map_mul, hx.2 ι hι, hy.2 ι hι]

private def coreArithmeticDef_468 (q : coreArithmeticDef_1748 E w) : coreArithmeticDef_2868 (E := E) (w := w) →* CoreArithmeticNs2216 w where
  toFun x := reduce w (coreArithmeticDef_888 E w q x)
  map_one' := by simp only [OneMemClass.coe_one, map_one]; exact val_sum_le_lem_14
  map_mul' x y := by
    simp only [Submonoid.coe_mul, map_mul]
    rw [matrix_linear_mem_of_mvpoly_poly_lem_108] <;> rw [core_arithmetic_mem_lem_606 q]
    exacts [x.2.1, y.2.1]

variable [FiniteDimensional E N]

private theorem inj_prop_lem_112 :
    Function.Injective (coreArithmeticDef_468 (E := E) (w := w)) := by
  intro q q' h_step_hyp_62604
  set σ := coreArithmeticDef_888 E w q
  set σ' := coreArithmeticDef_888 E w q'
  have hσ : σ ∈ sum_eq_lem_1494 E w := core_arithmetic_mem_lem_606 q
  have hσ' : σ' ∈ sum_eq_lem_1494 E w := core_arithmetic_mem_lem_606 q'
  have hτ : σ⁻¹ * σ' ∈ val_lt_lem_298 E w := by
    refine core_arithmetic_mem_lem_706 (mul_mem (inv_mem hσ) hσ') fun x hx hxI => ?_
    have h_step_hyp_26672 : reduce w (σ x) = reduce w (σ' x) :=
      DFunLike.congr_fun h_step_hyp_62604 ⟨x, hx, hxI⟩
    rw [core_arithmetic_iff_lem_520 (by rw [hσ]; exact hx) (by rw [hσ']; exact hx)] at h_step_hyp_26672
    have hx' : x = σ⁻¹ (σ x) := (AlgEquiv.symm_apply_apply σ x).symm
    calc w ((σ⁻¹ * σ') x - x) = w (σ⁻¹ (σ' x - σ x)) := by
          congr 1
          rw [map_sub σ⁻¹, AlgEquiv.mul_apply, ← hx']
      _ = w (σ x - σ' x) := by rw [inv_mem hσ, Valuation.map_sub_swap]
      _ < 1 := h_step_hyp_26672
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  exact hτ


theorem sum_exists_of_matrix_det_lem_2 (t : coreArithmeticDef_1748 E w → CoreArithmeticNs2216 w) (ht : t ≠ 0) :
    ∃ x, w x ≤ 1 ∧ (∀ ι ∈ val_lt_lem_298 E w, ι x = x) ∧
      ∑ q, t q * reduce w (coreArithmeticDef_888 E w q x) ≠ 0 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hind := (linearIndependent_monoidHom (coreArithmeticDef_2868 (E := E) (w := w)) (CoreArithmeticNs2216 w)).comp _
    inj_prop_lem_112
  refine ht (funext fun q => Fintype.linearIndependent_iff.1 hind t (funext fun x => ?_) q)
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact coeff_ne_zero_of_val_lem x.1 x.2.1 x.2.2

theorem core_arithmetic_exists_lem_512 {y : N} (hy : ∀ ι ∈ val_lt_lem_298 E w, ι y = y) :
    ∃ z, (∀ ρ ∈ sum_eq_lem_1494 E w, ρ z = z) ∧ w z = w y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, fun ρ _ => map_zero ρ, rfl⟩
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy0
  have zmodDef_48 : ∀ q, w (coreArithmeticDef_888 E w q y / y) = 1 := fun q => by
    rw [map_div₀, core_arithmetic_mem_lem_606 q, div_self hwy]
  set t : coreArithmeticDef_1748 E w → CoreArithmeticNs2216 w := fun q => reduce w (coreArithmeticDef_888 E w q y / y)
  have ht : t ≠ 0 := fun h => by
    have h1 := congr_fun h (QuotientGroup.mk 1)
    simp only [t, Pi.zero_apply] at h1
    rw [mvpoly_poly_val_iff_lem_4 (zmodDef_48 _).le, zmodDef_48 _] at h1
    exact lt_irrefl _ h1
  obtain ⟨x, hx, hxI, hsum⟩ := sum_exists_of_matrix_det_lem_2 t ht
  have hyx : ∀ ι ∈ val_lt_lem_298 E w, ι (y * x) = y * x := fun ι hι => by
    rw [map_mul, hy ι hι, hxI ι hι]
  refine ⟨trace E w (y * x), fun ρ hρ => core_arithmetic_eq_lem_17714 hyx hρ, ?_⟩
  have h_abs_hyp_36 : ∀ q ∈ (Finset.univ : Finset (coreArithmeticDef_1748 E w)),
      w (coreArithmeticDef_888 E w q y / y * coreArithmeticDef_888 E w q x) ≤ 1 := fun q _ => by
    rw [map_mul, zmodDef_48 q, one_mul, core_arithmetic_mem_lem_606 q]; exact hx
  have log_height_le_lem_26 : trace E w (y * x) / y = ∑ q, coreArithmeticDef_888 E w q y / y * coreArithmeticDef_888 E w q x := by
    simp only [trace, map_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hle : w (trace E w (y * x) / y) ≤ 1 := by rw [log_height_le_lem_26]; exact w.map_sum_le h_abs_hyp_36
  have h_step_hyp_26672 : reduce w (trace E w (y * x) / y) ≠ 0 := by
    rw [log_height_le_lem_26, sum_mem_lem_1574 _ _ h_abs_hyp_36]
    refine fun h => hsum ?_
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [matrix_linear_mem_of_mvpoly_poly_lem_108 (zmodDef_48 q).le (by rw [core_arithmetic_mem_lem_606 q]; exact hx)]
  have matrix_linear_le_lem_796 : w (trace E w (y * x) / y) = 1 :=
    le_antisymm hle (not_lt.1 fun h => h_step_hyp_26672 ((mvpoly_poly_val_iff_lem_4 hle).2 h))
  rwa [map_div₀, div_eq_one_iff_eq hwy] at matrix_linear_le_lem_796

theorem sum_exists_lem_332 {c : N} (h_mem_hyp_3966 : ∀ ι ∈ val_lt_lem_298 E w, ι c = c)
    (h_step_hyp_41072 : ∀ ρ ∈ sum_eq_lem_1494 E w, w (ρ c - c) < 1) :
    ∃ z, (∀ ρ ∈ sum_eq_lem_1494 E w, ρ z = z) ∧ w (z - c) < 1 := by
  have ht : (fun _ => 1 : coreArithmeticDef_1748 E w → CoreArithmeticNs2216 w) ≠ 0 := fun h => by
    simpa using congr_fun h (QuotientGroup.mk 1)
  obtain ⟨u, hu, h_mem_hyp_2442, hsum⟩ := sum_exists_of_matrix_det_lem_2 _ ht
  have h_abs_hyp_36 : ∀ q ∈ (Finset.univ : Finset (coreArithmeticDef_1748 E w)), w (coreArithmeticDef_888 E w q u) ≤ 1 :=
    fun q _ => by rw [core_arithmetic_mem_lem_606 q]; exact hu
  have hle : w (trace E w u) ≤ 1 := w.map_sum_le h_abs_hyp_36
  have h_step_hyp_26672 : reduce w (trace E w u) ≠ 0 := by
    rw [trace, sum_mem_lem_1574 _ _ h_abs_hyp_36]
    simpa only [one_mul] using hsum
  have matrix_linear_le_lem_796 : w (trace E w u) = 1 :=
    le_antisymm hle (not_lt.1 fun h => h_step_hyp_26672 ((mvpoly_poly_val_iff_lem_4 hle).2 h))
  have hT : trace E w u ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [matrix_linear_le_lem_796]; exact one_ne_zero)
  have hcu : ∀ ι ∈ val_lt_lem_298 E w, ι (c * u) = c * u := fun ι hι => by
    rw [map_mul, h_mem_hyp_3966 ι hι, h_mem_hyp_2442 ι hι]
  refine ⟨trace E w (c * u) / trace E w u, fun ρ hρ => ?_, ?_⟩
  · rw [map_div₀, core_arithmetic_eq_lem_17714 hcu hρ, core_arithmetic_eq_lem_17714 h_mem_hyp_2442 hρ]
  have hdiff : trace E w (c * u) / trace E w u - c =
      (∑ q, (coreArithmeticDef_888 E w q c - c) * coreArithmeticDef_888 E w q u) / trace E w u := by
    have hsum' : ∑ q, (coreArithmeticDef_888 E w q c - c) * coreArithmeticDef_888 E w q u =
        trace E w (c * u) - c * trace E w u := by
      simp only [trace, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum', sub_div, mul_div_assoc, div_self hT, mul_one]
  rw [hdiff, map_div₀, matrix_linear_le_lem_796, div_one]
  refine w.map_sum_lt one_ne_zero fun q _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (by rw [core_arithmetic_mem_lem_606 q]; exact hu)).trans_lt
    (h_step_hyp_41072 _ (core_arithmetic_mem_lem_606 q))

end Arithmetic2.AbelianHeights.RelativeForm.CoreArithmeticNs1050
