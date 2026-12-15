module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.CoreArithmeticNs1050
open Polynomial
open scoped NNReal

variable (E : Type*) {N : Type*} [Field E] [Field N] [Algebra E N] (w : Valuation N ℝ≥0)

private theorem core_arithmetic_eq_lem_11182 (σ : N ≃ₐ[E] N) (z : N) : σ (σ⁻¹ z) = z := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

private theorem core_arithmetic_eq_lem_12586 (σ : N ≃ₐ[E] N) (z : N) : σ⁻¹ (σ z) = z := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

def sum_eq_lem_1494 : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | ∀ z, w (τ z) = w z}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [AlgEquiv.mul_apply, ha, hb]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [← ha, core_arithmetic_eq_lem_11182]

def val_lt_lem_298 : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | (∀ z, w (τ z) = w z) ∧ ∀ z, w z ≤ 1 → w (τ z - z) < 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [AlgEquiv.mul_apply, ha.1, hb.1], fun z hz => ?_⟩
    have hsum := w.map_add_lt (ha.2 (b z) ((hb.1 z).trans_le hz)) (hb.2 z hz)
    rwa [sub_add_sub_cancel] at hsum
  one_mem' := ⟨fun _ => rfl, fun _ _ => by simp⟩
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [← ha.1, core_arithmetic_eq_lem_11182], fun z hz => ?_⟩
    rw [← ha.1 (a⁻¹ z - z), map_sub a, core_arithmetic_eq_lem_11182, Valuation.map_sub_swap]
    exact ha.2 z hz

variable {E w}

theorem core_arithmetic_le_lem_5012 : val_lt_lem_298 E w ≤ sum_eq_lem_1494 E w := fun _ h => h.1

theorem core_arithmetic_mem_lem_1122 {σ ι : N ≃ₐ[E] N} (hσ : σ ∈ sum_eq_lem_1494 E w) (hι : ι ∈ val_lt_lem_298 E w) :
    σ⁻¹ * ι * σ ∈ val_lt_lem_298 E w := by
  have hD : σ⁻¹ * ι * σ ∈ sum_eq_lem_1494 E w :=
    (sum_eq_lem_1494 E w).mul_mem ((sum_eq_lem_1494 E w).mul_mem ((sum_eq_lem_1494 E w).inv_mem hσ) (core_arithmetic_le_lem_5012 hι)) hσ
  have hinv : ∀ y, w (σ⁻¹ y) = w y := (sum_eq_lem_1494 E w).inv_mem hσ
  refine ⟨hD, fun z hz => ?_⟩
  calc w ((σ⁻¹ * ι * σ) z - z) = w (σ⁻¹ (ι (σ z) - σ z)) := by
        rw [map_sub σ⁻¹, core_arithmetic_eq_lem_12586]; rfl
    _ = w (ι (σ z) - σ z) := hinv _
    _ < 1 := hι.2 _ ((hσ z).trans_le hz)

theorem core_arithmetic_mem_lem_238 {x : N} (hx : ∀ ι ∈ val_lt_lem_298 E w, ι x = x) {σ : N ≃ₐ[E] N}
    (hσ : σ ∈ sum_eq_lem_1494 E w) : ∀ ι ∈ val_lt_lem_298 E w, ι (σ x) = σ x := by
  intro ι hι
  calc ι (σ x) = σ ((σ⁻¹ * ι * σ) x) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, core_arithmetic_eq_lem_11182]
    _ = σ x := by rw [hx _ (core_arithmetic_mem_lem_1122 hσ hι)]

variable (E w)

abbrev coreArithmeticDef_1748 := ↥(sum_eq_lem_1494 E w) ⧸ (val_lt_lem_298 E w).subgroupOf (sum_eq_lem_1494 E w)

def coreArithmeticDef_888 (q : coreArithmeticDef_1748 E w) : N ≃ₐ[E] N := (Quotient.out q : sum_eq_lem_1494 E w)

variable {E w}

theorem core_arithmetic_mem_lem_606 (q : coreArithmeticDef_1748 E w) : coreArithmeticDef_888 E w q ∈ sum_eq_lem_1494 E w := (Quotient.out q).2

theorem core_arithmetic_eq_lem_21048 {σ : N ≃ₐ[E] N} (hσ : σ ∈ sum_eq_lem_1494 E w) {x : N}
    (hx : ∀ ι ∈ val_lt_lem_298 E w, ι x = x) : coreArithmeticDef_888 E w (QuotientGroup.mk ⟨σ, hσ⟩) x = σ x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((val_lt_lem_298 E w).subgroupOf (sum_eq_lem_1494 E w))
    (⟨σ, hσ⟩ : sum_eq_lem_1494 E w)
  rw [coreArithmeticDef_888, hh, Subgroup.coe_mul, AlgEquiv.mul_apply, hx _ (Subgroup.mem_subgroupOf.1 h.2)]

theorem core_arithmetic_eq_lem_5358 {ρ : N ≃ₐ[E] N} (hρ : ρ ∈ sum_eq_lem_1494 E w) (q : coreArithmeticDef_1748 E w) {x : N}
    (hx : ∀ ι ∈ val_lt_lem_298 E w, ι x = x) :
    ρ (coreArithmeticDef_888 E w q x) = coreArithmeticDef_888 E w ((⟨ρ, hρ⟩ : sum_eq_lem_1494 E w) • q) x := by
  have key : ∀ g : sum_eq_lem_1494 E w, coreArithmeticDef_888 E w (QuotientGroup.mk g) x = (g : N ≃ₐ[E] N) x :=
    fun g => core_arithmetic_eq_lem_21048 g.2 hx
  conv_rhs => rw [← QuotientGroup.out_eq' q, MulAction.Quotient.smul_mk, key]
  rfl

variable [FiniteDimensional E N]

theorem core_arithmetic_mem_lem_706 {τ : N ≃ₐ[E] N} (hτ : τ ∈ sum_eq_lem_1494 E w)
    (h : ∀ x, w x ≤ 1 → (∀ ι ∈ val_lt_lem_298 E w, ι x = x) → w (τ x - x) < 1) : τ ∈ val_lt_lem_298 E w := by
  classical
  refine ⟨hτ, fun x hx => ?_⟩
  let root : val_lt_lem_298 E w → w.valuationSubring := fun ι =>
    ⟨(ι : N ≃ₐ[E] N) x, (w.mem_valuationSubring_iff _).2 ((ι.2.1 x).trans_le hx)⟩
  let P : N[X] := (∏ ι : val_lt_lem_298 E w, (X - C (root ι))).map w.valuationSubring.subtype
  have hP : P = ∏ ι : val_lt_lem_298 E w, (X - C ((ι : N ≃ₐ[E] N) x)) := by
    simp [P, root, Polynomial.map_prod]
  have hbound : ∀ k, w (P.coeff k) ≤ 1 := fun k => by
    rw [Polynomial.coeff_map]
    exact (w.mem_valuationSubring_iff _).1 (Subtype.prop _)
  have hfix : ∀ k, ∀ ι ∈ val_lt_lem_298 E w, ι (P.coeff k) = P.coeff k := by
    intro k ι hι
    have mvpoly_poly_coeff_eq_lem_106 : P.map (ι : N →+* N) = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨ι, hι⟩ : val_lt_lem_298 E w)) _ _ (fun _ => rfl)
    simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff k) mvpoly_poly_coeff_eq_lem_106
  have witt_subspace_eq_zero_lem_174 : P.eval x = 0 := by
    rw [hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  have h_step_hyp_2630 : w (τ x) ≤ 1 := (hτ x).trans_le hx
  have h_step_hyp_40788 : (P.map (τ : N →+* N)).eval (τ x) = 0 := by
    rw [Polynomial.eval_map, show τ x = (τ : N →+* N) x from rfl, Polynomial.eval₂_at_apply,
      witt_subspace_eq_zero_lem_174, map_zero]
  have h_step_hyp_47216 : w (P.eval (τ x)) < 1 := by
    have e1 := Polynomial.eval_eq_sum_range' (p := P) (n := P.natDegree + 1) (by omega) (τ x)
    have e2 := Polynomial.eval_eq_sum_range' (p := P.map (τ : N →+* N)) (n := P.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le) (τ x)
    have hdiff : P.eval (τ x) = ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i - τ (P.coeff i)) * τ x ^ i := by
      calc P.eval (τ x) = P.eval (τ x) - (P.map (τ : N →+* N)).eval (τ x) := by
            rw [h_step_hyp_40788, sub_zero]
        _ = _ := by
            rw [e1, e2, ← Finset.sum_sub_distrib]
            simp only [Polynomial.coeff_map, RingHom.coe_coe, sub_mul]
    rw [hdiff]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le h_step_hyp_2630)).trans_lt
      (h _ (hbound i) (hfix i))
  have mvpoly_poly_tot_deg_le_lem_206 : P.eval (τ x) = ∏ ι : val_lt_lem_298 E w, (τ x - (ι : N ≃ₐ[E] N) x) := by
    rw [hP, Polynomial.eval_prod]
    simp
  obtain ⟨ι, hι⟩ : ∃ ι : val_lt_lem_298 E w, w (τ x - (ι : N ≃ₐ[E] N) x) < 1 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    rw [mvpoly_poly_tot_deg_le_lem_206, map_prod] at h_step_hyp_47216
    exact (Finset.one_le_prod fun i _ => core_arithmetic_eq_lem_7230 i).not_gt h_step_hyp_47216
  have hsum := w.map_add_lt hι (ι.2.2 x hx)
  rwa [sub_add_sub_cancel] at hsum

instance : Fintype (coreArithmeticDef_1748 E w) := Fintype.ofFinite _

variable (E w) in
def trace (x : N) : N := ∑ q : coreArithmeticDef_1748 E w, coreArithmeticDef_888 E w q x

theorem core_arithmetic_eq_lem_17714 {x : N} (hx : ∀ ι ∈ val_lt_lem_298 E w, ι x = x) {ρ : N ≃ₐ[E] N}
    (hρ : ρ ∈ sum_eq_lem_1494 E w) : ρ (trace E w x) = trace E w x := by
  rw [trace, map_sum]
  simp_rw [core_arithmetic_eq_lem_5358 hρ _ hx]
  exact Fintype.sum_bijective _ (MulAction.bijective (⟨ρ, hρ⟩ : sum_eq_lem_1494 E w)) _ _ (fun _ => rfl)

end Arithmetic2.AbelianHeights.RelativeForm.CoreArithmeticNs1050
