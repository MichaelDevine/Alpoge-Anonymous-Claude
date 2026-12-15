module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixSumZmod
import Proofs.CoreArithmetic.MatrixLinearNs12MatrixEq868
import Proofs.CombinatoricsGraph.MatrixLinearNs12CardEqZero
import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart19

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix
open scoped MatrixGroups

namespace MatrixLinearCubeNs

section CoreArithmeticNs2216

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)

def valPrimeDef : Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    have ha' : v a ≤ 1 := ha
    have hb' : v b ≤ 1 := hb
    show v (a * b) ≤ 1
    rw [map_mul]
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (core_arithmetic_eq_lem_15176 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def core_arithmetic_eq_lem_190 : Ideal (valPrimeDef v core_arithmetic_eq_lem_15176) where
  carrier := {a | v a < 1}
  add_mem' {a b} ha hb := (core_arithmetic_eq_lem_15176 a b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    have ha' : v (a : L) < 1 := ha
    show v ((c : L) * a) < 1
    rw [map_mul]
    calc v c * v a ≤ 1 * v a := mul_le_mul_of_nonneg_right c.2 (v.nonneg _)
      _ < 1 := by rwa [one_mul]

theorem ideal_lt_lem_18 : (core_arithmetic_eq_lem_190 v core_arithmetic_eq_lem_15176).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun I x hle hx hxI => ?_⟩
  · have h1 : v ((1 : valPrimeDef v core_arithmetic_eq_lem_15176) : L) < 1 := h
    simp at h1
  · have hx1 : v (x : L) = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : (x : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at hx1
      exact zero_ne_one hx1
    have hinv : (x : L)⁻¹ ∈ valPrimeDef v core_arithmetic_eq_lem_15176 := by
      show v (x : L)⁻¹ ≤ 1
      rw [map_inv₀, hx1, inv_one]
    have h1 : (1 : valPrimeDef v core_arithmetic_eq_lem_15176) = ⟨(x : L)⁻¹, hinv⟩ * x :=
      Subtype.ext (by simp [hx0])
    rw [h1]
    exact I.mul_mem_left _ hxI

instance : (core_arithmetic_eq_lem_190 v core_arithmetic_eq_lem_15176).IsMaximal := ideal_lt_lem_18 v core_arithmetic_eq_lem_15176

abbrev combinatoricsGraphDef_30 : Type := valPrimeDef v core_arithmetic_eq_lem_15176 ⧸ core_arithmetic_eq_lem_190 v core_arithmetic_eq_lem_15176

noncomputable instance : Field (combinatoricsGraphDef_30 v core_arithmetic_eq_lem_15176) := Ideal.Quotient.field _

noncomputable def convex_measure_prop_lem_12 : Subring ℂ := (valPrimeDef v core_arithmetic_eq_lem_15176).map L.subtype

theorem artin_galois_mem_lem_12 {z : ℂ} : z ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 ↔ ∃ a : L, v a ≤ 1 ∧ (a : ℂ) = z := by
  simp only [convex_measure_prop_lem_12, Subring.mem_map]
  rfl

noncomputable def idealInjDef_2 : convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 →+* combinatoricsGraphDef_30 v core_arithmetic_eq_lem_15176 :=
  (Ideal.Quotient.mk (core_arithmetic_eq_lem_190 v core_arithmetic_eq_lem_15176)).comp
    ((valPrimeDef v core_arithmetic_eq_lem_15176).equivMapOfInjective L.subtype Subtype.val_injective).symm.toRingHom

noncomputable def reduce (z : ℂ) : combinatoricsGraphDef_30 v core_arithmetic_eq_lem_15176 := by
  classical
  exact if h : z ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 then idealInjDef_2 v core_arithmetic_eq_lem_15176 ⟨z, h⟩ else 0

theorem core_arithmetic_eq_lem_694 {z : ℂ} (h : z ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176) : reduce v core_arithmetic_eq_lem_15176 z = idealInjDef_2 v core_arithmetic_eq_lem_15176 ⟨z, h⟩ := by
  simp [reduce, h]

theorem core_arithmetic_eq_lem_24928 {z w : ℂ} (hz : z ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176) (hw : w ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176) :
    reduce v core_arithmetic_eq_lem_15176 (z + w) = reduce v core_arithmetic_eq_lem_15176 z + reduce v core_arithmetic_eq_lem_15176 w := by
  rw [core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 (add_mem hz hw), core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 hz, core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 hw, ← map_add]
  rfl

theorem matrix_linear_mem_of_mvpoly_poly_lem_108 {z w : ℂ} (hz : z ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176) (hw : w ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176) :
    reduce v core_arithmetic_eq_lem_15176 (z * w) = reduce v core_arithmetic_eq_lem_15176 z * reduce v core_arithmetic_eq_lem_15176 w := by
  rw [core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 (mul_mem hz hw), core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 hz, core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 hw, ← map_mul]
  rfl

theorem val_sum_le_lem_14 : reduce v core_arithmetic_eq_lem_15176 1 = 1 := by
  rw [core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 (one_mem _), ← map_one (idealInjDef_2 v core_arithmetic_eq_lem_15176)]
  rfl

theorem matrix_linear_eq_zero_lem_402 : reduce v core_arithmetic_eq_lem_15176 0 = 0 := by
  rw [core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 (zero_mem _), ← map_zero (idealInjDef_2 v core_arithmetic_eq_lem_15176)]
  rfl

theorem sum_mem_lem_218 (m : ℕ) : reduce v core_arithmetic_eq_lem_15176 (m : ℂ) = m := by
  rw [core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 (natCast_mem _ m), ← map_natCast (idealInjDef_2 v core_arithmetic_eq_lem_15176) m]
  rfl

theorem sum_mem_lem_1574 {ι : Type*} (t : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ t, f i ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176) :
    reduce v core_arithmetic_eq_lem_15176 (∑ i ∈ t, f i) = ∑ i ∈ t, reduce v core_arithmetic_eq_lem_15176 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [matrix_linear_eq_zero_lem_402]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      core_arithmetic_eq_lem_24928 v core_arithmetic_eq_lem_15176 (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem val_eq_lem_346 {a : L} (ha : v a ≤ 1) :
    reduce v core_arithmetic_eq_lem_15176 (a : ℂ) = Ideal.Quotient.mk (core_arithmetic_eq_lem_190 v core_arithmetic_eq_lem_15176) ⟨a, ha⟩ := by
  have hm : (a : ℂ) ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 := (artin_galois_mem_lem_12 v core_arithmetic_eq_lem_15176).2 ⟨a, ha, rfl⟩
  rw [core_arithmetic_eq_lem_694 v core_arithmetic_eq_lem_15176 hm]
  have he : ((valPrimeDef v core_arithmetic_eq_lem_15176).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩ =
      ⟨a, ha⟩ := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.mk _
    (((valPrimeDef v core_arithmetic_eq_lem_15176).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩) = _
  rw [he]

theorem artin_galois_ne_zero_lem_662 {a : L} (ha : v a = 1) : reduce v core_arithmetic_eq_lem_15176 (a : ℂ) ≠ 0 := by
  rw [val_eq_lem_346 v core_arithmetic_eq_lem_15176 ha.le, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have h1 : v a < 1 := h
  rw [ha] at h1
  exact lt_irrefl _ h1

theorem matrix_linear_eq_lem_7120 {z : ℂ} (hz : z ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176) (h : reduce v core_arithmetic_eq_lem_15176 z ≠ 0) :
    ∃ a : L, (a : ℂ) = z ∧ v a = 1 := by
  obtain ⟨a, ha, rfl⟩ := (artin_galois_mem_lem_12 v core_arithmetic_eq_lem_15176).1 hz
  refine ⟨a, rfl, le_antisymm ha (not_lt.mp fun hlt => h ?_)⟩
  rw [val_eq_lem_346 v core_arithmetic_eq_lem_15176 ha, Ideal.Quotient.eq_zero_iff_mem]
  exact hlt

end CoreArithmeticNs2216

section h_step_hyp_7736

variable {p : ℕ} [Fact p.Prime]

theorem zmod_ne_zero_lem_4 (s t : ZMod p) : primeZmodZmodDef_2 (s + t) = primeZmodZmodDef_2 s * primeZmodZmodDef_2 t := by
  simp only [primeZmodZmodDef_2, mul_add, AddChar.map_add_eq_mul]

theorem zmod_eq_lem_578 : primeZmodZmodDef_2 (0 : ZMod p) = 1 := by
  simp [primeZmodZmodDef_2]

theorem matrix_linear_eq_of_zmod_lem_44 {L : Subfield ℂ} (v : AbsoluteValue L ℝ)
    (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    ∃ a : L, (a : ℂ) = primeZmodZmodDef_2 t ∧ v a = 1 := by
  set ζ : L := ⟨_, hζ⟩ with h_step_hyp_40152
  have deriv_coeff_nat_deg_le_lem_6 : ζ ^ p = 1 := by
    apply Subtype.ext
    simp only [h_step_hyp_40152, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hv1 : v ζ = 1 := by
    have h : v ζ ^ p = 1 := by rw [← map_pow, deriv_coeff_nat_deg_le_lem_6, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 h
  refine ⟨ζ ^ ((48 : ZMod p)⁻¹ * t).val, ?_, by rw [map_pow, hv1, one_pow]⟩
  simp only [h_step_hyp_40152, SubmonoidClass.coe_pow, primeZmodZmodDef_2]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem zmod_eq_zero_of_sum_lem_14 (h_le_hyp_4810 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, primeZmodZmodDef_2 t = 0 := by
  have coeff_ne_zero_of_val_lem : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero h_le_hyp_4810)
  simpa [AddChar.mulShift_apply, primeZmodZmodDef_2] using AddChar.sum_eq_zero_of_ne_one coeff_ne_zero_of_val_lem

end h_step_hyp_7736

def IsZmodZmodIffPred (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem card_le_lem_284 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (IsZmodZmodIffPred n).card ≤ 36 ∧ 0 < (IsZmodZmodIffPred n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem combinatorics_graph_iff_lem_196 {n : ℕ} {w : Fin 3 → ℤ} : w ∈ IsZmodZmodIffPred n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [IsZmodZmodIffPred, Fintype.mem_piFinset]

theorem zmod_iff_lem_86 {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (core_arithmetic_eq_lem_23628 : (6 : ℤ) ∣ ∑ i, w i) : w ∈ IsZmodZmodIffPred n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw core_arithmetic_eq_lem_23628
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine combinatorics_graph_iff_lem_196.2 ⟨fun i => ?_, hw, core_arithmetic_eq_lem_23628⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem combinatorics_graph_eq_of_zmod_lem_76 {p : ℕ} (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ IsZmodZmodIffPred n)
    (hw' : w' ∈ IsZmodZmodIffPred n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (combinatorics_graph_iff_lem_196.1 hw).1 i
  have b' := (combinatorics_graph_iff_lem_196.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem combinatorics_graph_eq_lem_2626 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ) {w : Fin 3 → ℤ}
    (hw : w ∈ IsZmodZmodIffPred n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, core_arithmetic_eq_lem_23628⟩ := combinatorics_graph_iff_lem_196.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using core_arithmetic_eq_lem_23628, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem sum_zmod_mem_of_prime_lem {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsCoprimeSumExistsPred2 n κ) (x : Fin 3 → ZMod p) :
    matrixSumZmodDef_2 n κ x = ∑ w ∈ IsZmodZmodIffPred n, if (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := by
  classical
  unfold matrixSumZmodDef_2
  have core_arithmetic_prop_lem_2620 : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), (κ w : ℂ)) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := fun w => finsum_eq_if
  simp_rw [core_arithmetic_prop_lem_2620]
  rw [finsum_eq_sum_of_support_subset (s := IsZmodZmodIffPred n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (combinatorics_graph_iff_lem_196.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, h_eq_hyp_8678⟩ := hw
    refine zmod_iff_lem_86 hn hsq ?_
    have h := hκ.1 w
    have coeff_ne_zero_of_val_lem : κ w ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast h_eq_hyp_8678)
    rw [h] at coeff_ne_zero_of_val_lem
    by_contra core_arithmetic_eq_lem_23628
    exact coeff_ne_zero_of_val_lem (ite_eq_right_iff.2 fun hc => absurd hc.1 core_arithmetic_eq_lem_23628)

section Cube

variable {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem sum_mem_of_zmod_lem_12 (hρ : IsMatrixZmodMatrixExistsPred2 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    matrixZmodDef_28 ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * φ y) *
      primeZmodZmodDef_2 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have val_fld_5594 : ρ g 0 0 = C := by rw [hC]; simp [zmod_eq_lem_578]
  unfold matrixZmodDef_28
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [val_fld_5594]
  simp only [hC, Fin.prod_univ_three]
  have key : primeZmodZmodDef_2 ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      primeZmodZmodDef_2 ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      primeZmodZmodDef_2 ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * primeZmodZmodDef_2 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← zmod_ne_zero_lem_4, ← zmod_ne_zero_lem_4, ← zmod_ne_zero_lem_4]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem combinatorics_graph_eq_zero_of_zmod_lem_4 (hρ : IsMatrixZmodMatrixExistsPred2 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    matrixZmodDef_28 ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold matrixZmodDef_28
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi),
      zero_mul]

theorem matrix_zmod_eq_lem_62 (φ : (Fin 3 → ZMod p) → ℂ) : matrixZmodDef_28 ρ 1 φ = φ := by
  classical
  funext x
  unfold matrixZmodDef_28
  rw [map_one, Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)]
  · simp [Matrix.one_apply_eq]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show (1 : Matrix (ZMod p) (ZMod p) ℂ) (x i) (y i) = 0 from Matrix.one_apply_ne hi), zero_mul]

theorem matrix_linear_ne_zero_of_zmod_lem_16 (hρ : IsMatrixZmodMatrixExistsPred2 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) : ρ g 0 0 ≠ 0 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  intro h0
  have val_fld_5594 : C = 0 := by rw [← h0, hC]; simp [zmod_eq_lem_578]
  have hz : ρ g = 0 := by
    ext x y
    rw [hC, val_fld_5594, zero_mul, Matrix.zero_apply]
  have h1 := hρ.1 g
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

end Cube

section CombinatoricsGraphNs400

variable {p : ℕ} [Fact p.Prime]

theorem polynomial_rings_ne_zero_lem_6 {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem combinatorics_graph_exists_of_matrix_zmod_lem_4 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_linear_mem_lem_1702 : J.trace = 0)
    (h_step_hyp_48100 : J 1 0 ≠ 0) : ∃ g ∈ matrixZmodMatrixDef_20 J, g 1 0 ≠ 0 := by
  classical
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at matrix_linear_mem_lem_1702
    linear_combination matrix_linear_mem_lem_1702
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast polynomial_rings_ne_zero_lem_6 (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast polynomial_rings_ne_zero_lem_6 (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    show M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, h_step_hyp_13094] <;> ring
  · show N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) h_step_hyp_48100)

theorem combinatorics_graph_le_lem_2 (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_linear_mem_lem_1702 : J.trace = 0)
    (diff_det_eq_of_matrix_lem_6 : J.det ≠ 0) (h_step_hyp_48100 : J 1 0 ≠ 0) {R : Finset SL(2, ZMod p)} (hR : R ⊆ matrixZmodMatrixDef_20 J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  classical
  refine le_trans (Finset.card_le_card ?_)
    (zmod_ne_zero_lem_72 p hp J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 h_step_hyp_48100 0 0 1 (by simp))
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hR hg.1, by simp [hg.2]⟩

end CombinatoricsGraphNs400

section Character

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {p : ℕ} [Fact p.Prime]

theorem zmod_mem_lem_54 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    primeZmodZmodDef_2 t ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 := by
  obtain ⟨a, ha, h1⟩ := matrix_linear_eq_of_zmod_lem_44 v hζ t
  exact (artin_galois_mem_lem_12 v core_arithmetic_eq_lem_15176).2 ⟨a, h1.le, ha⟩

noncomputable def IsFinPlaceIdealFinPlaceIffPred (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    AddChar (ZMod p) (combinatoricsGraphDef_30 v core_arithmetic_eq_lem_15176) where
  toFun t := reduce v core_arithmetic_eq_lem_15176 (primeZmodZmodDef_2 t)
  map_zero_eq_one' := by rw [zmod_eq_lem_578, val_sum_le_lem_14]
  map_add_eq_mul' a b := by
    rw [zmod_ne_zero_lem_4, matrix_linear_mem_of_mvpoly_poly_lem_108 v core_arithmetic_eq_lem_15176 (zmod_mem_lem_54 v core_arithmetic_eq_lem_15176 hζ a) (zmod_mem_lem_54 v core_arithmetic_eq_lem_15176 hζ b)]

theorem matrix_linear_eq_of_zmod_lem_150 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    IsFinPlaceIdealFinPlaceIffPred v core_arithmetic_eq_lem_15176 hζ t = reduce v core_arithmetic_eq_lem_15176 (primeZmodZmodDef_2 t) := rfl

end Character

end MatrixLinearCubeNs

open MatrixLinearCubeNs in
theorem matrix_linear_le_lem_1080 : MatrixLinearCubeNs := by
  intro h_step_hyp_38564 h_step_hyp_48952 p n s k _ κ ρ J R h L v h_step_hyp_50506 hθ hκ hρ matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 h_step_hyp_48100 hR core_arithmetic_eq_lem_15176 hζ h_step_hyp_45388
  classical
  have hp : 100 ≤ p := by
    have h1 := Corollaries.AbelianHeightsNs522.abelian_heights_le_lem_622 h_step_hyp_50506
    have h2 : (100 : ℝ) ≤ 2 ^ 200 := by norm_num
    exact_mod_cast h2.trans h1
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hθ.1
  have h_le_hyp_2446 : n ≤ 19 := by omega
  have h_le_hyp_4810 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast polynomial_rings_ne_zero_lem_6 (p := p) (m := 48) (by omega) (by omega)
  have hE : ∀ g x y, ρ g x y ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 := fun g x y => by
    obtain ⟨a, ha, hle, -⟩ := h_step_hyp_48952 p ρ L v (by omega) hρ core_arithmetic_eq_lem_15176 hζ h_step_hyp_45388 g x y
    exact (artin_galois_mem_lem_12 v core_arithmetic_eq_lem_15176).2 ⟨a, hle, ha⟩
  have h_le_hyp_7960 : ∀ t : ZMod p, primeZmodZmodDef_2 t ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 := zmod_mem_lem_54 v core_arithmetic_eq_lem_15176 hζ
  have h_step_hyp_36490 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176) →
      ∀ x, matrixZmodDef_28 ρ g φ x ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 :=
    fun g φ hφ x => sum_mem fun y _ => mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set e : (Fin 3 → ZMod p) → ℂ := matrixSumZmodDef_2 (p := p) n κ with he
  set V : Finset (Fin 3 → ZMod p) := (IsZmodZmodIffPred n).image fun w i => (w i : ZMod p)
  have h_mem_hyp_2164 : ∀ x, e x ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 := fun x => by
    rw [he, sum_zmod_mem_of_prime_lem h_le_hyp_2446 hκ x]
    exact sum_mem fun w _ => by split_ifs; exacts [intCast_mem _ _, zero_mem _]
  have h_step_hyp_13332 : ∀ x ∉ V, e x = 0 := fun x hx => by
    rw [he, sum_zmod_mem_of_prime_lem h_le_hyp_2446 hκ x]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have h_exists_hyp_312 : ∀ x ∈ V, ∃ a : L, (a : ℂ) = e x ∧ v a = 1 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [he, sum_zmod_mem_of_prime_lem h_le_hyp_2446 hκ, Finset.sum_eq_single w]
    · refine ⟨(κ w : L), by simp, ?_⟩
      rcases combinatorics_graph_eq_lem_2626 hκ hw with h1 | h1 <;> simp [h1]
    · intro w' hw' coeff_ne_zero_of_val_lem
      exact ite_eq_right_iff.2 fun hc => absurd (combinatorics_graph_eq_of_zmod_lem_76 (by omega) hw' hw hc) coeff_ne_zero_of_val_lem
    · intro hw'
      exact absurd hw hw'
  have h_eq_hyp_5874 : V.card ≤ 36 := Finset.card_image_le.trans (card_le_lem_284 hn).1
  have h_nonempty_hyp_18 : V.Nonempty := (Finset.card_pos.1 (card_le_lem_284 hn).2).image _
  set ν : ZMod p := 2 * n
  have h_mem_hyp_1398 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (combinatorics_graph_iff_lem_196.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := polynomial_rings_ne_zero_lem_6 (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  set ψ := IsFinPlaceIdealFinPlaceIffPred v core_arithmetic_eq_lem_15176 hζ with h_step_hyp_45494
  have hψ : ψ ≠ 1 := by
    intro h1
    have core_arithmetic_eq_lem_7230 : ∀ t, reduce v core_arithmetic_eq_lem_15176 (primeZmodZmodDef_2 t) = 1 := fun t => by
      rw [← matrix_linear_eq_of_zmod_lem_150 v core_arithmetic_eq_lem_15176 hζ, ← h_step_hyp_45494, h1, AddChar.one_apply]
    have hsum := congrArg (reduce v core_arithmetic_eq_lem_15176) (zmod_eq_zero_of_sum_lem_14 h_le_hyp_4810)
    rw [sum_mem_lem_1574 v core_arithmetic_eq_lem_15176 _ _ fun t _ => h_le_hyp_7960 t, matrix_linear_eq_zero_lem_402] at hsum
    simp only [core_arithmetic_eq_lem_7230, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    have hp0 := artin_galois_ne_zero_lem_662 v core_arithmetic_eq_lem_15176 (h_step_hyp_45388 (p : L) (by simp))
    rw [show (((p : L)) : ℂ) = (p : ℂ) by simp, sum_mem_lem_218] at hp0
    exact hp0 hsum
  set s' := R.filter fun g => g 1 0 ≠ 0 with h_step_hyp_2560
  set Z := ((R.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2
  have IsConvexMeasureExistsPred82 : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := combinatorics_graph_le_lem_2 (by omega) matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 h_step_hyp_48100 hR.1
    nlinarith
  have h_nonempty_hyp_42 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := combinatorics_graph_exists_of_matrix_zmod_lem_4 (by omega) matrix_linear_mem_lem_1702 h_step_hyp_48100
    rcases hR.2.1 g hg with h_eq_hyp_9244 | h_eq_hyp_9244
    · exact ⟨g, Finset.mem_filter.2 ⟨h_eq_hyp_9244, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨h_eq_hyp_9244, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have h_ne_zero_hyp_1796 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => hR.2.2 g hg.1 (Finset.mem_filter.1 hng).1⟩
  set c : SL(2, ZMod p) → (Fin 3 → ZMod p) → combinatoricsGraphDef_30 v core_arithmetic_eq_lem_15176 :=
    fun g y => reduce v core_arithmetic_eq_lem_15176 (ρ g 0 0 ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y)
  have hc : ∀ g ∈ s', ∀ y ∈ V, c g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    obtain ⟨a₁, ha₁, hv₁⟩ : ∃ a : L, (a : ℂ) = ρ g 0 0 ∧ v a = 1 := by
      obtain ⟨a, ha, -, h1⟩ := h_step_hyp_48952 p ρ L v (by omega) hρ core_arithmetic_eq_lem_15176 hζ h_step_hyp_45388 g 0 0
      exact ⟨a, ha, h1 (matrix_linear_ne_zero_of_zmod_lem_16 hρ hg10)⟩
    obtain ⟨a₂, ha₂, hv₂⟩ := matrix_linear_eq_of_zmod_lem_44 v hζ (g 1 1 * ν / g 1 0)
    obtain ⟨a₃, ha₃, val_fld_5076⟩ := h_exists_hyp_312 y hy
    have hmul : ((a₁ ^ 3 * a₂ * a₃ : L) : ℂ) = ρ g 0 0 ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y := by
      simp [ha₁, ha₂, ha₃]
    have hvm : v (a₁ ^ 3 * a₂ * a₃) = 1 := by
      rw [map_mul, map_mul, map_pow, hv₁, hv₂, val_fld_5076]
      norm_num
    have := artin_galois_ne_zero_lem_662 v core_arithmetic_eq_lem_15176 hvm
    rwa [hmul] at this
  obtain ⟨x, h_step_hyp_54742, hx⟩ := h_step_hyp_38564 p (combinatoricsGraphDef_30 v core_arithmetic_eq_lem_15176) ψ J s' V Z ν c hψ h_step_hyp_50506 matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 h_step_hyp_48100
    ((Finset.filter_subset _ _).trans hR.1) h_nonempty_hyp_42 h_ne_zero_hyp_1796 h_nonempty_hyp_18 h_eq_hyp_5874 hν h_mem_hyp_1398 IsConvexMeasureExistsPred82 hc
  set u := zmodMatrixZmodDef_14 ρ R e with h_step_hyp_42056
  have h_submodule_mem_hyp_40 : ∀ y, u y ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 := fun y => by
    rw [h_step_hyp_42056, zmodMatrixZmodDef_14, Finset.sum_apply]
    exact sum_mem fun g _ => h_step_hyp_36490 g e h_mem_hyp_2164 y
  have h_step_hyp_61118 : reduce v core_arithmetic_eq_lem_15176 (u x) ≠ 0 := by
    have hsplit : u x = ∑ g ∈ s', matrixZmodDef_28 ρ g e x := by
      rw [h_step_hyp_42056, zmodMatrixZmodDef_14, Finset.sum_apply, h_step_hyp_2560, Finset.sum_filter_of_ne]
      intro g hg coeff_ne_zero_of_val_lem hg10
      apply coeff_ne_zero_of_val_lem
      refine combinatorics_graph_eq_zero_of_zmod_lem_4 hρ hg10 e x (h_step_hyp_13332 _ fun hmem => h_step_hyp_54742 ?_)
      have h_det_hyp_78 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h_step_hyp_49946 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at h_det_hyp_78
        simp at h_det_hyp_78
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h_step_hyp_49946]
    have hA : ∀ g y, ρ g 0 0 ^ 3 * primeZmodZmodDef_2 (g 1 1 * ν / g 1 0) * e y ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 :=
      fun g y => mul_mem (mul_mem (pow_mem (hE g 0 0) 3) (h_le_hyp_7960 _)) (h_mem_hyp_2164 y)
    rw [hsplit, Finset.sum_congr rfl fun g hg =>
      sum_mem_of_zmod_lem_12 hρ (Finset.mem_filter.1 hg).2 V ν e h_step_hyp_13332 h_mem_hyp_1398 x,
      sum_mem_lem_1574 v core_arithmetic_eq_lem_15176 _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (h_le_hyp_7960 _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sum_mem_lem_1574 v core_arithmetic_eq_lem_15176 _ _ fun y _ => mul_mem (hA g y) (h_le_hyp_7960 _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [matrix_linear_mem_of_mvpoly_poly_lem_108 v core_arithmetic_eq_lem_15176 (hA g y) (h_le_hyp_7960 _)]
    rfl
  have h_mem_hyp_1436 : ∀ y, matrixZmodDef_28 ρ h u y ∈ convex_measure_prop_lem_12 v core_arithmetic_eq_lem_15176 := h_step_hyp_36490 h u h_submodule_mem_hyp_40
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, ha, h1⟩ := (artin_galois_mem_lem_12 v core_arithmetic_eq_lem_15176).1 (h_mem_hyp_1436 y)
    exact ⟨a, h1, ha⟩
  · by_contra hno
    push Not at hno
    have witt_subspace_eq_zero_lem_174 : ∀ y, reduce v core_arithmetic_eq_lem_15176 (matrixZmodDef_28 ρ h u y) = 0 := fun y => by
      by_contra hy
      obtain ⟨a, ha, h1⟩ := matrix_linear_eq_lem_7120 v core_arithmetic_eq_lem_15176 (h_mem_hyp_1436 y) hy
      exact hno y a ha h1
    have h_step_hyp_16948 : u x = matrixZmodDef_28 ρ h⁻¹ (matrixZmodDef_28 ρ h u) x := by
      rw [← matrix_eq_lem_868, inv_mul_cancel, matrix_zmod_eq_lem_62]
    apply h_step_hyp_61118
    rw [h_step_hyp_16948]
    show reduce v core_arithmetic_eq_lem_15176 (∑ y, (∏ i, ρ h⁻¹ (x i) (y i)) * matrixZmodDef_28 ρ h u y) = 0
    rw [sum_mem_lem_1574 v core_arithmetic_eq_lem_15176 _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (h_mem_hyp_1436 y)]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [matrix_linear_mem_of_mvpoly_poly_lem_108 v core_arithmetic_eq_lem_15176 (prod_mem fun i _ => hE _ _ _) (h_mem_hyp_1436 y), witt_subspace_eq_zero_lem_174 y, mul_zero]

end Arithmetic2.Variants.MatrixLinearNs12
