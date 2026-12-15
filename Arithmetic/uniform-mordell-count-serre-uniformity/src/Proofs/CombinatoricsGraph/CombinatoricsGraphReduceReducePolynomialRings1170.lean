module
public import Proofs.AbelianHeights.CorollariesDiscrPrimeCoeff

@[expose] public section

namespace Corollaries.CombinatoricsGraphReduceNs

open Corollaries AbcStatement Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

section Reduce

variable {K : Type} [Field K] (χ : matrixZmodPrimeDef p →+* K)

noncomputable def polynomialRingsDef_1170 (z : ℂ) : K :=
  if h : z ∈ matrixZmodPrimeDef p then χ ⟨z, h⟩ else 0

theorem polynomial_rings_mem_lem_526 {z : ℂ} (h : z ∈ matrixZmodPrimeDef p) : polynomialRingsDef_1170 χ z = χ ⟨z, h⟩ := by
  simp [polynomialRingsDef_1170, h]

theorem polynomial_rings_eq_lem_4900 {z w : ℂ} (hz : z ∈ matrixZmodPrimeDef p) (hw : w ∈ matrixZmodPrimeDef p) :
    polynomialRingsDef_1170 χ (z + w) = polynomialRingsDef_1170 χ z + polynomialRingsDef_1170 χ w := by
  rw [polynomial_rings_mem_lem_526 χ (add_mem hz hw), polynomial_rings_mem_lem_526 χ hz, polynomial_rings_mem_lem_526 χ hw, ← map_add]
  rfl

theorem polynomial_rings_eq_lem_4084 {z w : ℂ} (hz : z ∈ matrixZmodPrimeDef p) (hw : w ∈ matrixZmodPrimeDef p) :
    polynomialRingsDef_1170 χ (z * w) = polynomialRingsDef_1170 χ z * polynomialRingsDef_1170 χ w := by
  rw [polynomial_rings_mem_lem_526 χ (mul_mem hz hw), polynomial_rings_mem_lem_526 χ hz, polynomial_rings_mem_lem_526 χ hw, ← map_mul]
  rfl

theorem combinatorics_graph_eq_lem_3428 (m : ℕ) : polynomialRingsDef_1170 χ (m : ℂ) = m := by
  rw [polynomial_rings_mem_lem_526 χ (natCast_mem _ m), ← map_natCast χ m]
  rfl

theorem combinatorics_graph_eq_zero_lem_58 (m : ℤ) : polynomialRingsDef_1170 χ (m : ℂ) = m := by
  rw [polynomial_rings_mem_lem_526 χ (intCast_mem _ m), ← map_intCast χ m]
  rfl

theorem polynomial_rings_eq_zero_lem_162 : polynomialRingsDef_1170 χ 0 = 0 := by exact_mod_cast combinatorics_graph_eq_lem_3428 χ 0

theorem polynomial_rings_le_lem_1108 : polynomialRingsDef_1170 χ 1 = 1 := by exact_mod_cast combinatorics_graph_eq_lem_3428 χ 1

theorem sum_mem_lem_118 {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ t, f i ∈ matrixZmodPrimeDef p) :
    polynomialRingsDef_1170 χ (∑ i ∈ t, f i) = ∑ i ∈ t, polynomialRingsDef_1170 χ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [polynomial_rings_eq_zero_lem_162]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      polynomial_rings_eq_lem_4900 χ (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Reduce

theorem zmod_mem_lem_8 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ matrixZmodPrimeDef p := by
  unfold matrixZmodPrimeDef
  exact Subring.subset_closure (Set.mem_singleton _)

theorem zmod_ne_zero_lem_4 (s t : ZMod p) : primeZmodZmodDef_2 (s + t) = primeZmodZmodDef_2 s * primeZmodZmodDef_2 t := by
  simp only [primeZmodZmodDef_2, mul_add, AddChar.map_add_eq_mul]

theorem zmod_eq_lem_578 : primeZmodZmodDef_2 (0 : ZMod p) = 1 := by
  simp [primeZmodZmodDef_2]

theorem zmod_mem_lem_54 (t : ZMod p) : primeZmodZmodDef_2 t ∈ matrixZmodPrimeDef p := by
  have h : primeZmodZmodDef_2 t = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ ((48 : ZMod p)⁻¹ * t).val := by
    rw [primeZmodZmodDef_2, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h]
  exact pow_mem zmod_mem_lem_8 _

theorem sum_zmod_ne_zero_lem_6 (t : ZMod p) : primeZmodZmodDef_2 t * primeZmodZmodDef_2 (-t) = 1 := by
  rw [← zmod_ne_zero_lem_4, add_neg_cancel, zmod_eq_lem_578]

theorem zmod_eq_zero_of_sum_lem_14 (h_le_hyp_4810 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, primeZmodZmodDef_2 t = 0 := by
  have coeff_ne_zero_of_val_lem : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero h_le_hyp_4810)
  simpa [AddChar.mulShift_apply, primeZmodZmodDef_2] using AddChar.sum_eq_zero_of_ne_one coeff_ne_zero_of_val_lem

theorem combinatorics_graph_mem_lem {z : ℂ} (hz : z ∈ matrixZmodPrimeDef p) :
    starRingEnd ℂ z ∈ matrixZmodPrimeDef p := by
  have hgen : starRingEnd ℂ (ZMod.stdAddChar (1 : ZMod p)) ∈ matrixZmodPrimeDef p := by
    rw [← AddChar.map_neg_eq_conj]
    have h : (ZMod.stdAddChar (-1 : ZMod p) : ℂ) =
        (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (-1 : ZMod p).val := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [h]
    exact pow_mem zmod_mem_lem_8 _
  have mvpoly_poly_coeff_eq_lem_106 : (matrixZmodPrimeDef p).map (starRingEnd ℂ) ≤ matrixZmodPrimeDef p := by
    unfold matrixZmodPrimeDef
    rw [RingHom.map_closure, Subring.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
    exact hgen
  exact mvpoly_poly_coeff_eq_lem_106 ⟨z, hz, rfl⟩

theorem matrix_linear_eq_of_zmod_lem_26 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (f : (Fin 3 → ZMod p) → ℂ) : matrixZmodDef_28 ρ (g * h) f = matrixZmodDef_28 ρ g (matrixZmodDef_28 ρ h f) := by
  funext x
  simp only [matrixZmodDef_28, map_mul, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun y _ => by rw [Finset.prod_univ_sum]]
  simp only [Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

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

theorem combinatorics_graph_eq_of_zmod_lem_76 (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ IsZmodZmodIffPred n)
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

theorem combinatorics_graph_eq_lem_2626 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ)
    {w : Fin 3 → ℤ} (hw : w ∈ IsZmodZmodIffPred n) : κ w = 1 ∨ κ w = -1 := by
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

theorem sum_zmod_mem_lem_2 {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsCoprimeSumExistsPred2 n κ) (x : Fin 3 → ZMod p) :
    matrixSumZmodDef_2 n κ x = ∑ w ∈ IsZmodZmodIffPred n, if (fun i => (w i : ZMod p)) = x then κ w else 0 := by
  classical
  unfold matrixSumZmodDef_2
  have core_arithmetic_prop_lem_2620 : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), κ w) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then κ w else 0 := fun w => finsum_eq_if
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
    have coeff_ne_zero_of_val_lem : κ w ^ 2 ≠ 0 := pow_ne_zero 2 h_eq_hyp_8678
    rw [h] at coeff_ne_zero_of_val_lem
    by_contra core_arithmetic_eq_lem_23628
    exact coeff_ne_zero_of_val_lem (ite_eq_right_iff.2 fun hc => absurd hc.1 core_arithmetic_eq_lem_23628)

section Cube

variable {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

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
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi), zero_mul]

theorem combinatorics_graph_eq_of_zmod_lem_110 (hρ : IsMatrixZmodMatrixExistsPred2 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) :
    (p : ℂ) * (ρ g 0 0 * starRingEnd ℂ (ρ g 0 0)) = 1 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have val_fld_5594 : ρ g 0 0 = C := by rw [hC]; simp [zmod_eq_lem_578]
  have h1 := congrFun (congrFun (hρ.1 g) 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h_abs_hyp_36 : ∀ y, ρ g 0 y * (ρ g)ᴴ y 0 = C * starRingEnd ℂ C := fun y => by
    rw [Matrix.conjTranspose_apply, hC]
    simp only [star_mul', RCLike.star_def]
    have hw : ∀ t : ZMod p, primeZmodZmodDef_2 t * starRingEnd ℂ (primeZmodZmodDef_2 t) = 1 := fun t => by
      rw [primeZmodZmodDef_2, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    linear_combination (C * starRingEnd ℂ C) *
      hw ((g 0 0 * 0 ^ 2 - 2 * 0 * y + g 1 1 * y ^ 2) / g 1 0)
  simp only [h_abs_hyp_36, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
  rw [val_fld_5594]
  exact h1

end Cube

theorem matrix_zmod_exists_lem_6 {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem combinatorics_graph_exists_of_matrix_zmod_lem_4 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (matrix_linear_mem_lem_1702 : J.trace = 0) (h_step_hyp_48100 : J 1 0 ≠ 0) : ∃ g ∈ matrixZmodMatrixDef_20 J, g 1 0 ≠ 0 := by
  classical
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at matrix_linear_mem_lem_1702
    linear_combination matrix_linear_mem_lem_1702
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast matrix_zmod_exists_lem_6 (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast matrix_zmod_exists_lem_6 (p := p) (m := 3) (by omega) (by omega)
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
    change M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, h_step_hyp_13094] <;> ring
  · change N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) h_step_hyp_48100)

theorem det_eq_zero_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hp : p ≠ 2) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_hyp_53618 : b ᵥ* J = -c • b) : J.trace = 0 ∧ J.det = -c ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have e1 := congrFun haJ 0
  have e2 := congrFun haJ 1
  have matrix_linear_eq_lem_9940 := congrFun h_step_hyp_53618 0
  have matrix_linear_eq_lem_662 := congrFun h_step_hyp_53618 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  have h_step_hyp_49946 : (a 0 * b 1 - a 1 * b 0) * J 0 0 = c * (a 0 * b 1 + a 1 * b 0) := by
    linear_combination b 1 * e1 - a 1 * matrix_linear_eq_lem_9940
  have h_step_hyp_13094 : (a 0 * b 1 - a 1 * b 0) * J 1 1 = -c * (a 1 * b 0 + a 0 * b 1) := by
    linear_combination -b 0 * e2 + a 0 * matrix_linear_eq_lem_662
  have matrix_linear_le_lem_662 : (a 0 * b 1 - a 1 * b 0) * J 0 1 = 2 * c * a 1 * b 1 := by
    linear_combination b 1 * e2 - a 1 * matrix_linear_eq_lem_662
  have h_step_hyp_48100 : (a 0 * b 1 - a 1 * b 0) * J 1 0 = -2 * c * a 0 * b 0 := by
    linear_combination -b 0 * e1 + a 0 * matrix_linear_eq_lem_9940
  have hd : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_step_hyp_49946 matrix_linear_le_lem_662 h_step_hyp_48100
    have s1 : a 0 * b 1 + a 1 * b 0 = 0 := (mul_eq_zero.mp h_step_hyp_49946.symm).resolve_left hc
    have h_step_hyp_40050 : a 0 * b 1 = 0 := by
      have h' : 2 * (a 0 * b 1) = 0 := by linear_combination s1 + h0
      exact (mul_eq_zero.mp h').resolve_left h2
    have h_le_hyp_12198 : a 1 * b 0 = 0 := by linear_combination s1 - h_step_hyp_40050
    have h_step_hyp_6782 : a 1 * b 1 = 0 := by
      have h' : (2 * c) * (a 1 * b 1) = 0 := by linear_combination -matrix_linear_le_lem_662
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    have h_abs_lt_hyp_14 : a 0 * b 0 = 0 := by
      have h' : (2 * c) * (a 0 * b 0) = 0 := by linear_combination h_step_hyp_48100
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    apply hb
    by_cases ha0 : a 0 = 0
    · have polynomial_rings_lt_lem_106 : a 1 ≠ 0 := by
        intro polynomial_rings_lt_lem_106
        apply ha
        ext i
        fin_cases i <;> simp [ha0, polynomial_rings_lt_lem_106]
      ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp h_le_hyp_12198).resolve_left polynomial_rings_lt_lem_106
      · simpa using (mul_eq_zero.mp h_step_hyp_6782).resolve_left polynomial_rings_lt_lem_106
    · ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp h_abs_lt_hyp_14).resolve_left ha0
      · simpa using (mul_eq_zero.mp h_step_hyp_40050).resolve_left ha0
  constructor
  · rw [trace_fin_two]
    refine mul_left_cancel₀ hd ?_
    linear_combination h_step_hyp_49946 + h_step_hyp_13094
  · rw [det_fin_two]
    refine mul_left_cancel₀ (pow_ne_zero 2 hd) ?_
    linear_combination ((a 0 * b 1 - a 1 * b 0) * J 1 1) * h_step_hyp_49946 +
      (c * (a 0 * b 1 + a 1 * b 0)) * h_step_hyp_13094 - ((a 0 * b 1 - a 1 * b 0) * J 1 0) * matrix_linear_le_lem_662 -
      (2 * c * a 1 * b 1) * h_step_hyp_48100

theorem card_eq_zero_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_step_hyp_48100 : J 1 0 ≠ 0)
    {R : Finset SL(2, ZMod p)} (hR : R ⊆ matrixZmodMatrixDef_20 J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  have key : ∀ g ∈ R.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), g 1 0 = 0 ∧
      g 0 0 ^ 4 = 1 ∧ g 0 0 * g 1 1 = 1 ∧
      g 0 1 * J 1 0 = (g 0 0 ^ 2 - 1) * g 0 0 * J 0 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨h_eq_hyp_9244, hg10⟩ := hg
    have hN := hR h_eq_hyp_9244
    simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and] at hN
    have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h' := g.2
      rwa [det_fin_two] at h'
    rw [hg10, mul_zero, sub_zero] at diff_det_eq_of_matrix_lem_6
    rcases hN with h | h
    · have h_le_hyp_2986 := congrFun (congrFun h 0) 0
      have matrix_linear_le_lem_1420 := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two] at h_le_hyp_2986 matrix_linear_le_lem_1420
      have h_eq_hyp_3380 : g 1 1 = g 0 0 :=
        mul_right_cancel₀ h_step_hyp_48100 (by linear_combination matrix_linear_le_lem_1420 - J 0 0 * hg10 + J 1 1 * hg10)
      have h_eq_hyp_6922 : g 0 1 * J 1 0 = 0 := by linear_combination h_le_hyp_2986 + J 0 1 * hg10
      have sq : g 0 0 ^ 2 = 1 := by linear_combination diff_det_eq_of_matrix_lem_6 - g 0 0 * h_eq_hyp_3380
      refine ⟨hg10, ?_, diff_det_eq_of_matrix_lem_6, ?_⟩
      · linear_combination (g 0 0 ^ 2 + 1) * sq
      · rw [h_eq_hyp_6922, sq]; ring
    · have h_le_hyp_2986 := congrFun (congrFun h 0) 0
      have matrix_linear_le_lem_1420 := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at h_le_hyp_2986 matrix_linear_le_lem_1420
      have h_eq_hyp_3380 : g 1 1 = -g 0 0 :=
        mul_right_cancel₀ h_step_hyp_48100 (by linear_combination matrix_linear_le_lem_1420 - J 0 0 * hg10 - J 1 1 * hg10)
      have sq : g 0 0 ^ 2 = -1 := by
        linear_combination -diff_det_eq_of_matrix_lem_6 + g 0 0 * h_eq_hyp_3380
      refine ⟨hg10, ?_, diff_det_eq_of_matrix_lem_6, ?_⟩
      · linear_combination (g 0 0 ^ 2 - 1) * sq
      · linear_combination h_le_hyp_2986 - J 0 1 * hg10 - (g 0 0 * J 0 0) * sq
  calc (R.filter fun g => g 1 0 = 0).card
      ≤ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun g => g 0 0) ?_ ?_
        · intro g hg
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          rw [Polynomial.mem_nthRoots (by norm_num)]
          exact (key g hg).2.1
        · intro g hg h hh e
          obtain ⟨prop_fld_1818, -, tac_step_4, matrix_linear_mem_lem_996⟩ := key g hg
          obtain ⟨h_le_hyp_11718, -, hd, matrix_linear_le_lem_662⟩ := key h hh
          simp only at e
          have hg0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one tac_step_4
          have h_step_hyp_19876 : g 0 1 = h 0 1 := mul_right_cancel₀ h_step_hyp_48100 (by rw [matrix_linear_mem_lem_996, matrix_linear_le_lem_662, e])
          have core_arithmetic_le_lem_728 : g 1 1 = h 1 1 := mul_left_cancel₀ hg0 (by rw [tac_step_4, e, hd])
          apply Subtype.ext
          rw [eta_fin_two g.1, eta_fin_two h.1]
          rw [e, h_step_hyp_19876, core_arithmetic_le_lem_728, prop_fld_1818, h_le_hyp_11718]
    _ ≤ 4 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 1)

theorem zmod_mem_of_matrix_lem (δ : SL(2, ZMod p)) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ matrixZmodMatrixDef_20 J) :
    δ⁻¹ * g * δ ∈ matrixZmodMatrixDef_20 ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) := by
  have hδ : δ.1 * (δ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  unfold matrixZmodMatrixDef_20 at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  have e1 : (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (g.1 * J) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * J * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e2 : (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (J * g.1) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * J * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * g.1 * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  rcases hg with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Matrix.mul_neg, Matrix.neg_mul])

theorem sum_mem_of_matrix_zmod_lem (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (h : SL(2, ZMod p)) {ι : Type*} (t : Finset ι) (f : ι → (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) :
    matrixZmodDef_28 ρ h (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, matrixZmodDef_28 ρ h (f i) x := by
  unfold matrixZmodDef_28
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end Corollaries.CombinatoricsGraphReduceNs
