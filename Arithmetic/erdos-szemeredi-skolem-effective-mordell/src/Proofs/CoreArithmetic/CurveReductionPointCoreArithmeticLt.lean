module
public import Proofs.CoreArithmetic.CurveReductionLevelCoreArithmeticExists
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsNs822

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField AbcStatement Polynomial
open scoped Polynomial.Bivariate

section Point
variable {F : Type} [Field F] [NumberField F] {J : ℝ}

def IsCoreArithmeticLtPred80 (J : ℝ) (x : F) : ℕ := ⌈ht x / max 1 J⌉₊

omit [NumberField F] in
private theorem log_le_lem_1260 (J : ℝ) : (0 : ℝ) < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)

omit [NumberField F] in
private theorem log_le_lem_1418 (J : ℝ) : Real.log 2 ≤ max 1 J := by
  have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  linarith [le_max_left 1 J]

theorem core_arithmetic_iff_lem_816 {x : F} {n : ℕ} : IsCoreArithmeticLtPred80 J x ≤ n ↔ ht x ≤ n * max 1 J := by
  rw [IsCoreArithmeticLtPred80, Nat.ceil_le, div_le_iff₀ (log_le_lem_1260 J)]

theorem core_arithmetic_le_lem_3042 (x y : F) : IsCoreArithmeticLtPred80 J (x * y) ≤ IsCoreArithmeticLtPred80 J x + IsCoreArithmeticLtPred80 J y := by
  rw [core_arithmetic_iff_lem_816]
  have hx := (core_arithmetic_iff_lem_816 (J := J) (x := x)).mp le_rfl
  have hy := (core_arithmetic_iff_lem_816 (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [log_height_le_lem_132 x y]

theorem core_arithmetic_le_lem_6814 (x y : F) : IsCoreArithmeticLtPred80 J (x + y) ≤ IsCoreArithmeticLtPred80 J x + IsCoreArithmeticLtPred80 J y + 1 := by
  rw [core_arithmetic_iff_lem_816]
  have hx := (core_arithmetic_iff_lem_816 (J := J) (x := x)).mp le_rfl
  have hy := (core_arithmetic_iff_lem_816 (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [log_le_lem_156 x y, log_le_lem_1418 J]

variable (F J) in
def coreArithmeticDef_1356 : IsSubadditiveTensorNorm F where
  size := IsCoreArithmeticLtPred80 J
  size_zero := by simp [IsCoreArithmeticLtPred80]
  size_one := by simp [IsCoreArithmeticLtPred80]
  polynomial_rings_eq_lem_5638 x := by simp [IsCoreArithmeticLtPred80]
  polynomial_rings_eq_lem_6312 := core_arithmetic_le_lem_3042
  convex_measure_prop_of_log_lem_56 := core_arithmetic_le_lem_6814

theorem core_arithmetic_iff_lem_228 {x : F} {n : ℕ} : (coreArithmeticDef_1356 F J).size x ≤ n ↔ ht x ≤ n * max 1 J := core_arithmetic_iff_lem_816

@[simp] theorem core_arithmetic_le_lem_1478 (x : F) : (coreArithmeticDef_1356 F J).size x⁻¹ = (coreArithmeticDef_1356 F J).size x := by
  simp only [coreArithmeticDef_1356, IsCoreArithmeticLtPred80, log_height_eq_lem_14]

theorem core_arithmetic_le_lem_986 (x y : F) :
    (coreArithmeticDef_1356 F J).size (x / y) ≤ (coreArithmeticDef_1356 F J).size x + (coreArithmeticDef_1356 F J).size y := by
  rw [div_eq_mul_inv]
  exact ((coreArithmeticDef_1356 F J).polynomial_rings_eq_lem_6312 x y⁻¹).trans (by rw [core_arithmetic_le_lem_1478])

theorem log_le_lem_226 (j : ℕ) : (coreArithmeticDef_1356 F J).size (algebraMap ℚ F (j : ℚ)⁻¹) ≤ j := by
  rw [map_inv₀, map_natCast, core_arithmetic_le_lem_1478]
  exact (coreArithmeticDef_1356 F J).abs_le_lem_444 j

theorem core_arithmetic_le_of_log_lem {N n : ℕ} (h : Real.log N ≤ n * max 1 J) : (coreArithmeticDef_1356 F J).size (N : F) ≤ n := by
  rw [core_arithmetic_iff_lem_228]
  exact (log_le_lem_392 N).trans h

end Point

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

def polynomialRingsDef_1136 (x : PolynomialRingsNs822 F H) : ℕ := sInf {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}

private theorem core_arithmetic_le_lem_1612 {x : PolynomialRingsNs822 F H} {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ o, ht (x.1 o) ≤ m * max 1 (H o)) : ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := fun o =>
  (hm o).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (log_le_lem_1260 (H o)).le)

private theorem abs_le_lem_2434 (x : PolynomialRingsNs822 F H) :
    {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}.Nonempty := by
  obtain ⟨C, hC⟩ := PolynomialRingsNs822.mvpoly_poly_weighted_homog_iff_lem.mp x.2
  exact ⟨⌈C⌉₊, fun o => (hC o).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (log_le_lem_1260 (H o)).le)⟩

theorem core_arithmetic_iff_lem_214 {x : PolynomialRingsNs822 F H} {n : ℕ} :
    polynomialRingsDef_1136 x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) :=
  ⟨fun h => core_arithmetic_le_lem_1612 h (Nat.sInf_mem (abs_le_lem_2434 x)), fun h => Nat.sInf_le h⟩

theorem core_arithmetic_eq_zero_lem_420 : polynomialRingsDef_1136 (0 : PolynomialRingsNs822 F H) = 0 :=
  Nat.le_zero.mp (core_arithmetic_iff_lem_214.mpr fun o => by simp)

theorem core_arithmetic_eq_zero_lem_706 : polynomialRingsDef_1136 (1 : PolynomialRingsNs822 F H) = 0 :=
  Nat.le_zero.mp (core_arithmetic_iff_lem_214.mpr fun o => by simp)

theorem core_arithmetic_le_lem_422 (x : PolynomialRingsNs822 F H) : polynomialRingsDef_1136 (-x) = polynomialRingsDef_1136 x := by
  refine le_antisymm (core_arithmetic_iff_lem_214.mpr fun o => ?_) (core_arithmetic_iff_lem_214.mpr fun o => ?_)
  · simpa using core_arithmetic_iff_lem_214.mp (le_refl (polynomialRingsDef_1136 x)) o
  · simpa using core_arithmetic_iff_lem_214.mp (le_refl (polynomialRingsDef_1136 (-x))) o

theorem core_arithmetic_le_lem_4452 (x y : PolynomialRingsNs822 F H) : polynomialRingsDef_1136 (x * y) ≤ polynomialRingsDef_1136 x + polynomialRingsDef_1136 y := by
  refine core_arithmetic_iff_lem_214.mpr fun o => ?_
  have hx := core_arithmetic_iff_lem_214.mp (le_refl (polynomialRingsDef_1136 x)) o
  have hy := core_arithmetic_iff_lem_214.mp (le_refl (polynomialRingsDef_1136 y)) o
  have h := log_height_le_lem_132 (x.1 o) (y.1 o)
  show ht (x.1 o * y.1 o) ≤ ((polynomialRingsDef_1136 x + polynomialRingsDef_1136 y : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

theorem core_arithmetic_le_lem_1092 (x y : PolynomialRingsNs822 F H) : polynomialRingsDef_1136 (x + y) ≤ polynomialRingsDef_1136 x + polynomialRingsDef_1136 y + 1 := by
  refine core_arithmetic_iff_lem_214.mpr fun o => ?_
  have hx := core_arithmetic_iff_lem_214.mp (le_refl (polynomialRingsDef_1136 x)) o
  have hy := core_arithmetic_iff_lem_214.mp (le_refl (polynomialRingsDef_1136 y)) o
  have h := log_le_lem_156 (x.1 o) (y.1 o)
  have h2 := log_le_lem_1418 (H o)
  show ht (x.1 o + y.1 o) ≤ ((polynomialRingsDef_1136 x + polynomialRingsDef_1136 y + 1 : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

variable (F H) in
def CoreArithmeticPointNs2 : IsSubadditiveTensorNorm (PolynomialRingsNs822 F H) where
  size := polynomialRingsDef_1136
  size_zero := core_arithmetic_eq_zero_lem_420
  size_one := core_arithmetic_eq_zero_lem_706
  polynomial_rings_eq_lem_5638 := core_arithmetic_le_lem_422
  polynomial_rings_eq_lem_6312 := core_arithmetic_le_lem_4452
  convex_measure_prop_of_log_lem_56 := core_arithmetic_le_lem_1092

namespace CoreArithmeticPointNs2

theorem val_iff_lem {x : PolynomialRingsNs822 F H} {n : ℕ} :
    (CoreArithmeticPointNs2 F H).size x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := core_arithmetic_iff_lem_214

theorem core_arithmetic_iff_lem_1040 {x : PolynomialRingsNs822 F H} {n : ℕ} :
    (CoreArithmeticPointNs2 F H).size x ≤ n ↔ ∀ o, (coreArithmeticDef_1356 (F o) (H o)).size (x.1 o) ≤ n := by
  rw [val_iff_lem]
  exact forall_congr' fun o => core_arithmetic_iff_lem_228.symm

private theorem nat_deg_le_lem_126 {R : Type*} [CommRing R] {S : Ω → Type*} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {p : R[X]} {d : ℕ}
    (hp : ∀ o, (p.map (f o)).natDegree ≤ d) : p.natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact coeff_eq_zero_of_natDegree_lt ((hp o).trans_lt hN)

private theorem ideal_eq_zero_lem_24 {r : PolynomialRingsNs822 F H} (hr : ∀ o, PolynomialRingsNs822.value_2 o r = 0) : r = 0 :=
  Subtype.ext (funext fun o => by simpa using hr o)

private theorem core_arithmetic_eq_zero_lem_82 {q : (PolynomialRingsNs822 F H)[X]}
    (hq : ∀ o, q.map (PolynomialRingsNs822.value_2 o) = 0) : q = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero]
  refine ideal_eq_zero_lem_24 (F := F) (H := H) fun o => ?_
  rw [← coeff_map, hq o, coeff_zero]

section Level
variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
include hG

theorem core_arithmetic_le_lem_5872 {p : (PolynomialRingsNs822 F H)[X]}
    (hp : ∀ o, (coreArithmeticDef_1356 (F o) (H o)).witt_subspace_eq_of_mvpoly_poly_lem.size (p.map (PolynomialRingsNs822.value_2 o)) ≤ G^[i] b) :
    (CoreArithmeticPointNs2 F H).witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i + 2] b := by
  have hp' : ∀ o, (p.map (PolynomialRingsNs822.value_2 o)).natDegree ≤ G^[i] b := fun o =>
    (coreArithmeticDef_1356 (F o) (H o)).nat_deg_abs_le_lem_2 hG (hp o)
  have IsPolyCoeffNatDegLePred6 : p.natDegree ≤ G^[i] b :=
    nat_deg_le_lem_126 (S := F) (fun o => PolynomialRingsNs822.value_2 o) (fun r hr => ideal_eq_zero_lem_24 hr) hp'
  refine (CoreArithmeticPointNs2 F H).core_arithmetic_le_of_coeff_nat_deg_lem_4 hG (hG.up IsPolyCoeffNatDegLePred6 (Nat.le_succ i)) fun k => ?_
  refine core_arithmetic_iff_lem_1040.mpr fun o => ?_
  have h := (coreArithmeticDef_1356 (F o) (H o)).coeff_abs_le_of_finrank_lem hG (hp o) k
  rw [coeff_map] at h
  exact h

theorem core_arithmetic_le_lem_4504 {p : (PolynomialRingsNs822 F H)[X][Y]}
    (hp : ∀ o, (coreArithmeticDef_1356 (F o) (H o)).CombinatoricsGraphNs350.size (p.map (mapRingHom (PolynomialRingsNs822.value_2 o))) ≤ G^[i] b) :
    (CoreArithmeticPointNs2 F H).CombinatoricsGraphNs350.size p ≤ G^[i + 4] b := by
  have hp' : ∀ o, (p.map (mapRingHom (PolynomialRingsNs822.value_2 o))).natDegree ≤ G^[i] b := fun o =>
    (coreArithmeticDef_1356 (F o) (H o)).witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG (hp o)
  have IsPolyCoeffNatDegLePred6 : p.natDegree ≤ G^[i] b :=
    nat_deg_le_lem_126 (S := fun o => (F o)[X]) (fun o => mapRingHom (PolynomialRingsNs822.value_2 o))
      (fun q hq => core_arithmetic_eq_zero_lem_82 hq) hp'
  refine (CoreArithmeticPointNs2 F H).witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG (i := i + 3) (hG.up IsPolyCoeffNatDegLePred6 (by omega)) fun l => ?_
  refine core_arithmetic_le_lem_5872 hG (i := i + 1) fun o => ?_
  have h := (coreArithmeticDef_1356 (F o) (H o)).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG (hp o) l
  rw [coeff_map] at h
  exact h

theorem core_arithmetic_mem_lem_204 (P : ∀ o, (F o)[X][Y]) (hP : ∀ o, (coreArithmeticDef_1356 (F o) (H o)).CombinatoricsGraphNs350.size (P o) ≤ G^[i] b) :
    ∃ p : (PolynomialRingsNs822 F H)[X][Y], (∀ o, p.map (mapRingHom (PolynomialRingsNs822.value_2 o)) = P o) ∧
      (CoreArithmeticPointNs2 F H).CombinatoricsGraphNs350.size p ≤ G^[i + 4] b := by
  have hc : ∀ o j, (coreArithmeticDef_1356 (F o) (H o)).witt_subspace_eq_of_mvpoly_poly_lem.size ((P o).coeff j) ≤ G^[i + 1] b :=
    fun o j => (coreArithmeticDef_1356 (F o) (H o)).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG (hP o) j
  have hmem : ∀ k j, (fun o => ((P o).coeff j).coeff k) ∈ PolynomialRingsNs822 F H := fun k j =>
    PolynomialRingsNs822.mvpoly_poly_weighted_homog_iff_lem.mpr ⟨(G^[i + 2] b : ℕ), fun o =>
      core_arithmetic_iff_lem_228.mp ((coreArithmeticDef_1356 (F o) (H o)).coeff_abs_le_of_finrank_lem hG (hc o j) k)⟩
  obtain ⟨Q, -, -, hQ⟩ := PolynomialRingsNs822.poly_coeff_nat_deg_le_lem_34 P (G^[i + 1] b)
    (fun o => hG.up ((coreArithmeticDef_1356 (F o) (H o)).witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG (hP o)) (Nat.le_succ i))
    (fun o j => (coreArithmeticDef_1356 (F o) (H o)).nat_deg_abs_le_lem_2 hG (hc o j)) hmem
  exact ⟨Q, hQ, core_arithmetic_le_lem_4504 hG fun o => by rw [hQ o]; exact hP o⟩

end Level

end CoreArithmeticPointNs2

end Arithmetic2.CurveReduction
