module

public import Proofs.CoreArithmetic.CoreArithmeticNs1106CoreArithmeticIff

@[expose] public section

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : CoreArithmeticNs760 C R}
  {ι κ κ' μ ν ν' inf_place_fld_8 : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype inf_place_fld_8]

section one
variable (ρ : CoreArithmeticNs1212 r)

theorem tensor_liouville_eq_lem_50 (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [CoreArithmeticNs1212.high, CoreArithmeticNs1212.low, ← matrix_eq_lem_2192, ← matrix_eq_lem_882, ρ.rel_eq]
  congr 2
  ext k i
  simp [mul_apply]

theorem matrix_eq_lem_2910 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := tensor_liouville_eq_lem_50 ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [CoreArithmeticNs1212.high, CoreArithmeticNs1212.low, one] using h

theorem core_arithmetic_eq_lem_25410 {M : CoreArithmeticNs3730.{0} ℚ} (X P P' : M.toCoreArithmeticNs170.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.prop_fld_2318, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.prop_fld_2318, M.prop_fld_2318]

theorem core_arithmetic_eq_of_matrix_lem_814 (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ a) ⊓ polynomial_rings_eq_lem_4394 p (ρ.K ∘ b)) (polynomial_rings_eq_lem_4394 p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, core_arithmetic_eq_of_matrix_lem_318, core_arithmetic_eq_lem_25410]

theorem core_arithmetic_eq_of_matrix_lem_554 (b₀ : inf_place_fld_8 → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).tensorLiouvilleDef_10 m = polynomial_rings_eq_lem_4394 (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × inf_place_fld_8 → inf_place_fld_8)) :=
  core_arithmetic_eq_of_matrix_lem_352 m _
end one

variable (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r') (b₀ : inf_place_fld_8 → R)

inductive CoreArithmeticOneNs : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      CoreArithmeticOneNs (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ a) ⊓ polynomial_rings_eq_lem_4394 p (ρ.K ∘ b)) (det_ne_zero_of_lin_indep_lem q (ρ'.U ∘ a) ⊓ polynomial_rings_eq_lem_4394 p (ρ'.K ∘ b))

inductive PolynomialRingsNs74 : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : CoreArithmeticOneNs ρ ρ' X X') (m : Matrix μ ν ℚ) :
      PolynomialRingsNs74 (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem CoreArithmeticOneNs.convex_measure_eq_lem_4092 {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : CoreArithmeticOneNs ρ ρ' X X')
    (h' : CoreArithmeticOneNs ρ ρ' Y Y') : CoreArithmeticOneNs ρ ρ' (X.convex_measure_eq_lem_4092 Y) (X'.convex_measure_eq_lem_4092 Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, core_arithmetic_eq_of_matrix_lem_94, core_arithmetic_eq_of_matrix_lem_366, matrix_linear_eq_lem_5138] using
    CoreArithmeticOneNs.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem CoreArithmeticOneNs.core_arithmetic_prop_of_matrix_lem_58 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : CoreArithmeticOneNs ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    CoreArithmeticOneNs ρ ρ' (X ⊓ polynomial_rings_eq_lem_4394 p' (ρ.K ∘ b')) (X' ⊓ polynomial_rings_eq_lem_4394 p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, core_arithmetic_eq_of_matrix_lem_318, inf_assoc] using
    CoreArithmeticOneNs.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace PolynomialRingsNs74
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem abs_eq_lem_14 (hA : PolynomialRingsNs74 ρ ρ' b₀ A A') (hB : PolynomialRingsNs74 ρ ρ' b₀ B B') : PolynomialRingsNs74 ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [matrix_eq_lem_624, ← sup_sup_distrib_right] using PolynomialRingsNs74.mk (b₀ := b₀) (h.convex_measure_eq_lem_4092 h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : PolynomialRingsNs74 ρ ρ' b₀ A A') :
    PolynomialRingsNs74 ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.core_arithmetic_prop_of_matrix_lem_2, Sub.matrix_eq_lem_46, sup_assoc, sup_eq_right.2 (sum_le_of_matrix_lem_28 t _)] using
    PolynomialRingsNs74.mk (b₀ := b₀) h (t * m)

theorem tensorLiouvilleDef_10 (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : PolynomialRingsNs74 ρ ρ' b₀ A A')
    (hB : PolynomialRingsNs74 ρ ρ' b₀ B B') : PolynomialRingsNs74 ρ ρ' b₀ (A ⊓ B.tensorLiouvilleDef_10 t) (A' ⊓ B'.tensorLiouvilleDef_10 t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [core_arithmetic_eq_of_matrix_lem_30, core_arithmetic_eq_of_matrix_lem_30, core_arithmetic_eq_of_matrix_lem_554, core_arithmetic_eq_of_matrix_lem_554]
  exact .mk ((h.convex_measure_eq_lem_4092 h').core_arithmetic_prop_of_matrix_lem_58 _ _) _

theorem convex_measure_prop_lem_8 (hA : PolynomialRingsNs74 ρ ρ' b₀ A A') (hB : PolynomialRingsNs74 ρ ρ' b₀ B B') : PolynomialRingsNs74 ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [matrix_eq_lem_2506] using hA.tensorLiouvilleDef_10 1 hB

theorem abs_le_lem_1646 (hA : PolynomialRingsNs74 ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end PolynomialRingsNs74

theorem CoreArithmeticOneNs.core_arithmetic_ne_of_matrix_lem {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : CoreArithmeticOneNs ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (polynomial_rings_eq_lem_4394 p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (core_arithmetic_eq_of_matrix_lem_814 ρ a b b' q p p').le)

theorem PolynomialRingsNs74.core_arithmetic_ne_of_matrix_lem {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : PolynomialRingsNs74 ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, core_arithmetic_eq_of_matrix_lem_554]
  exact h.core_arithmetic_ne_of_matrix_lem _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem CoreArithmeticOneNs.tensor_liouville_eq_of_matrix_lem_4 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : CoreArithmeticOneNs ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (polynomial_rings_eq_lem_4394 p' (ρ'.K ∘ b')) = c * ρ.M.rel X (polynomial_rings_eq_lem_4394 p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [core_arithmetic_eq_of_matrix_lem_814, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, core_arithmetic_eq_of_matrix_lem_814]

theorem PolynomialRingsNs74.core_arithmetic_eq_lem_3918 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : PolynomialRingsNs74 ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, core_arithmetic_eq_of_matrix_lem_554, core_arithmetic_eq_of_matrix_lem_554]
  exact h.tensor_liouville_eq_of_matrix_lem_4 hN _ _

theorem PolynomialRingsNs74.tensor_liouville_eq_of_matrix_lem_4 {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : PolynomialRingsNs74 ρ ρ' b₀ A A') (hB : PolynomialRingsNs74 ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.abs_eq_lem_14 hB).core_arithmetic_eq_lem_3918 hN
  rw [ρ.M.rel_add hB.abs_le_lem_1646.1 le_sup_right, ρ'.M.rel_add hB.abs_le_lem_1646.2 le_sup_right, hB.core_arithmetic_eq_lem_3918 hN, mul_add,
    ρ.M.matrix_linear_eq_lem_12718, ρ'.M.matrix_linear_eq_lem_12718] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.core_arithmetic_ne_of_matrix_lem)).1 h

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
