module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs318PairCoreArithmeticEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs318
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

structure CombinatoricsGraphNs442 (G : CoreArithmeticNs506 M) (P : ℤ → M.Sub Unit) (u w : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop where
  anti : Antitone P
  convex_measure_eq_lem_1400 : ∀ (n : ℕ) j, (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.suppSumProdDef i).matrixLinearDef_58 u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  prop_fld_2386 : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def sumDef_294 (G : CoreArithmeticNs506 M) (u : M.toCoreArithmeticNs170.matrixLinearDef_1282) (n : ℕ) : M.toCoreArithmeticNs170.matrixLinearDef_1282 :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) 0 p.1) * u * G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K 1 0 p.2)

variable {G : CoreArithmeticNs506 M} {P : ℤ → M.Sub Unit} {u w : M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem combinatorics_graph_eq_lem_1876 (n : ℕ) (a b : ℤ) :
    G.π a * sumDef_294 G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  rw [sumDef_294, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [core_arithmetic_eq_lem_2984, convexMeasureDef_578, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

namespace CombinatoricsGraphNs442
variable (h : CombinatoricsGraphNs442 G P u w)
include h

theorem abs_eq_zero_lem_52 (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * sumDef_294 G u n * G.π b = 0 := by
  rw [combinatorics_graph_eq_lem_1876]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem combinatorics_graph_le_lem_984 (n : ℕ) (j : ℤ) : (G.suppSumProdDef j).matrixLinearDef_58 (w * sumDef_294 G u n) ≤ G.suppSumProdDef (j - n) := by
  have le : (G.suppSumProdDef j).matrixLinearDef_58 (sumDef_294 G u n) ≤ P (j - n) := CoreArithmeticNs170.Sub.sum_le_lem_1514 fun p hp => by
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
    refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (convex_measure_eq_lem_4634 G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.convex_measure_eq_lem_1400 p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
  refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 w le).trans ?_
  rw [← h.flag, ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, h.inv_mul, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784]

theorem abs_eq_zero_lem_340 (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * sumDef_294 G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine core_arithmetic_eq_zero_lem_66 G ?_ hab
    rw [convex_measure_le_lem_2714]
    exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (G.convex_measure_le_lem_3404 le_rfl)).trans (h.combinatorics_graph_le_lem_984 n b)
  · rw [mul_assoc, ← mul_assoc]
    refine core_arithmetic_eq_zero_lem_406 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.prop_fld_2386 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.abs_eq_zero_lem_52 n (hab.trans_le hd), mul_zero]

theorem combinatorics_graph_eq_lem_1852 (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have core_arithmetic_mem_lem_1114 : ∀ c, G.π c * sumDef_294 G u n * G.π b = G.π c * u * G.π (b - n) * (w * sumDef_294 G u n * G.π b) := fun c => by
    rw [← core_arithmetic_eq_zero_lem_186 G (b - n) fun d hd => by rw [mul_assoc, h.abs_eq_zero_lem_340 n hd, mul_zero]]
    calc G.π c * sumDef_294 G u n * G.π b = G.π c * (u * w) * sumDef_294 G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := core_arithmetic_mem_lem_1114 (b - n)
  rw [h.diag, combinatorics_graph_eq_lem_1876, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← combinatorics_graph_eq_lem_1876, core_arithmetic_mem_lem_1114, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

theorem core_arithmetic_lt_of_matrix_lem (α : K) : ∃ f : M.toCoreArithmeticNs170.matrixLinearDef_1282,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.matrix_linear_eq_zero_lem_1342 a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.matrix_linear_eq_zero_lem_1342 a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.polynomial_rings_eq_lem_74 (fun i => α ^ (-i)) * u * G.polynomial_rings_eq_lem_74 fun i => α ^ i, fun a b => ?_⟩
    rw [core_arithmetic_eq_lem_2984]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem combinatorics_graph_eq_lem_1658 {f : K → M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine core_arithmetic_eq_lem_23022 G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, core_arithmetic_eq_zero_lem_406 G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [supp_sum_mem_lem_2 G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.combinatorics_graph_eq_lem_1852 n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end CombinatoricsGraphNs442

structure MatrixLinearNs2836 (G : CoreArithmeticNs506 M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282) (u : K → M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.suppSumProdDef i).matrixLinearDef_58 (u 1) = P i
  artin_galois_exists_of_submodule_lem : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, CombinatoricsGraphNs2 (P i) (G.core_arithmetic_le_lem_36 i) T) → ∀ l, Stab (U l) T

theorem convex_measure_exists_lem_126 (G : CoreArithmeticNs506 M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.core_arithmetic_le_lem_36 i))
    (k : ∀ (n : ℕ) j, (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, MatrixLinearNs2836 G P U u := by
  obtain ⟨G', ge, lt⟩ := core_arithmetic_eq_lem_19906 G anti c
  obtain ⟨u, hu⟩ := G.sum_eq_zero_lem_4 G'.π
  obtain ⟨w, hw⟩ := G'.sum_eq_zero_lem_4 G.π
  have h : CombinatoricsGraphNs442 G P u w := ⟨anti, k, fun i => (core_arithmetic_eq_zero_lem_984 lt hu i).trans (ge i),
    core_arithmetic_eq_lem_2978 (fun i => (lt i).symm) hw hu, core_arithmetic_eq_lem_2978 lt hu hw, fun _ _ => core_arithmetic_eq_zero_lem_908 lt hu,
    fun _ _ => core_arithmetic_eq_zero_lem_492 lt hw, core_arithmetic_eq_zero_lem_136 lt hu⟩
  choose f hf using h.core_arithmetic_lt_of_matrix_lem
  choose U hU using fun l : ℕ => G.sum_eq_zero_lem_4 fun j => G.π (j - l) * u
  refine ⟨U, f, G.convex_measure_eq_lem_644 fun j => ?_, fun i l => G.convex_measure_eq_lem_644 fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.combinatorics_graph_eq_lem_1658 hf, fun i => ?_, fun T hT hP l => G.convex_measure_prop_lem_1374 fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.matrix_linear_eq_zero_lem_1342 _ _ hj, G.matrix_linear_eq_zero_lem_1342 i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, core_arithmetic_eq_lem_23022 G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.convex_measure_iff_lem_192 T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs318
