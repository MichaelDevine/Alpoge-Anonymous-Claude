module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2Part2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs318PairCoreArithmeticEqPart2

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
  have core_arithmetic_eq_lem_15176 : Ring.choose (b - a) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Ring.choose (-a) p.1 * Ring.choose b p.2 := by
    rw [sub_eq_neg_add]; exact Ring.add_choose_eq n (Commute.all _ _)
  simp only [sumDef_294, Finset.mul_sum, Finset.sum_mul, core_arithmetic_eq_lem_2984, core_arithmetic_eq_lem_15176, Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [convexMeasureDef_578]

namespace CombinatoricsGraphNs442
variable (h : CombinatoricsGraphNs442 G P u w)
include h

theorem abs_eq_zero_lem_52 (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * sumDef_294 G u n * G.π b = 0 := by
  rw [combinatorics_graph_eq_lem_1876]
  rcases lt_or_ge b a with hba | hba
  · rw [h.up a b hba, smul_zero]
  · lift b - a to ℕ using sub_nonneg.2 hba with m hm
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem combinatorics_graph_le_lem_984 (n : ℕ) (j : ℤ) : (G.suppSumProdDef j).matrixLinearDef_58 (w * sumDef_294 G u n) ≤ G.suppSumProdDef (j - n) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784 (G.suppSumProdDef (j - n)), ← h.inv_mul, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, h.flag]
  refine CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 w (CoreArithmeticNs170.Sub.sum_le_lem_1514 fun p hp => ?_)
  calc _ = (((G.suppSumProdDef j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K 1 0 p.2))).matrixLinearDef_58 u).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) 0 p.1)) := by
          simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
    _ ≤ (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) 0 p.1)) :=
          h.flag j ▸ CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (convex_measure_eq_lem_4634 G _ j))
    _ ≤ P (j - p.1) := h.convex_measure_eq_lem_1400 _ _
    _ ≤ P (j - n) := h.anti (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)

theorem abs_eq_zero_lem_340 (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * sumDef_294 G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine core_arithmetic_eq_zero_lem_66 G ?_ hlt
    rw [convex_measure_le_lem_2714]
    exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (G.convex_measure_le_lem_3404 le_rfl)).trans (h.combinatorics_graph_le_lem_984 n b)
  · rw [mul_assoc w, ← mul_assoc]
    refine core_arithmetic_eq_zero_lem_406 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.prop_fld_2386 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.abs_eq_zero_lem_52 n (by omega), mul_zero]

private theorem combinatorics_graph_eq_lem_18 {c : ℤ} {X : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hX : ∀ d, c < d → G.π d * X = 0) :
    G.π c * w * X = G.π c * w * G.π c * X :=
  core_arithmetic_eq_zero_lem_186 G c fun d hd => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [h.prop_fld_2386 c d hd, zero_mul]
    · rw [mul_assoc, hX d hd, mul_zero]

private theorem combinatorics_graph_eq_lem_5342 (c : ℤ) : G.π c * w * G.π c = G.π c := by
  have e := h.combinatorics_graph_eq_lem_18 (X := u * G.π c) fun d hd => by rw [← mul_assoc, h.up d c hd]
  simp only [mul_assoc] at e
  rw [← mul_assoc (G.π c) u, h.diag, ← mul_assoc w, h.inv_mul, one_mul, G.idem] at e
  rw [mul_assoc, ← e]

theorem combinatorics_graph_eq_lem_1852 (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have top : G.π (b - n) * (w * sumDef_294 G u n * G.π b) = G.π (b - n) * u * G.π b := by
    simp only [← mul_assoc]
    rw [mul_assoc (G.π (b - n) * w), h.combinatorics_graph_eq_lem_18 (X := sumDef_294 G u n * G.π b) fun d hd => by
        rw [← mul_assoc, h.abs_eq_zero_lem_52 n (by omega)],
      h.combinatorics_graph_eq_lem_5342, ← mul_assoc, combinatorics_graph_eq_lem_1876, sub_sub_cancel]
    simp [Ring.choose_natCast]
  calc _ = G.π a * u * G.π (b - n) * (w * sumDef_294 G u n * G.π b) := by
        simp only [mul_assoc] at top ⊢
        rw [top]
    _ = G.π a * (u * w) * sumDef_294 G u n * G.π b := by
        rw [← core_arithmetic_eq_zero_lem_186 G (b - n) fun d hd => by rw [mul_assoc, h.abs_eq_zero_lem_340 n hd, mul_zero]]
        simp only [mul_assoc]
    _ = _ := by rw [h.mul_inv, mul_one, combinatorics_graph_eq_lem_1876]

theorem core_arithmetic_lt_of_matrix_lem (α : K) : ∃ f : M.toCoreArithmeticNs170.matrixLinearDef_1282,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  by_cases hα : α = 0
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [G.matrix_linear_eq_zero_lem_1342 a b hab.ne, hα, show (b - a).toNat ≠ 0 by omega]
    · simp [G.idem, h.diag]
    · simp [G.matrix_linear_eq_zero_lem_1342 a b hab.ne', h.up a b hab]
  · refine ⟨G.polynomial_rings_eq_lem_74 (fun i => α ^ (-i)) * u * G.polynomial_rings_eq_lem_74 (fun i => α ^ i), fun a b => ?_⟩
    rw [core_arithmetic_eq_lem_2984]
    rcases lt_or_ge b a with hab | hab
    · rw [h.up a b hab, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hab), neg_add_eq_sub]

theorem combinatorics_graph_eq_lem_1658 {f : K → M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  have core_arithmetic_eq_lem_17920 : ∀ a c b, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun a c b => by
    have := congrArg₂ (· * ·) (hf α a c) (hf β c b)
    simpa only [smul_mul_smul_comm, mul_assoc, ← mul_assoc (G.π c) (G.π c), G.idem] using this
  have out : ∀ a c b, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun a c b hc => by
    rw [core_arithmetic_eq_lem_17920]
    rcases hc with hc | hc
    · simp [h.up a c hc]
    · simp only [mul_assoc]
      simp [← mul_assoc (G.π c), h.up c b hc]
  refine core_arithmetic_eq_lem_23022 G fun a b => ?_
  rw [hf, show G.π a * (f α * f β) * G.π b = G.π a * f α * (f β * G.π b) by simp only [mul_assoc]]
  rcases lt_or_ge b a with hab | hab
  · rw [h.up a b hab, smul_zero, eq_comm]
    exact core_arithmetic_eq_zero_lem_406 G fun c => out a c b (by omega)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hs := supp_sum_mem_lem_2 G (f := G.π a * f α) (g := f β * G.π (a + N))
    ((Finset.range (N + 1)).image fun m : ℕ => a + m) fun c hc => out a c _ <| by
      by_contra hn
      exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
  rw [hs, Finset.sum_image (by simp),
    show (a + N - a).toNat = N by omega, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ N := Finset.mem_range_succ_iff.1 hm
  have hb := h.combinatorics_graph_eq_lem_1852 (N - m) a (a + N)
  rw [show a + (N : ℤ) - ((N - m : ℕ) : ℤ) = a + m by omega] at hb
  rw [core_arithmetic_eq_lem_17920, hb, smul_smul, show (a + m - a).toNat = m by omega, show (a + N - (a + m)).toNat = N - m by omega,
    add_sub_cancel_left]
  simp [Ring.choose_natCast, Nat.choose_symm hm]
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
  obtain ⟨G', IsSumExistsPred28, hlt⟩ := core_arithmetic_eq_lem_19906 G anti c
  obtain ⟨u₀, hu⟩ := G.sum_eq_zero_lem_4 G'.π
  obtain ⟨w₀, hw⟩ := G'.sum_eq_zero_lem_4 G.π
  have h : CombinatoricsGraphNs442 G P u₀ w₀ :=
    { anti, convex_measure_eq_lem_1400 := k
      flag := fun i => (core_arithmetic_eq_zero_lem_984 hlt hu i).trans (IsSumExistsPred28 i)
      mul_inv := core_arithmetic_eq_lem_2978 (fun i => (hlt i).symm) hw hu
      inv_mul := core_arithmetic_eq_lem_2978 hlt hu hw
      up := fun _ _ hab => core_arithmetic_eq_zero_lem_908 hlt hu hab
      prop_fld_2386 := fun _ _ hab => core_arithmetic_eq_zero_lem_492 hlt hw hab
      diag := core_arithmetic_eq_zero_lem_136 hlt hu }
  choose U hU using fun l : ℕ => G.sum_eq_zero_lem_4 fun j => G.π (j - l) * u₀
  choose f hf using h.core_arithmetic_lt_of_matrix_lem
  refine ⟨U, f, G.convex_measure_eq_lem_644 fun i => by simp [hU, h.diag],
    fun i l => G.convex_measure_eq_lem_644 fun j => ?_, fun α i l => ?_, fun α i j hij => by rw [hf, h.up i j hij, smul_zero],
    h.combinatorics_graph_eq_lem_1658 hf, fun i => ?_, fun T hT hS l => ?_⟩
  · rw [mul_assoc (G.π i), hU, mul_assoc (U l), G.sum_mem_lem_870]
    split_ifs with hj
    · rw [← hj, hU, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, G.idem]
    · rw [mul_zero, ← mul_assoc, ← mul_assoc, G.matrix_linear_eq_zero_lem_1342 _ _ (by omega), zero_mul, zero_mul]
  · rw [hf, hU, add_sub_cancel_right, add_sub_cancel_left]; simp
  · rw [show f 1 = u₀ from core_arithmetic_eq_lem_23022 G fun a b => by simp [hf]]
    exact h.flag i
  · have hT' : ∀ i, Stab (G'.π i) T := (G'.convex_measure_iff_lem_192 T).2 fun i => by rw [IsSumExistsPred28, hlt]; exact hS i
    refine G.convex_measure_prop_lem_1374 fun a b => ?_
    rw [mul_assoc, hU, mul_assoc _ u₀, hu]
    exact (hT a).mul ((hT _).mul ((hT' b).mul (hT b)))

end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs318
