module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic804

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def IsCardExistsPred (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem sum_eq_lem_2002 {n : ℕ} (x : Fin n → M.W) : arithmeticAction M.W (IsCardExistsPred K n) x () = ∑ i, x i := by
  simp [matrix_sum_iff_lem_12, IsCardExistsPred]

variable (c : ConvexMeasureNs20 M) (n : ℕ) (N : ℤ)

def prod_eq_lem_8 : M.Sub (Fin n) := coreArithmeticDef_804 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit :=
    ((S ⊔ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) ⊓ prod_eq_lem_8 c n N).map (IsCardExistsPred K n)

def sumDef_336 (x : Fin n → M.W) : M.W := ∑ i : Fin n, card_abs_prod_le_lem c (N - i) (x i)

variable {c n N}

theorem matrix_linear_le_lem_1234 (x : Fin n → M.W) (i : Fin n) : card_abs_prod_le_lem c (N - i) (sumDef_336 c n N x) =
    card_abs_prod_le_lem c (N - i) (x i) := by
  rw [sumDef_336, map_sum, Finset.sum_eq_single i
    (fun j _ hj => sum_eq_zero_lem_208 c (fun h => hj (Fin.ext (by omega))) _) (by simp), matrix_linear_eq_zero_lem_208]

theorem matrix_linear_iff_lem_1124 {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem matrix_linear_mem_lem_2740 {x : Fin n → M.W} :
    x ∈ (coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (matrix_linear_le_lem_32 c.z (N - i + 1)).linearRecurrenceDef := by
  rw [matrix_linear_mem_lem_464]; simp only [add_sub_right_comm]

private theorem matrix_linear_eq_zero_lem_762 {x : Fin n → M.W} (hx : x ∈ (coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)).1) (i : Fin n) :
    card_abs_prod_le_lem c (N - i) (x i) = 0 :=
  matrix_linear_iff_lem_430.1 (matrix_linear_mem_lem_2740.1 hx i) _ (lt_add_one _)

private theorem matrix_linear_eq_lem_4894 {d : Fin n → M.W} (hd : d ∈ (prod_eq_lem_8 c n N).1) (i : Fin n) :
    card_abs_prod_le_lem c (N - i) (d i) = d i := by
  have h : d i ∈ (matrix_linear_le_lem_32 c.z (N - i) ⊓ matrix_linear_le_lem_32 c.z' (-(N - i))).linearRecurrenceDef := matrix_linear_mem_lem_464.1 hd i
  exact submodule_iff_lem_200 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_482.1 h).1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_482.1 h).2

private theorem matrix_linear_iff_lem_612 (x : Fin n → M.W) : (fun i : Fin n => card_abs_prod_le_lem c (N - i) (x i)) ∈ (prod_eq_lem_8 c n N).1 := by
  unfold prod_eq_lem_8
  exact matrix_linear_mem_lem_464.2 fun i => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_482.2 ⟨matrix_linear_mem_lem_2062 c _ _, matrix_linear_ne_lem_130 c _ _⟩

private theorem sum_eq_lem_2350 {d : Fin n → M.W} (hd : d ∈ (prod_eq_lem_8 c n N).1) :
    sumDef_336 c n N d = ∑ i, d i :=
  Finset.sum_congr rfl fun i _ => matrix_linear_eq_lem_4894 hd i

private theorem matrix_linear_mem_lem_558 {x : Fin n → M.W} (hx : x ∈ (coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N).1) :
    x - (fun i : Fin n => card_abs_prod_le_lem c (N - i) (x i)) ∈ (coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)).1 :=
  matrix_linear_mem_lem_2740.2 fun i => abs_mem_lem_306 (matrix_linear_mem_lem_464.1 hx i)

variable {S : M.Sub (Fin n)} (hS : S ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N)
include hS

theorem matrix_linear_iff_lem_970 {w : M.W} : w ∈ (lead c n N S).linearRecurrenceDef ↔ ∃ x ∈ S.1, sumDef_336 c n N x = w := by
  rw [lead, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem_50]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hd⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.1 hy
    obtain ⟨s, hs, u, hu, rfl⟩ := CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.1 hy
    refine ⟨s, hs, ?_⟩
    rw [sum_eq_lem_2002, ← sum_eq_lem_2350 hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, map_add, matrix_linear_eq_zero_lem_762 hu i, add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => card_abs_prod_le_lem c (N - i) (x i), CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.2 ⟨CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.2
      ⟨x, hx, _, neg_mem (matrix_linear_mem_lem_558 (hS hx)), by abel⟩, matrix_linear_iff_lem_612 x⟩, ?_⟩
    rw [sum_eq_lem_2002]
    rfl

theorem matrix_linear_eq_lem_958 : ConvexMeasureNs826.matrixLinearDef_900 (lead c n N S) =
    ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) := by
  have det_exists_lem_30 : (S ⊔ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) ⊓ prod_eq_lem_8 c n N ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsCardExistsPred K n) ⊥ = ⊥ := by
    refine le_bot_iff.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun y hy => CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 ?_)
    obtain ⟨hT, h0⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.1 hy
    have hd := (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.1 hT).2
    have hs : ∑ j, y j = 0 := (sum_eq_lem_2002 (K := K) y).symm.trans (congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 h0) ())
    refine funext fun i => ?_
    show y i = 0
    rw [← matrix_linear_eq_lem_4894 hd i, ← matrix_linear_le_lem_1234, sum_eq_lem_2350 hd, hs, map_zero]
  have hinf : (S ⊔ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) ⊓ prod_eq_lem_8 c n N ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1) = ⊥ := by
    refine le_bot_iff.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun y hy => CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (funext fun i => ?_))
    obtain ⟨hT, hy⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.1 hy
    rw [← matrix_linear_eq_lem_4894 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.1 hT).2 i]
    exact matrix_linear_eq_zero_lem_762 hy i
  have hsup : (S ⊔ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) ⊓ prod_eq_lem_8 c n N ⊔ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1) =
      S ⊔ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1) := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le ?_ le_sup_right)
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun x hx => CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.2 ⟨fun i => card_abs_prod_le_lem c (N - i) (x i),
      CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.2 ⟨CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.2 ⟨x, hx, _, neg_mem (matrix_linear_mem_lem_558 (hS hx)), by abel⟩,
        matrix_linear_iff_lem_612 x⟩, _, matrix_linear_mem_lem_558 (hS hx), by abel⟩
  have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (IsCardExistsPred K n) ((S ⊔ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) ⊓ prod_eq_lem_8 c n N)
  have h2 := ConvexMeasureNs826.convex_measure_eq_lem_6674 ((S ⊔ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) ⊓ prod_eq_lem_8 c n N) (coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1))
  have h3 := ConvexMeasureNs826.convex_measure_eq_lem_6674 S (coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1))
  rw [det_exists_lem_30, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h1
  rw [hsup, hinf, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h2
  rw [lead]
  linarith
omit hS

private theorem matrix_linear_eq_lem_8876 {n' : ℕ} {N' : ℤ} {A : M.Sub (Fin n)} {A' : M.Sub (Fin n')}
    (hA : A ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N) (hA' : A' ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n' N')
    (h : ∀ w, (∃ x ∈ A.1, sumDef_336 c n N x = w) ↔ ∃ x ∈ A'.1, sumDef_336 c n' N' x = w) :
    lead c n N A = lead c n' N' A' :=
  le_antisymm (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1138 fun w hw => (matrix_linear_iff_lem_970 hA').2 ((h w).1 ((matrix_linear_iff_lem_970 hA).1 hw)))
    (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1138 fun w hw => (matrix_linear_iff_lem_970 hA).2 ((h w).2 ((matrix_linear_iff_lem_970 hA').1 hw)))

private theorem matrix_linear_eq_lem_612 (x : Fin n → M.W) :
    sumDef_336 c (n + 1) (N + 1) (Fin.cons 0 x : Fin (n + 1) → M.W) = sumDef_336 c n N x := by
  rw [sumDef_336, sumDef_336, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one,
    add_sub_add_right_eq_sub]

private theorem matrix_linear_eq_lem_7914 (h : N - n < -(c.R : ℤ)) (y : Fin (n + 1) → M.W) :
    sumDef_336 c n N (arithmeticAction M.W (trunc K n (n + 1)) y) = sumDef_336 c (n + 1) N y := by
  rw [matrix_linear_eq_lem_8420 (Nat.le_succ n), sumDef_336, sumDef_336, Fin.sum_univ_castSucc, Fin.val_last,
      matrix_linear_eq_zero_lem_1370 h, add_zero]
  rfl

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : MatrixLinearNs1896 M)

def abs_le_lem_6 (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g (2 * c.R + 1) c.R)

private theorem matrix_linear_eq_lem_13118 :
    coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1) = coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n (N + 1) := by
  rw [coeffSumDef_2, coeffSumDef_2, inf_assoc, inf_eq_right.2 (matrix_linear_le_lem_844 (matrix_linear_eq_lem_5722 c.z) n N)]

variable (hg : g.det ≠ 0)
include hg

theorem matrix_linear_eq_lem_5562 (c : ConvexMeasureNs20 M) : ConvexMeasureNs826.matrixLinearDef_900 (abs_le_lem_6 𝔟 g c) = 𝔟.artinGaloisDef_56 := by
  rw [abs_le_lem_6, matrix_linear_eq_lem_958 (det_iff_lem_12 𝔟 (matrix_linear_le_lem_32 c.z)), matrix_linear_eq_lem_13118]
  exact matrix_linear_eq_lem_13236 𝔟 (matrix_linear_le_lem_32 c.z) hg (matrix_linear_eq_lem_12420 c.int (by omega)) (matrix_linear_lt_lem_64 c.int (by omega))

private theorem matrix_linear_eq_lem_5526 (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g (n + 1) (N + 1)) =
        lead c n N (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) := by
  refine matrix_linear_eq_lem_8876 (det_iff_lem_12 𝔟 _) (det_iff_lem_12 𝔟 _) fun w => ?_
  rw [matrix_linear_eq_lem_2662 𝔟 (matrix_linear_le_lem_32 c.z) hg (matrix_linear_eq_lem_12420 c.int (m := N + 1) (by omega))]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, by rw [matrix_linear_eq_lem_1976, matrix_linear_eq_lem_612]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, by rw [matrix_linear_eq_lem_1976, matrix_linear_eq_lem_612]⟩

private theorem matrix_linear_eq_lem_5654 (h : N - n < -(c.R : ℤ)) :
    lead c (n + 1) N (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g (n + 1) N) = lead c n N (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) := by
  refine matrix_linear_eq_lem_8876 (det_iff_lem_12 𝔟 _) (det_iff_lem_12 𝔟 _) fun w => ?_
  rw [← matrix_linear_eq_lem_9474 𝔟 (matrix_linear_le_lem_32 c.z) hg (matrix_linear_lt_lem_64 c.int (m := N - n) h.le)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hy, matrix_linear_eq_lem_7914 h y⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact ⟨y, hy, (matrix_linear_eq_lem_7914 h y).symm⟩

theorem matrix_linear_eq_lem_8474 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) =
    abs_le_lem_6 𝔟 g c := by
  induction n generalizing N with
  | zero => omega
  | succ n ih =>
    rcases h₀.lt_or_eq with h | rfl
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by ring⟩
      rw [matrix_linear_eq_lem_5526 𝔟 hg (n := n) (N := N') (by omega)]
      apply ih <;> omega
    · by_cases hn : n = 2 * c.R
      · subst hn
        rfl
      · rw [matrix_linear_eq_lem_5654 𝔟 hg (n := n) (N := c.R) (by omega)]
        apply ih <;> omega

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
