module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmetic804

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
  simp only [matrix_sum_iff_lem_12, IsCardExistsPred, one_smul]

variable (c : ConvexMeasureNs20 M) (n : ℕ) (N : ℤ)

def prod_eq_lem_8 : M.Sub (Fin n) := coreArithmeticDef_804 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit := ((S ⊔ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) ⊓ prod_eq_lem_8 c n N).map (IsCardExistsPred K n)

def sumDef_336 (x : Fin n → M.W) : M.W := ∑ i : Fin n, card_abs_prod_le_lem c (N - i) (x i)

variable {c n N}

theorem matrix_linear_le_lem_1234 (x : Fin n → M.W) (i : Fin n) : card_abs_prod_le_lem c (N - i) (sumDef_336 c n N x) = card_abs_prod_le_lem c (N - i) (x i) := by
  rw [sumDef_336, map_sum, Finset.sum_eq_single i (fun k _ hk => sum_eq_zero_lem_208 c (by omega) _) (by simp), matrix_linear_eq_zero_lem_208]

theorem matrix_linear_iff_lem_1124 {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  matrix_le_lem_6 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem matrix_linear_mem_lem_1026 {x : Fin n → M.W} :
    x ∈ (coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (matrix_linear_le_lem_32 c.z (N - i + 1)).linearRecurrenceDef := by
  simp only [matrix_linear_mem_lem_464, add_sub_right_comm]

private theorem matrix_linear_eq_lem_4894 {d : Fin n → M.W} (hd : d ∈ (prod_eq_lem_8 c n N).1) (i : Fin n) :
    card_abs_prod_le_lem c (N - i) (d i) = d i := submodule_iff_lem_200 (matrix_linear_mem_lem_464.1 hd i).1 (matrix_linear_mem_lem_464.1 hd i).2

private theorem matrix_linear_iff_lem_612 (x : Fin n → M.W) : (fun i : Fin n => card_abs_prod_le_lem c (N - i) (x i)) ∈ (prod_eq_lem_8 c n N).1 :=
  matrix_linear_mem_lem_464.2 fun _ => matrix_linear_iff_lem_482.2 ⟨matrix_linear_mem_lem_2062 c _ _, matrix_linear_ne_lem_130 c _ _⟩

variable {S : M.Sub (Fin n)} (hS : S ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N)
include hS

theorem matrix_linear_iff_lem_970 {w : M.W} : w ∈ (lead c n N S).linearRecurrenceDef ↔ ∃ x ∈ S.1, sumDef_336 c n N x = w := by
  simp only [lead, matrix_linear_iff_of_matrix_lem_50, sum_eq_lem_2002]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := submodule_matrix_iff_lem.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← matrix_linear_eq_lem_4894 hd' i, Pi.add_apply, map_add, matrix_linear_iff_lem_430.1 (matrix_linear_mem_lem_1026.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨submodule_matrix_iff_lem.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, matrix_linear_iff_lem_612 x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (matrix_linear_mem_lem_1026.2 fun i => abs_mem_lem_306 (matrix_linear_mem_lem_464.1 (hS hx) i))

theorem matrix_linear_eq_lem_958 : ConvexMeasureNs826.matrixLinearDef_900 (lead c n N S) = ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) := by
  set P := coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)
  have ker : (S ⊔ P) ⊓ prod_eq_lem_8 c n N ⊓ Sub.tensorLiouvilleDef_10 (IsCardExistsPred K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀ : sumDef_336 c n N d = 0 := by
      have := congrFun (submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hd.2)) ()
      rw [sum_eq_lem_2002] at this
      exact (Finset.sum_congr rfl fun i _ => matrix_linear_eq_lem_4894 hd.1.2 i).trans this
    refine submodule_iff_lem_2.2 (funext fun i => ?_)
    rw [← matrix_linear_eq_lem_4894 hd.1.2 i, ← matrix_linear_le_lem_1234, h₀, map_zero, Pi.zero_apply]
  have lin_indep_submodule_disjoint_exists_lem : (S ⊔ P) ⊓ prod_eq_lem_8 c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    submodule_iff_lem_2.2 (funext fun i => core_arithmetic_eq_zero_lem_170 (matrix_linear_mem_lem_1026.1 hd.2 i) (matrix_linear_mem_lem_464.1 hd.1.2 i).2)
  have span : (S ⊔ P) ⊓ prod_eq_lem_8 c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht : (x - fun i : Fin n => card_abs_prod_le_lem c (N - i) (x i)) ∈ P.1 :=
      matrix_linear_mem_lem_1026.2 fun i => abs_mem_lem_306 (matrix_linear_mem_lem_464.1 (hS hx) i)
    refine submodule_matrix_iff_lem.2 ⟨_, ⟨submodule_matrix_iff_lem.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, matrix_linear_iff_lem_612 x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (IsCardExistsPred K n) ((S ⊔ P) ⊓ prod_eq_lem_8 c n N)
  have h₂ := ConvexMeasureNs826.convex_measure_eq_lem_6674 ((S ⊔ P) ⊓ prod_eq_lem_8 c n N) P
  have h₃ := ConvexMeasureNs826.convex_measure_eq_lem_6674 S P
  rw [ker, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h₁
  rw [lin_indep_submodule_disjoint_exists_lem, span, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h₂
  rw [lead]
  linarith
omit hS

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : MatrixLinearNs1896 M)

def abs_le_lem_6 (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g (2 * c.R + 1) c.R)

variable (hg : g.det ≠ 0)
include hg

theorem matrix_linear_eq_lem_5562 (c : ConvexMeasureNs20 M) : ConvexMeasureNs826.matrixLinearDef_900 (abs_le_lem_6 𝔟 g c) = 𝔟.artinGaloisDef_56 := by
  rw [abs_le_lem_6, matrix_linear_eq_lem_958 (det_iff_lem_12 _ _), ← matrix_linear_eq_lem_13236 𝔟 (matrix_linear_le_lem_32 c.z) hg (N := c.R) (n := 2 * c.R)
    (matrix_linear_eq_lem_12420 c.int (by omega)) (matrix_linear_lt_lem_64 c.int (by omega)), coeffSumDef_2, inf_assoc,
    inf_eq_right.2 (matrix_linear_le_lem_844 (matrix_linear_eq_lem_5722 _) _ _), coeffSumDef_2]

private theorem matrix_linear_eq_lem_5526 (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g (n + 1) (N + 1)) = lead c n N (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) := by
  have cons : ∀ x : Fin n → M.W, sumDef_336 c (n + 1) (N + 1) (Fin.cons 0 x) = sumDef_336 c n N x := fun x => by
    simp [sumDef_336, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [matrix_linear_iff_lem_936, matrix_linear_iff_lem_936, matrix_linear_iff_lem_970 (det_iff_lem_12 _ _), matrix_linear_iff_lem_970 (det_iff_lem_12 _ _),
    matrix_linear_eq_lem_2662 𝔟 _ hg (matrix_linear_eq_lem_12420 c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, matrix_linear_eq_lem_1976, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, matrix_linear_eq_lem_1976, cons]⟩

private theorem matrix_linear_eq_lem_5654 (h : N - n < -c.R) :
    lead c (n + 1) N (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g (n + 1) N) = lead c n N (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) := by
  have init : ∀ x : Fin (n + 1) → M.W, sumDef_336 c (n + 1) N x = sumDef_336 c n N (arithmeticAction M.W (trunc K n (n + 1)) x) :=
    fun x => by
      rw [matrix_linear_eq_lem_8420 n.le_succ, sumDef_336, Fin.sum_univ_castSucc, Fin.val_last, matrix_linear_eq_zero_lem_1370 h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [matrix_linear_iff_lem_936, matrix_linear_iff_lem_936, matrix_linear_iff_lem_970 (det_iff_lem_12 _ _), matrix_linear_iff_lem_970 (det_iff_lem_12 _ _),
    ← matrix_linear_eq_lem_9474 𝔟 _ hg (matrix_linear_lt_lem_64 c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩

theorem matrix_linear_eq_lem_8474 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) = abs_le_lem_6 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩ : ∃ b, n = 2 * c.R + 1 + a + b := ⟨n - (2 * c.R + 1 + a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, matrix_linear_eq_lem_5654 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [abs_le_lem_6, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← matrix_linear_eq_lem_5526 𝔟 hg (N := c.R + a) (by omega), Nat.cast_succ, add_assoc (c.R : ℤ)]
      rfl

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
