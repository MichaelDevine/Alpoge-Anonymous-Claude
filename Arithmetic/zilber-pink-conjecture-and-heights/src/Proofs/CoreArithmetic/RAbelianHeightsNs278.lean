import Mathlib

set_option autoImplicit false
namespace PureShimura.LT.R
open Matrix Finset

def AbelianHeightsNs278 : List (List ℤ) :=
  [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],
   [1,0,1,0,0,0,0],[0,1,0,1,0,0,0],[0,0,1,1,0,0,0],[0,0,0,1,1,0,0],[0,0,0,0,1,1,0],[0,0,0,0,0,1,1],[1,0,1,1,0,0,0],
   [0,1,1,1,0,0,0],[0,1,0,1,1,0,0],[0,0,1,1,1,0,0],[0,0,0,1,1,1,0],[0,0,0,0,1,1,1],[1,1,1,1,0,0,0],[1,0,1,1,1,0,0],
   [0,1,1,1,1,0,0],[0,1,0,1,1,1,0],[0,0,1,1,1,1,0],[0,0,0,1,1,1,1],[1,1,1,1,1,0,0],[1,0,1,1,1,1,0],[0,1,1,2,1,0,0],
   [0,1,1,1,1,1,0],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],[1,1,1,2,1,0,0],[1,1,1,1,1,1,0],[1,0,1,1,1,1,1],[0,1,1,2,1,1,0],
   [0,1,1,1,1,1,1],[1,1,2,2,1,0,0],[1,1,1,2,1,1,0],[1,1,1,1,1,1,1],[0,1,1,2,2,1,0],[0,1,1,2,1,1,1],[1,1,2,2,1,1,0],
   [1,1,1,2,2,1,0],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,2,1,0],[1,1,2,2,1,1,1],[1,1,1,2,2,1,1],[0,1,1,2,2,2,1],
   [1,1,2,3,2,1,0],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[1,2,2,3,2,1,0],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],[1,2,2,3,2,1,1],
   [1,1,2,3,2,2,1],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,2,2,3,3,2,1],[1,2,2,4,3,2,1],[1,2,3,4,3,2,1],[2,2,3,4,3,2,1]]
def pm (L : List (List ℤ)) : List (List ℤ) := L ++ L.map (·.map Neg.neg)
def matrix_linear_eq_zero_of_norm_lem_2 (n : ℕ) (l : List ℤ) : Fin n → ℤ := fun i => l.getD i 0
def matrix_det_sum_eq_lem : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + matrix_det_sum_eq_lem l m
  | _, _ => 0
def convexMeasureDef_696 : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (convexMeasureDef_696 n).flatMap fun l => [-1 :: l, 0 :: l, 1 :: l]
theorem polynomial_rings_eq_lem_6576 {n : ℕ} (x : Fin n → ℤ) : matrix_linear_eq_zero_of_norm_lem_2 n (List.ofFn x) = x := funext fun i => by simp [matrix_linear_eq_zero_of_norm_lem_2]
theorem matrix_linear_lt_lem_290 {n : ℕ} (l : List ℤ) (x : Fin n → ℤ) : matrix_det_sum_eq_lem l (List.ofFn x) = matrix_linear_eq_zero_of_norm_lem_2 n l ⬝ᵥ x := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n i => cases l <;> simp [matrix_det_sum_eq_lem, matrix_linear_eq_zero_of_norm_lem_2, dotProduct, Fin.sum_univ_succ, i]
theorem abs_mem_lem_394 {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) : List.ofFn x ∈ convexMeasureDef_696 n := by
  induction n with
  | zero => simp [convexMeasureDef_696]
  | succ n i =>
    refine List.mem_flatMap.2 ⟨_, i (fun j => x j.succ) fun j => h _, ?_⟩
    have := h 0
    simp only [List.ofFn_succ, List.mem_cons, List.cons.injEq, and_true]
    omega
structure AbelianHeightsNs136 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (L : List (List ℤ)) (g : ℤ) (d : ℕ) : Prop where
  nd : L.Nodup ∧ ∀ l ∈ L, List.ofFn (matrix_linear_eq_zero_of_norm_lem_2 n l) = l ∧ matrix_linear_eq_zero_of_norm_lem_2 n l ⬝ᵥ M *ᵥ matrix_linear_eq_zero_of_norm_lem_2 n l = 2
  one : ∀ i, List.ofFn (Pi.single i 1 : Fin n → ℤ) ∈ L
  norm_le_lem_972 : ∀ l ∈ L, ∀ i, List.ofFn (matrix_linear_eq_zero_of_norm_lem_2 n l - Pi.single i ((matrix_linear_eq_zero_of_norm_lem_2 n l ᵥ* M) i)) ∈ L
  matrix_linear_mem_lem_2370 : ∀ i j, (L.map fun l => (matrix_linear_eq_zero_of_norm_lem_2 n l ᵥ* M) i * matrix_linear_eq_zero_of_norm_lem_2 n l j).sum = if i = j then g else 0
  min : ∀ x ∈ convexMeasureDef_696 n, (∀ l ∈ L, -1 ≤ matrix_det_sum_eq_lem l x ∧ matrix_det_sum_eq_lem l x ≤ 1) → x = List.replicate n 0 ∨ L.countP (matrix_det_sum_eq_lem · x = 1) = d
def CoreArithmeticNs1968 := pm AbelianHeightsNs278
def PolynomialRingsNs2206 := pm ((AbelianHeightsNs278.filter (·.getD 6 0 = 0)).map (·.take 6))
theorem matrix_eq_lem_606 : AbelianHeightsNs136 CartanMatrix.E₇ CoreArithmeticNs1968 36 27 ∧ CoreArithmeticNs1968.length = 126 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
theorem matrix_eq_lem_2828 : AbelianHeightsNs136 CartanMatrix.E₆ PolynomialRingsNs2206 24 16 ∧ PolynomialRingsNs2206.length = 72 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def CoreArithmeticNs3762 (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ := of fun a => Pi.single ⟨min a (n + 1), by omega⟩ 1 +
  Pi.single ⟨min (a + 1) (n + 2), by omega⟩ (if a.1 = n + 2 then 1 else -1)
theorem matrix_exists_lem_14 (n : ℕ) : CartanMatrix.D (n + 3) = CoreArithmeticNs3762 n * (CoreArithmeticNs3762 n)ᵀ ∧
    ∀ i j, (∃ v, v ᵥ* CoreArithmeticNs3762 n = Pi.single i 1 + Pi.single j 1) ∧ ∃ v, v ᵥ* CoreArithmeticNs3762 n = Pi.single i 1 - Pi.single j 1 := by
  let M := CoreArithmeticNs3762 n
  let Λ := LinearMap.range M.vecMulLinear
  have r : ∀ a, M a ∈ Λ := fun a => ⟨Pi.single a 1, single_one_vecMul a M⟩
  have s : ∀ i, Pi.single 0 1 - Pi.single i 1 ∈ Λ := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ i h =>
      convert add_mem h (r i.castSucc) using 1
      ext j
      have := i.2
      simp only [M, CoreArithmeticNs3762, of_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  refine ⟨Matrix.ext fun a b => ?_, fun i j => ⟨(?_ : _ ∈ Λ), (?_ : _ ∈ Λ)⟩⟩
  · change _ = (_ + _) ⬝ᵥ M b
    simp only [M, CoreArithmeticNs3762, CartanMatrix.D, add_dotProduct, single_dotProduct, of_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · convert sub_mem (add_mem (r (Fin.last _)) (add_mem (s ⟨n + 1, by omega⟩) (s (Fin.last _)))) (add_mem (s i) (s j)) using 1
    rw [show M (Fin.last _) = Pi.single ⟨n + 1, by omega⟩ 1 + Pi.single (Fin.last _) 1 from funext fun j => by simp [M, CoreArithmeticNs3762, Fin.last]]
    abel
  convert sub_mem (s j) (s i) using 1
  abel

end PureShimura.LT.R
