import Mathlib

set_option autoImplicit false
namespace aux_sym_6671.LT.R
open Matrix Finset

def aux_sym_4887 : List (List ℤ) :=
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
def aux_sym_6746 (n : ℕ) (l : List ℤ) : Fin n → ℤ := fun i => l.getD i 0
def aux_decl_179 : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + aux_decl_179 l m
  | _, _ => 0
def aux_sym_8728 : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (aux_sym_8728 n).flatMap fun l => [-1 :: l, 0 :: l, 1 :: l]
theorem aux_lem_29436 {n : ℕ} (x : Fin n → ℤ) : aux_sym_6746 n (List.ofFn x) = x := funext fun i => by simp [aux_sym_6746]
theorem aux_lem_20726 {n : ℕ} (l : List ℤ) (x : Fin n → ℤ) : aux_decl_179 l (List.ofFn x) = aux_sym_6746 n l ⬝ᵥ x := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n i => cases l <;> simp [aux_decl_179, aux_sym_6746, dotProduct, Fin.sum_univ_succ, i]
theorem list_mem_lem_14 {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) : List.ofFn x ∈ aux_sym_8728 n := by
  induction n with
  | zero => simp [aux_sym_8728]
  | succ n i =>
    refine List.mem_flatMap.2 ⟨_, i (fun j => x j.succ) fun j => h _, ?_⟩
    have := h 0
    simp only [List.ofFn_succ, List.mem_cons, List.cons.injEq, and_true]
    omega
structure aux_sym_2427 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (L : List (List ℤ)) (g : ℤ) (d : ℕ) : Prop where
  nd : L.Nodup ∧ ∀ l ∈ L, List.ofFn (aux_sym_6746 n l) = l ∧ aux_sym_6746 n l ⬝ᵥ M *ᵥ aux_sym_6746 n l = 2
  one : ∀ i, List.ofFn (Pi.single i 1 : Fin n → ℤ) ∈ L
  aux_sym_8801 : ∀ l ∈ L, ∀ i, List.ofFn (aux_sym_6746 n l - Pi.single i ((aux_sym_6746 n l ᵥ* M) i)) ∈ L
  aux_sym_9261 : ∀ i j, (L.map fun l => (aux_sym_6746 n l ᵥ* M) i * aux_sym_6746 n l j).sum = if i = j then g else 0
  min : ∀ x ∈ aux_sym_8728 n, (∀ l ∈ L, -1 ≤ aux_decl_179 l x ∧ aux_decl_179 l x ≤ 1) → x = List.replicate n 0 ∨ L.countP (aux_decl_179 · x = 1) = d
def aux_sym_5162 := pm aux_sym_4887
def aux_sym_10416 := pm ((aux_sym_4887.filter (·.getD 6 0 = 0)).map (·.take 6))
theorem aux_eq_lem_3302 : aux_sym_2427 CartanMatrix.E₇ aux_sym_5162 36 27 ∧ aux_sym_5162.length = 126 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
theorem aux_eq_lem_15450 : aux_sym_2427 CartanMatrix.E₆ aux_sym_10416 24 16 ∧ aux_sym_10416.length = 72 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def AuxNs6498 (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ := of fun a => Pi.single ⟨min a (n + 1), by omega⟩ 1 +
  Pi.single ⟨min (a + 1) (n + 2), by omega⟩ (if a.1 = n + 2 then 1 else -1)
theorem aux_eq_lem_1329 (n : ℕ) : CartanMatrix.D (n + 3) = AuxNs6498 n * (AuxNs6498 n)ᵀ ∧
    ∀ i j, (∃ v, v ᵥ* AuxNs6498 n = Pi.single i 1 + Pi.single j 1) ∧ ∃ v, v ᵥ* AuxNs6498 n = Pi.single i 1 - Pi.single j 1 := by
  let M := AuxNs6498 n
  let Λ := LinearMap.range M.vecMulLinear
  have r : ∀ a, M a ∈ Λ := fun a => ⟨Pi.single a 1, single_one_vecMul a M⟩
  have s : ∀ i, Pi.single 0 1 - Pi.single i 1 ∈ Λ := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ i h =>
      convert add_mem h (r i.castSucc) using 1
      ext j
      have := i.2
      simp only [M, AuxNs6498, of_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  refine ⟨Matrix.ext fun a b => ?_, fun i j => ⟨(?_ : _ ∈ Λ), (?_ : _ ∈ Λ)⟩⟩
  · change _ = (_ + _) ⬝ᵥ M b
    simp only [M, AuxNs6498, CartanMatrix.D, add_dotProduct, single_dotProduct, of_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · convert sub_mem (add_mem (r (Fin.last _)) (add_mem (s ⟨n + 1, by omega⟩) (s (Fin.last _)))) (add_mem (s i) (s j)) using 1
    rw [show M (Fin.last _) = Pi.single ⟨n + 1, by omega⟩ 1 + Pi.single (Fin.last _) 1 from funext fun j => by simp [M, AuxNs6498, Fin.last]]
    abel
  convert sub_mem (s j) (s i) using 1
  abel

end aux_sym_6671.LT.R
