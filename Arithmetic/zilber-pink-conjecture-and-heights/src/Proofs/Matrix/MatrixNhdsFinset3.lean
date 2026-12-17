import Proofs.Matrix.MatrixNhdsFinsetDefs

set_option autoImplicit false
set_option synthInstance.maxSize 4000
namespace aux_sym_6671.aux_sym_5183.T
open Matrix Finset aux_sym_6671.LT.R CartanMatrix

def aux_sym_98 (n : ℕ) (L : List (List ℤ)) (h : (L.map (aux_sym_6746 n)).Nodup := by decide +kernel) : Finset (aux_sym_8101 n) := ⟨L.map (aux_sym_6746 n), h⟩
def aux_sym_2697 := aux_sym_98 6
  [[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,1],[0,0,0,1,1,1],[0,1,0,1,1,1],[0,0,1,1,1,1],[0,1,1,1,1,1],[1,0,1,1,1,1],
   [1,1,1,1,1,1],[0,1,1,2,1,1],[1,1,1,2,1,1],[0,1,1,2,2,1],[1,1,2,2,1,1],[1,1,1,2,2,1],[0,1,1,2,2,2],[1,1,2,2,2,1],
   [1,1,1,2,2,2],[1,1,2,3,2,1],[1,1,2,2,2,2],[1,2,2,3,2,1],[1,1,2,3,2,2],[1,2,2,3,2,2],[1,1,2,3,3,2],[1,2,2,3,3,2],
   [1,2,2,4,3,2],[1,2,3,4,3,2],[2,2,3,4,3,2]]
def aux_sym_6329 := aux_sym_98 7
  [[0,0,0,0,0,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,1],[0,0,0,0,1,1,1],[0,0,0,1,1,1,1],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],
   [0,1,1,1,1,1,1],[1,0,1,1,1,1,1],[1,1,1,1,1,1,1],[0,1,1,2,1,1,1],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,1,1,1],
   [1,1,1,2,2,1,1],[0,1,1,2,2,2,1],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[0,1,1,2,2,2,2],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],
   [1,1,1,2,2,2,2],[1,2,2,3,2,1,1],[1,1,2,3,2,2,1],[1,1,2,2,2,2,2],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,1,2,3,2,2,2],
   [1,2,2,3,3,2,1],[1,2,2,3,2,2,2],[1,1,2,3,3,2,2],[1,2,2,4,3,2,1],[1,2,2,3,3,2,2],[1,1,2,3,3,3,2],[1,2,3,4,3,2,1],
   [1,2,2,4,3,2,2],[1,2,2,3,3,3,2],[2,2,3,4,3,2,1],[1,2,3,4,3,2,2],[1,2,2,4,3,3,2],[2,2,3,4,3,2,2],[1,2,3,4,3,3,2],
   [1,2,2,4,4,3,2],[2,2,3,4,3,3,2],[1,2,3,4,4,3,2],[2,2,3,4,4,3,2],[1,2,3,5,4,3,2],[2,2,3,5,4,3,2],[1,3,3,5,4,3,2],
   [2,3,3,5,4,3,2],[2,2,4,5,4,3,2],[2,3,4,5,4,3,2],[2,3,4,6,4,3,2],[2,3,4,6,5,3,2],[2,3,4,6,5,4,2],[2,3,4,6,5,4,3]]
theorem aux_lem_23961 {𝓜 : Set (aux_sym_8101 6)} (h : AuxStruct50 E₆) (m : ∀ μ ∈ 𝓜, AuxNs133 E₆ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : aux_sym_5197 E₆ 𝓜 := by
  have a : E₆ *ᵥ ![2, 0, 4, 3, 2, 1] = (3 : ℤ) • ![0, -1, 1, 0, 0, 0] := by decide +kernel
  refine aux_sym_8565 _ (fun x _ => aux_sym_205 (.inr rfl) a (b := ![-1, 0, 1, 0, -1, 1])
    (V := !![2, 1, 1, 2, 2, 0; 1, 2, 2, 3, 2, 1; 3, 2, 2, 4, 4, 0; 3, 3, 3, 6, 5, 1; 2, 2, 2, 4, 4, 1; 1, 1, 1, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![5, 4, 3, 2, 0] = univ.erase (1 : Fin 6) := by decide +kernel
  exact h.aux_sym_1205 (j := 1) (ϖ := Pi.single 5 1) (θ := ![1, 2, 2, 3, 2, 1]) (s := aux_sym_2697) (col := {0, 3, 5}) (g := ![5, 4, 3, 2, 0]) (k := 0)
    (β := aux_sym_98 6 [[1,1,1,1,0,0],[0,1,1,1,1,0],[0,1,1,2,1,1],[1,1,1,2,2,1]]) (by unfold AuxNs1526 Std; decide +kernel)
    (by unfold aux_sym_2591 aux_sym_9152; decide +kernel) (h.aux_sym_3 three_pos a (by decide +kernel)) l (h.aux_sym_82 m z c)
    (by rw [← e]; exact h.triv (aux_decl_49 (by decide +kernel) (by decide)) (aux_ne_zero_lem_955 (j := 2) l (h.aux_sym_82 m z c) (by decide +kernel)))
theorem aux_lem_19267 {𝓜 : Set (aux_sym_8101 7)} (h : AuxStruct50 E₇) (m : ∀ μ ∈ 𝓜, AuxNs133 E₇ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : aux_sym_5197 E₇ 𝓜 := by
  have a : E₇ *ᵥ ![0, 1, 0, 2, 3, 2, 1] = (2 : ℤ) • ![0, 0, -1, 0, 1, 0, 0] := by decide +kernel
  refine aux_sym_8565 _ (fun x _ => aux_sym_205 (.inl rfl) a (b := ![0, 1, 0, 0, 1, 0, 1])
    (V := !![2, 2, 3, 4, 3, 2, 1; 2, 3, 4, 6, 4, 3, 1; 3, 4, 6, 8, 6, 4, 2; 4, 5, 8, 12, 8, 6, 2;
      3, 3, 6, 9, 6, 5, 1; 2, 2, 4, 6, 4, 4, 1; 1, 1, 2, 3, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![6, 5, 4, 3, 1] = (univ.erase (0 : Fin 7)).erase 2 := by decide +kernel
  exact h.aux_sym_1205 (j := 0) (ϖ := Pi.single 6 1) (θ := ![2, 2, 3, 4, 3, 2, 1]) (s := aux_sym_6329) (col := {0, 3, 5}) (g := ![6, 5, 4, 3, 1]) (k := 0)
    (β := aux_sym_98 7 [[1,0,0,0,0,0,0],[1,1,2,2,2,1,0],[1,1,2,3,2,1,1],[1,2,2,3,2,2,1]]) (by unfold AuxNs1526 Std; decide +kernel)
    (by unfold aux_sym_2591 aux_sym_9152; decide +kernel) (h.aux_sym_3 two_pos a (by decide +kernel)) l (h.aux_sym_82 m z c)
    (by rw [e]; exact h.aux_lem_276 (θ := 0) (β := aux_sym_98 7 [[0,0,1,1,1,0,0],[0,1,1,1,1,1,0],[0,1,1,2,1,1,1]]) (by unfold aux_sym_2591 aux_sym_9152; decide +kernel) l (h.aux_sym_82 m z c))
theorem aux_lem_2867 {x y : aux_sym_8101 4} : aux_sym_995 (D 4) x y ↔ (x 0 + x 2) % 2 = (y 0 + y 2) % 2 ∧ (x 0 + x 3) % 2 = (y 0 + y 3) % 2 := by
  have : D 4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by decide
  simp only [aux_sym_995, this, funext_iff, Fin.forall_fin_succ, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨fun ⟨v, e⟩ => ?_, fun e => let d := x - y; ⟨![d 0 + d 1 + (d 2 + d 3) / 2, d 0 + 2 * d 1 + d 2 + d 3,
    d 1 + d 2 + (d 0 + d 3) / 2, d 1 + d 3 + (d 0 + d 2) / 2], ?_⟩⟩
  · simp at e; omega
  simp [d]; omega
theorem aux_lem_3567 {𝓜 : Set (aux_sym_8101 4)} (h : AuxStruct50 (D 4)) (m : ∀ μ ∈ 𝓜, AuxNs133 (D 4) μ) (z : ∃ x ∈ 𝓜, x ≠ 0) (o : ∀ x ∈ 𝓜, (x 0 + x 2) % 2 = 0) :
    aux_sym_5197 (D 4) 𝓜 := by
  refine aux_sym_8565 {0, ![1, -1, 1, 0], -![1, -1, 1, 0]} (fun x a => ?_) fun 𝓝 l c => ?_
  · have := o x a
    simp [aux_lem_2867]; omega
  have e : univ.image ![0, 1, 2] = univ.erase (3 : Fin 4) := by decide +kernel
  exact h.aux_sym_1205 (j := 3) (ϖ := Pi.single 0 1) (θ := 0) (s := aux_sym_98 4 [[0,0,0,0],[1,0,0,0],[1,1,0,0],[1,1,1,0],[1,1,0,1],[1,1,1,1],[1,2,1,1],[2,2,1,1]])
    (col := {1}) (g := ![0, 1, 2]) (k := 0) (β := aux_sym_98 4 [[0,0,0,1],[1,2,1,1]]) (by unfold AuxNs1526 Std; decide +kernel)
    (by unfold aux_sym_2591 aux_sym_9152; decide +kernel) (h.aux_sym_3 (v := ![1, 0, 1, 0]) two_pos (by decide +kernel) (by decide +kernel)) l (h.aux_sym_82 m z c)
    (by rw [← e]; exact h.triv (aux_decl_49 (by decide +kernel) (by decide)) (aux_ne_zero_lem_955 (j := 0) l (h.aux_sym_82 m z c) (by decide +kernel)))

end aux_sym_6671.aux_sym_5183.T
