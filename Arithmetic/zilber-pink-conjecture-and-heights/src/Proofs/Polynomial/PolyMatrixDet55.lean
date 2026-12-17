module
public import Proofs.Polynomial.PolyMatrixDet42

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def aux_sym_322 (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem sum_eq_lem_710 {n : ℕ} (x : Fin n → M.W) : aux_sym_47 M.W (aux_sym_322 K n) x () = ∑ i, x i := by
  simp [aux_sym_9294, aux_sym_322]

variable (c : AuxNs66 M) (n : ℕ) (N : ℤ)

def aux_decl_431 : M.Sub (Fin n) := aux_sym_3054 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit :=
    ((S ⊔ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) ⊓ aux_decl_431 c n N).map (aux_sym_322 K n)

def sumDef_129 (x : Fin n → M.W) : M.W := ∑ i : Fin n, aux_sym_297 c (N - i) (x i)

variable {c n N}

theorem aux_lem_16842 (x : Fin n → M.W) (i : Fin n) : aux_sym_297 c (N - i) (sumDef_129 c n N x) =
    aux_sym_297 c (N - i) (x i) := by
  rw [sumDef_129, map_sum, Finset.sum_eq_single i
    (fun j _ hj => aux_eq_zero_lem_1608 c (fun h => hj (Fin.ext (by omega))) _) (by simp), aux_eq_lem_2514]

theorem aux_lem_29006 {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  AuxStruct26.Sub.aux_lem_91 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem aux_iff_lem_2035 {x : Fin n → M.W} :
    x ∈ (aux_sym_3054 (aux_sym_212 c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (aux_sym_212 c.z (N - i + 1)).aux_sym_241 := by
  rw [aux_lem_5941]; simp only [add_sub_right_comm]

private theorem aux_eq_zero_lem_1001 {x : Fin n → M.W} (hx : x ∈ (aux_sym_3054 (aux_sym_212 c.z) n (N + 1)).1) (i : Fin n) :
    aux_sym_297 c (N - i) (x i) = 0 :=
  aux_iff_lem_744.1 (aux_iff_lem_2035.1 hx i) _ (lt_add_one _)

private theorem aux_eq_lem_5805 {d : Fin n → M.W} (hd : d ∈ (aux_decl_431 c n N).1) (i : Fin n) :
    aux_sym_297 c (N - i) (d i) = d i := by
  have h : d i ∈ (aux_sym_212 c.z (N - i) ⊓ aux_sym_212 c.z' (-(N - i))).aux_sym_241 := aux_lem_5941.1 hd i
  exact aux_eq_lem_15767 (AuxStruct26.Sub.aux_iff_lem_830.1 h).1 (AuxStruct26.Sub.aux_iff_lem_830.1 h).2

private theorem aux_mem_lem_1291 (x : Fin n → M.W) : (fun i : Fin n => aux_sym_297 c (N - i) (x i)) ∈ (aux_decl_431 c n N).1 := by
  unfold aux_decl_431
  exact aux_lem_5941.2 fun i => AuxStruct26.Sub.aux_iff_lem_830.2 ⟨aux_mem_lem_2020 c _ _, aux_mem_lem_2584 c _ _⟩

private theorem sum_eq_lem_827 {d : Fin n → M.W} (hd : d ∈ (aux_decl_431 c n N).1) :
    sumDef_129 c n N d = ∑ i, d i :=
  Finset.sum_congr rfl fun i _ => aux_eq_lem_5805 hd i

private theorem aux_mem_lem_574 {x : Fin n → M.W} (hx : x ∈ (aux_sym_3054 (aux_sym_212 c.z) n N).1) :
    x - (fun i : Fin n => aux_sym_297 c (N - i) (x i)) ∈ (aux_sym_3054 (aux_sym_212 c.z) n (N + 1)).1 :=
  aux_iff_lem_2035.2 fun i => aux_mem_lem_1949 (aux_lem_5941.1 hx i)

variable {S : M.Sub (Fin n)} (hS : S ≤ aux_sym_3054 (aux_sym_212 c.z) n N)
include hS

theorem aux_iff_lem_1583 {w : M.W} : w ∈ (lead c n N S).aux_sym_241 ↔ ∃ x ∈ S.1, sumDef_129 c n N x = w := by
  rw [lead, AuxStruct26.Sub.iff_of_matrix_lem_36]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hd⟩ := AuxStruct26.Sub.aux_iff_lem_49.1 hy
    obtain ⟨s, hs, u, hu, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_4.1 hy
    refine ⟨s, hs, ?_⟩
    rw [sum_eq_lem_710, ← sum_eq_lem_827 hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, map_add, aux_eq_zero_lem_1001 hu i, add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => aux_sym_297 c (N - i) (x i), AuxStruct26.Sub.aux_iff_lem_49.2 ⟨AuxStruct26.Sub.aux_iff_lem_4.2
      ⟨x, hx, _, neg_mem (aux_mem_lem_574 (hS hx)), by abel⟩, aux_mem_lem_1291 x⟩, ?_⟩
    rw [sum_eq_lem_710]
    rfl

theorem aux_lem_2339 : aux_sym_3844.aux_sym_6360 (lead c n N S) =
    aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) := by
  have aux_sym_5181 : (S ⊔ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) ⊓ aux_decl_431 c n N ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_322 K n) ⊥ = ⊥ := by
    refine le_bot_iff.1 (AuxStruct26.Sub.aux_iff_lem_969.2 fun y hy => AuxStruct26.Sub.aux_sym_334.2 ?_)
    obtain ⟨hT, h0⟩ := AuxStruct26.Sub.aux_iff_lem_49.1 hy
    have hd := (AuxStruct26.Sub.aux_iff_lem_49.1 hT).2
    have hs : ∑ j, y j = 0 := (sum_eq_lem_710 (K := K) y).symm.trans (congrFun (AuxStruct26.Sub.aux_sym_334.1 h0) ())
    refine funext fun i => ?_
    show y i = 0
    rw [← aux_eq_lem_5805 hd i, ← aux_lem_16842, sum_eq_lem_827 hd, hs, map_zero]
  have hinf : (S ⊔ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) ⊓ aux_decl_431 c n N ⊓ aux_sym_3054 (aux_sym_212 c.z) n (N + 1) = ⊥ := by
    refine le_bot_iff.1 (AuxStruct26.Sub.aux_iff_lem_969.2 fun y hy => AuxStruct26.Sub.aux_sym_334.2 (funext fun i => ?_))
    obtain ⟨hT, hy⟩ := AuxStruct26.Sub.aux_iff_lem_49.1 hy
    rw [← aux_eq_lem_5805 (AuxStruct26.Sub.aux_iff_lem_49.1 hT).2 i]
    exact aux_eq_zero_lem_1001 hy i
  have hsup : (S ⊔ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) ⊓ aux_decl_431 c n N ⊔ aux_sym_3054 (aux_sym_212 c.z) n (N + 1) =
      S ⊔ aux_sym_3054 (aux_sym_212 c.z) n (N + 1) := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le ?_ le_sup_right)
    refine AuxStruct26.Sub.aux_iff_lem_969.2 fun x hx => AuxStruct26.Sub.aux_iff_lem_4.2 ⟨fun i => aux_sym_297 c (N - i) (x i),
      AuxStruct26.Sub.aux_iff_lem_49.2 ⟨AuxStruct26.Sub.aux_iff_lem_4.2 ⟨x, hx, _, neg_mem (aux_mem_lem_574 (hS hx)), by abel⟩,
        aux_mem_lem_1291 x⟩, _, aux_mem_lem_574 (hS hx), by abel⟩
  have h1 := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_322 K n) ((S ⊔ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) ⊓ aux_decl_431 c n N)
  have h2 := aux_sym_3844.aux_eq_lem_14465 ((S ⊔ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) ⊓ aux_decl_431 c n N) (aux_sym_3054 (aux_sym_212 c.z) n (N + 1))
  have h3 := aux_sym_3844.aux_eq_lem_14465 S (aux_sym_3054 (aux_sym_212 c.z) n (N + 1))
  rw [aux_sym_5181, aux_sym_3844.aux_eq_zero_lem_1398] at h1
  rw [hsup, hinf, aux_sym_3844.aux_eq_zero_lem_1398] at h2
  rw [lead]
  linarith
omit hS

private theorem aux_eq_lem_10415 {n' : ℕ} {N' : ℤ} {A : M.Sub (Fin n)} {A' : M.Sub (Fin n')}
    (hA : A ≤ aux_sym_3054 (aux_sym_212 c.z) n N) (hA' : A' ≤ aux_sym_3054 (aux_sym_212 c.z) n' N')
    (h : ∀ w, (∃ x ∈ A.1, sumDef_129 c n N x = w) ↔ ∃ x ∈ A'.1, sumDef_129 c n' N' x = w) :
    lead c n N A = lead c n' N' A' :=
  le_antisymm (AuxStruct26.Sub.aux_le_lem_9455 fun w hw => (aux_iff_lem_1583 hA').2 ((h w).1 ((aux_iff_lem_1583 hA).1 hw)))
    (AuxStruct26.Sub.aux_le_lem_9455 fun w hw => (aux_iff_lem_1583 hA).2 ((h w).2 ((aux_iff_lem_1583 hA').1 hw)))

private theorem aux_eq_lem_779 (x : Fin n → M.W) :
    sumDef_129 c (n + 1) (N + 1) (Fin.cons 0 x : Fin (n + 1) → M.W) = sumDef_129 c n N x := by
  rw [sumDef_129, sumDef_129, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one,
    add_sub_add_right_eq_sub]

private theorem aux_eq_lem_9264 (h : N - n < -(c.R : ℤ)) (y : Fin (n + 1) → M.W) :
    sumDef_129 c n N (aux_sym_47 M.W (trunc K n (n + 1)) y) = sumDef_129 c (n + 1) N y := by
  rw [aux_sym_6670 (Nat.le_succ n), sumDef_129, sumDef_129, Fin.sum_univ_castSucc, Fin.val_last,
      aux_sym_8864 h, add_zero]
  rfl

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : AuxNs4727 M)

def aux_sym_124 (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (aux_decl_349 𝔟 (aux_sym_212 c.z) g (2 * c.R + 1) c.R)

private theorem aux_eq_lem_15513 :
    aux_decl_349 𝔟 (aux_sym_212 c.z) g n N ⊓ aux_sym_3054 (aux_sym_212 c.z) n (N + 1) = aux_decl_349 𝔟 (aux_sym_212 c.z) g n (N + 1) := by
  rw [aux_decl_349, aux_decl_349, inf_assoc, inf_eq_right.2 (aux_le_lem_3619 (aux_lem_13597 c.z) n N)]

variable (hg : g.det ≠ 0)
include hg

theorem aux_eq_lem_6577 (c : AuxNs66 M) : aux_sym_3844.aux_sym_6360 (aux_sym_124 𝔟 g c) = 𝔟.aux_sym_332 := by
  rw [aux_sym_124, aux_lem_2339 (aux_le_lem_6196 𝔟 (aux_sym_212 c.z)), aux_eq_lem_15513]
  exact aux_eq_lem_15658 𝔟 (aux_sym_212 c.z) hg (aux_eq_lem_14655 c.int (by omega)) (aux_eq_lem_2535 c.int (by omega))

private theorem aux_lem_13148 (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (aux_decl_349 𝔟 (aux_sym_212 c.z) g (n + 1) (N + 1)) =
        lead c n N (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) := by
  refine aux_eq_lem_10415 (aux_le_lem_6196 𝔟 _) (aux_le_lem_6196 𝔟 _) fun w => ?_
  rw [aux_eq_lem_3322 𝔟 (aux_sym_212 c.z) hg (aux_eq_lem_14655 c.int (m := N + 1) (by omega))]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, by rw [poly_eq_lem_30, aux_eq_lem_779]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, by rw [poly_eq_lem_30, aux_eq_lem_779]⟩

private theorem aux_eq_lem_6674 (h : N - n < -(c.R : ℤ)) :
    lead c (n + 1) N (aux_decl_349 𝔟 (aux_sym_212 c.z) g (n + 1) N) = lead c n N (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) := by
  refine aux_eq_lem_10415 (aux_le_lem_6196 𝔟 _) (aux_le_lem_6196 𝔟 _) fun w => ?_
  rw [← aux_eq_lem_11174 𝔟 (aux_sym_212 c.z) hg (aux_eq_lem_2535 c.int (m := N - n) h.le)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hy, aux_eq_lem_9264 h y⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact ⟨y, hy, (aux_eq_lem_9264 h y).symm⟩

theorem aux_lem_19918 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) =
    aux_sym_124 𝔟 g c := by
  induction n generalizing N with
  | zero => omega
  | succ n ih =>
    rcases h₀.lt_or_eq with h | rfl
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by ring⟩
      rw [aux_lem_13148 𝔟 hg (n := n) (N := N') (by omega)]
      apply ih <;> omega
    · by_cases hn : n = 2 * c.R
      · subst hn
        rfl
      · rw [aux_eq_lem_6674 𝔟 hg (n := n) (N := c.R) (by omega)]
        apply ih <;> omega

end aux_sym_10033.AuxNs1315
end aux_sym_4249
