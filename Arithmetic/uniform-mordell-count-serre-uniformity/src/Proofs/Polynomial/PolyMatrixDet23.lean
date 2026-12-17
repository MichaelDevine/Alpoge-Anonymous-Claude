module

public import Proofs.Polynomial.PolyMatrixDet11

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
  simp only [aux_sym_9294, aux_sym_322, one_smul]

variable (c : AuxNs66 M) (n : ℕ) (N : ℤ)

def aux_decl_431 : M.Sub (Fin n) := aux_sym_3054 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit := ((S ⊔ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) ⊓ aux_decl_431 c n N).map (aux_sym_322 K n)

def sumDef_129 (x : Fin n → M.W) : M.W := ∑ i : Fin n, aux_sym_297 c (N - i) (x i)

variable {c n N}

theorem aux_lem_16842 (x : Fin n → M.W) (i : Fin n) : aux_sym_297 c (N - i) (sumDef_129 c n N x) = aux_sym_297 c (N - i) (x i) := by
  rw [sumDef_129, map_sum, Finset.sum_eq_single i (fun k _ hk => aux_eq_zero_lem_1608 c (by omega) _) (by simp), aux_eq_lem_2514]

theorem aux_lem_29006 {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  aux_lem_91 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem aux_iff_lem_802 {x : Fin n → M.W} :
    x ∈ (aux_sym_3054 (aux_sym_212 c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (aux_sym_212 c.z (N - i + 1)).aux_sym_241 := by
  simp only [aux_lem_5941, add_sub_right_comm]

private theorem aux_eq_lem_5805 {d : Fin n → M.W} (hd : d ∈ (aux_decl_431 c n N).1) (i : Fin n) :
    aux_sym_297 c (N - i) (d i) = d i := aux_eq_lem_15767 (aux_lem_5941.1 hd i).1 (aux_lem_5941.1 hd i).2

private theorem aux_mem_lem_1291 (x : Fin n → M.W) : (fun i : Fin n => aux_sym_297 c (N - i) (x i)) ∈ (aux_decl_431 c n N).1 :=
  aux_lem_5941.2 fun _ => aux_iff_lem_830.2 ⟨aux_mem_lem_2020 c _ _, aux_mem_lem_2584 c _ _⟩

variable {S : M.Sub (Fin n)} (hS : S ≤ aux_sym_3054 (aux_sym_212 c.z) n N)
include hS

theorem aux_iff_lem_1583 {w : M.W} : w ∈ (lead c n N S).aux_sym_241 ↔ ∃ x ∈ S.1, sumDef_129 c n N x = w := by
  simp only [lead, iff_of_matrix_lem_36, sum_eq_lem_710]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := aux_iff_lem_4.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← aux_eq_lem_5805 hd' i, Pi.add_apply, map_add, aux_iff_lem_744.1 (aux_iff_lem_802.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨aux_iff_lem_4.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, aux_mem_lem_1291 x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (aux_iff_lem_802.2 fun i => aux_mem_lem_1949 (aux_lem_5941.1 (hS hx) i))

theorem aux_lem_2339 : aux_sym_3844.aux_sym_6360 (lead c n N S) = aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) := by
  set P := aux_sym_3054 (aux_sym_212 c.z) n (N + 1)
  have ker : (S ⊔ P) ⊓ aux_decl_431 c n N ⊓ Sub.aux_sym_254 (aux_sym_322 K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀ : sumDef_129 c n N d = 0 := by
      have := congrFun (aux_sym_334.1 (iff_of_matrix_lem.1 hd.2)) ()
      rw [sum_eq_lem_710] at this
      exact (Finset.sum_congr rfl fun i _ => aux_eq_lem_5805 hd.1.2 i).trans this
    refine aux_sym_334.2 (funext fun i => ?_)
    rw [← aux_eq_lem_5805 hd.1.2 i, ← aux_lem_16842, h₀, map_zero, Pi.zero_apply]
  have aux_sym_9193 : (S ⊔ P) ⊓ aux_decl_431 c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    aux_sym_334.2 (funext fun i => aux_eq_zero_lem_322 (aux_iff_lem_802.1 hd.2 i) (aux_lem_5941.1 hd.1.2 i).2)
  have span : (S ⊔ P) ⊓ aux_decl_431 c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht : (x - fun i : Fin n => aux_sym_297 c (N - i) (x i)) ∈ P.1 :=
      aux_iff_lem_802.2 fun i => aux_mem_lem_1949 (aux_lem_5941.1 (hS hx) i)
    refine aux_iff_lem_4.2 ⟨_, ⟨aux_iff_lem_4.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, aux_mem_lem_1291 x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_322 K n) ((S ⊔ P) ⊓ aux_decl_431 c n N)
  have h₂ := aux_sym_3844.aux_eq_lem_14465 ((S ⊔ P) ⊓ aux_decl_431 c n N) P
  have h₃ := aux_sym_3844.aux_eq_lem_14465 S P
  rw [ker, aux_sym_3844.aux_eq_zero_lem_1398] at h₁
  rw [aux_sym_9193, span, aux_sym_3844.aux_eq_zero_lem_1398] at h₂
  rw [lead]
  linarith
omit hS

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : AuxNs4727 M)

def aux_sym_124 (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (aux_decl_349 𝔟 (aux_sym_212 c.z) g (2 * c.R + 1) c.R)

variable (hg : g.det ≠ 0)
include hg

theorem aux_eq_lem_6577 (c : AuxNs66 M) : aux_sym_3844.aux_sym_6360 (aux_sym_124 𝔟 g c) = 𝔟.aux_sym_332 := by
  rw [aux_sym_124, aux_lem_2339 (aux_le_lem_6196 _ _), ← aux_eq_lem_15658 𝔟 (aux_sym_212 c.z) hg (N := c.R) (n := 2 * c.R)
    (aux_eq_lem_14655 c.int (by omega)) (aux_eq_lem_2535 c.int (by omega)), aux_decl_349, inf_assoc,
    inf_eq_right.2 (aux_le_lem_3619 (aux_lem_13597 _) _ _), aux_decl_349]

private theorem aux_lem_13148 (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (aux_decl_349 𝔟 (aux_sym_212 c.z) g (n + 1) (N + 1)) = lead c n N (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) := by
  have cons : ∀ x : Fin n → M.W, sumDef_129 c (n + 1) (N + 1) (Fin.cons 0 x) = sumDef_129 c n N x := fun x => by
    simp [sumDef_129, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [aux_iff_lem_1499, aux_iff_lem_1499, aux_iff_lem_1583 (aux_le_lem_6196 _ _), aux_iff_lem_1583 (aux_le_lem_6196 _ _),
    aux_eq_lem_3322 𝔟 _ hg (aux_eq_lem_14655 c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, poly_eq_lem_30, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, poly_eq_lem_30, cons]⟩

private theorem aux_eq_lem_6674 (h : N - n < -c.R) :
    lead c (n + 1) N (aux_decl_349 𝔟 (aux_sym_212 c.z) g (n + 1) N) = lead c n N (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) := by
  have init : ∀ x : Fin (n + 1) → M.W, sumDef_129 c (n + 1) N x = sumDef_129 c n N (aux_sym_47 M.W (trunc K n (n + 1)) x) :=
    fun x => by
      rw [aux_sym_6670 n.le_succ, sumDef_129, Fin.sum_univ_castSucc, Fin.val_last, aux_sym_8864 h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [aux_iff_lem_1499, aux_iff_lem_1499, aux_iff_lem_1583 (aux_le_lem_6196 _ _), aux_iff_lem_1583 (aux_le_lem_6196 _ _),
    ← aux_eq_lem_11174 𝔟 _ hg (aux_eq_lem_2535 c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩

theorem aux_lem_19918 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) = aux_sym_124 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩ : ∃ b, n = 2 * c.R + 1 + a + b := ⟨n - (2 * c.R + 1 + a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, aux_eq_lem_6674 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [aux_sym_124, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← aux_lem_13148 𝔟 hg (N := c.R + a) (by omega), Nat.cast_succ, add_assoc (c.R : ℤ)]
      rfl

end aux_sym_10033.AuxNs1315
end aux_sym_4249
