import Proofs.IntermediateField.IntermediateFieldMatrixTraceIff
import Proofs.Polynomial.PolyMatrixSubmodule22
import Proofs.Matrix.MatrixDetRingHom36

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5183
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : aux_sym_8101 r} {s : Finset (aux_sym_8101 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} {a b k : Fin (n + 1)} {p q : s}

variable (g) in
def aux_sym_6987 (k : Fin (n + 1)) : aux_sym_8101 r := ∑ i with i.1 < k.1, Pi.single (g i) 1
variable (A ϖ g) in
def aux_sym_78 (m : aux_sym_8101 r) : Finset (Fin (n + 1)) := {k | ∃ l, aux_sym_6987 g k ⬝ᵥ wt A ϖ m < aux_sym_6987 g l ⬝ᵥ wt A ϖ m}
variable (s g) in
def aux_sym_2733 (a b : Fin (n + 1)) : aux_sym_9930 s := of fun p q => if q.1 = p.1 + (aux_sym_6987 g b - aux_sym_6987 g a) then 1 else 0
variable (s g) in
def aux_sym_1872 (m : aux_sym_8101 r) : Matrix s (Fin (n + 1)) ℂ := of fun p k => if p.1 = m + aux_sym_6987 g k then 1 else 0
variable (A ϖ s g) in
def AuxNs30 {R : Type} [CommRing R] (x : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix s s R := of fun p q =>
  if ∀ j ∉ univ.image g, p.1 j = q.1 j then aux_sym_6281 x (aux_sym_78 A ϖ g p) (aux_sym_78 A ϖ g q) else 0
theorem aux_eq_zero_lem_2065 : aux_sym_6987 g 0 = 0 := by simp [aux_sym_6987]
theorem aux_eq_lem_4544 (i : Fin n) : aux_sym_6987 g i.succ - aux_sym_6987 g i.castSucc = Pi.single (g i) 1 := by
  rw [aux_sym_6987, aux_sym_6987, show univ.filter (fun j : Fin n => j.1 < i.succ.1) = insert i (univ.filter fun j => j.1 < i.castSucc.1) from
    Finset.ext fun j => by simp [Fin.ext_iff]; omega, sum_insert (by simp), add_sub_cancel_right]
theorem aux_eq_zero_lem_1717 : ∀ j ∉ univ.image g, (aux_sym_6987 g b - aux_sym_6987 g a) j = 0 := fun j h => by
  simp [aux_sym_6987, Pi.single_eq_of_ne fun e : j = g _ => h (e ▸ mem_image_of_mem g (mem_univ _))]
theorem aux_eq_lem_14216 {m m' : aux_sym_8101 r} (h : ∀ i, wt A ϖ m (g i) = wt A ϖ m' (g i)) : aux_sym_78 A ϖ g m = aux_sym_78 A ϖ g m' := by
  simp only [aux_sym_78, aux_sym_6987, sum_dotProduct, single_dotProduct, h]
theorem aux_eq_lem_3186 : (aux_sym_2733 s g a b)ᵀ = aux_sym_2733 s g b a := Matrix.ext fun p q => if_congr (by grind) rfl rfl
theorem eq_of_complex_lem_952 {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + (aux_sym_6987 g b - aux_sym_6987 g a) → d q = d' p) :
    aux_sym_2733 s g a b * diagonal d = diagonal d' * aux_sym_2733 s g a b := aux_lem_11769 fun p q n => h p q (ite_ne_right_iff.1 n).1

variable (w : aux_sym_10804 A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w
theorem aux_eq_lem_2702 (i : Fin n) : aux_sym_3073 A ϖ s col (Pi.single (g i) 1) = aux_sym_2733 s g i.castSucc i.succ := Matrix.ext fun p q => by
  rw [w.aux_eq_lem_2063, aux_sym_2733, aux_eq_lem_4544]; rfl
theorem aux_eq_zero_lem_1955 (h : AuxStruct17 a b) : aux_sym_2733 s g a b ∈ aux_decl_370 A ϖ s col (univ.image g) ∧ aux_sym_2733 s g a b * aux_sym_2733 s g a b = 0 := by
  have e := fun i => w.aux_lem_3710 (mem_image_of_mem g (mem_univ i))
  rcases h with h | h
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = a ∧ i.succ = b := ⟨⟨a, by omega⟩, rfl, Fin.ext h⟩
    exact aux_eq_lem_2702 w i ▸ ⟨aux_mem_lem_1690 (e i), (w.aux_eq_zero_lem_1554 (e i)).2.2⟩
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = b ∧ i.succ = a := ⟨⟨b, by omega⟩, rfl, Fin.ext h⟩
    rw [← aux_eq_lem_3186, ← transpose_mul, ← aux_eq_lem_2702 w i, (w.aux_eq_zero_lem_1554 (e i)).2.2]
    exact ⟨w.aux_mem_lem_2144 (e i), rfl⟩
theorem aux_lem_2951 {C : aux_sym_9930 s} (h : ∀ a b, a ≠ b → C * aux_sym_2733 s g a b = aux_sym_2733 s g a b * C) : aux_sym_1951 (aux_decl_370 A ϖ s col (univ.image g)) C := fun _ m =>
  sub_eq_zero.1 (mem_lowerBounds.1 w.aux_sym_218.2 (aux_sym_5862 C ⊥) ⟨fun _ u _ v => have := And.intro (sub_eq_zero.1 u) (sub_eq_zero.1 v)
    sub_eq_zero.2 (Commute.sub_right (.mul_right this.1 this.2) (.mul_right this.2 this.1)), forall_mem_image.2 fun i _ => by
      rw [aux_eq_lem_2702 w, aux_eq_lem_3186]
      exact ⟨sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne), sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne')⟩⟩ m)
include c
theorem aux_eq_zero_lem_1892 (k l : Fin (n + 1)) : aux_sym_6987 g k ⬝ᵥ A *ᵥ aux_sym_6987 g l =
    1 - (if k = 0 then 1 else 0) - (if l = 0 then 1 else 0) + if k = l then 1 else 0 := by
  induction k using Fin.induction with
  | zero => simp [aux_eq_zero_lem_2065, eq_comm]
  | succ i ih =>
    rw [eq_add_of_sub_eq (aux_eq_lem_4544 i), add_dotProduct, ih, w.aux_sym_7769]
    clear ih
    induction l using Fin.induction with
    | zero => simp [aux_eq_zero_lem_2065]
    | succ j ih =>
      rw [eq_add_of_sub_eq (aux_eq_lem_4544 j), add_dotProduct, show Pi.single (g j) 1 ⬝ᵥ A *ᵥ Pi.single (g i) 1 = CartanMatrix.A n j i by
        simp [← c]]
      simp only [CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at ih ⊢
      grind
theorem aux_lem_21597 (h : a ≠ b) : aux_sym_9152 A (univ.image g) (aux_sym_6987 g b - aux_sym_6987 g a) :=
  ⟨by simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, aux_eq_zero_lem_1892 w c]; grind, aux_eq_zero_lem_1717⟩
theorem aux_lem_19808 (h : m ∈ s) (a b : Fin (n + 1)) : aux_sym_6987 g b ⬝ᵥ wt A ϖ m - aux_sym_6987 g a ⬝ᵥ wt A ϖ m =
    (if a ∈ aux_sym_78 A ϖ g m then 1 else 0) - if b ∈ aux_sym_78 A ϖ g m then 1 else 0 := by
  have k : ∀ a b, aux_sym_6987 g b ⬝ᵥ wt A ϖ m - aux_sym_6987 g a ⬝ᵥ wt A ϖ m ≤ 1 := fun a b => (eq_or_ne a b).elim (by simp [·])
    fun e => (sub_dotProduct _ _ _).symm.trans_le (w.up (aux_lem_21597 w c e) h).2.2
  simp only [aux_sym_78, mem_filter, mem_univ, true_and]
  split_ifs with u v v
  · obtain ⟨⟨x, u⟩, y, v⟩ := And.intro u v
    linarith [k a y, k b x]
  · obtain ⟨x, u⟩ := u
    linarith [k a b, not_lt.1 (not_exists.1 v x)]
  · obtain ⟨x, v⟩ := v
    linarith [k b a, not_lt.1 (not_exists.1 u x)]
  · linarith [not_lt.1 (not_exists.1 u b), not_lt.1 (not_exists.1 v a)]
theorem aux_mem_lem_685 (h : m ∈ s) (i : Fin n) : wt A ϖ m (g i) =
    (if i.castSucc ∈ aux_sym_78 A ϖ g m then 1 else 0) - if i.succ ∈ aux_sym_78 A ϖ g m then 1 else 0 := by
  rw [← aux_lem_19808 w c h, ← sub_dotProduct, aux_eq_lem_4544, single_dotProduct, one_mul]
theorem aux_lem_30114 (h : m ∈ s) (e : a ≠ b) : m + (aux_sym_6987 g b - aux_sym_6987 g a) ∈ s ↔ a ∈ aux_sym_78 A ϖ g m ∧ b ∉ aux_sym_78 A ϖ g m := by
  rw [(w.up (aux_lem_21597 w c e) h).1, sub_dotProduct, aux_lem_19808 w c h]
  grind
theorem aux_lem_19389 (h : m ∈ s) (e : a ≠ b) (h' : m + (aux_sym_6987 g b - aux_sym_6987 g a) ∈ s) :
    aux_sym_78 A ϖ g (m + (aux_sym_6987 g b - aux_sym_6987 g a)) = insert b ((aux_sym_78 A ϖ g m).erase a) := Finset.ext fun k => by
  have a1 := (aux_lem_30114 w c h e).1 h'
  have a2 := (aux_lem_30114 w c h' e.symm).1 (by simpa [add_assoc] using h)
  have a3 := aux_lem_19808 w c h' k a
  have aux_sym_6438 := aux_lem_19808 w c h k a
  simp only [w.aux_sym_4203, mulVec_sub, dotProduct_sub, aux_eq_zero_lem_1892 w c] at a3
  grind
theorem aux_eq_lem_5606 (h : m ∈ s) (e : aux_sym_78 A ϖ g m = {a}) (b : Fin (n + 1)) :
    m + (aux_sym_6987 g b - aux_sym_6987 g a) ∈ s ∧ aux_sym_78 A ϖ g (m + (aux_sym_6987 g b - aux_sym_6987 g a)) = {b} := by
  by_cases q : a = b
  · simpa [← q] using ⟨h, e⟩
  have := (aux_lem_30114 w c h q).2 (by simp [e, Ne.symm q])
  exact ⟨this, by simp [aux_lem_19389 w c h q this, e]⟩
theorem matrix_complex_eq_lem_54 : AuxNs30 A ϖ s g (1 : Matrix _ _ ℂ) = 1 := Matrix.ext fun p q => by
  rw [AuxNs30, of_apply, aux_lem_31916, ← ite_and, one_apply]
  refine if_congr ⟨fun h => Subtype.ext (sub_eq_zero.1 (w.aux_sym_11028 (fun j u => sub_eq_zero.2 (h.1 j u)) (forall_mem_image.2 fun i _ => ?_))),
    fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩⟩ rfl rfl
  simpa [aux_mem_lem_685 w c p.2, aux_mem_lem_685 w c q.2, h.2] using (w.aux_sym_197 (v := Pi.single (g i) 1) q p).symm
theorem eq_of_matrix_complex_lem_125 (h : AuxStruct17 a b) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℂ) :
    AuxNs30 A ϖ s g (x * transvection a b t) = AuxNs30 A ϖ s g x * (1 + t • aux_sym_2733 s g a b) := Matrix.ext fun p q => by
  have e : b ≠ a := by rintro rfl; simp [AuxStruct17] at h
  rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, ← aux_eq_lem_3186, mul_apply]
  simp only [AuxNs30, of_apply, mem_of_matrix_finset_lem h, ← aux_lem_30114 w c q.2 e, transpose_apply, aux_sym_2733]
  by_cases u : q.1 + (aux_sym_6987 g a - aux_sym_6987 g b) ∈ s
  · rw [sum_eq_single ⟨_, u⟩ (fun k _ n => by rw [if_neg (mt Subtype.ext n), mul_zero]) (by simp), aux_lem_19389 w c q.2 e u]
    simp +contextual only [u, Pi.add_apply, aux_eq_zero_lem_1717, if_true, add_zero, not_false_eq_true]
    split_ifs <;> simp
  · rw [sum_eq_zero fun k _ => by rw [if_neg (ne_of_mem_of_not_mem k.2 u), mul_zero]]
    simp [u]
variable (h : m ∈ s) (e : aux_sym_78 A ϖ g m = {0})
include h e
theorem aux_sym_151 (k : Fin (n + 1)) : m + aux_sym_6987 g k ∈ s ∧ aux_sym_78 A ϖ g (m + aux_sym_6987 g k) = {k} := by simpa [aux_eq_zero_lem_2065] using aux_eq_lem_5606 w c h e k
theorem aux_sym_8287 {κ : Type} (M : Matrix κ s ℂ) (i : κ) (k : Fin (n + 1)) : (M * aux_sym_1872 s g m) i k = M i ⟨_, (aux_sym_151 w c h e k).1⟩ := by
  rw [mul_apply, sum_eq_single ⟨_, (aux_sym_151 w c h e k).1⟩ (fun k _ n => by simp [aux_sym_1872, mt Subtype.ext n]) (by simp)]
  simp [aux_sym_1872]
theorem aux_sym_5487 : (aux_sym_1872 s g m)ᵀ * aux_sym_1872 s g m = 1 := Matrix.ext fun k l => (aux_sym_8287 w c h e _ k l).trans (if_congr ⟨fun u => singleton_injective
  ((aux_sym_151 w c h e k).2.symm.trans ((congrArg _ u.symm).trans (aux_sym_151 w c h e l).2)), fun u => u ▸ rfl⟩ rfl rfl)
theorem aux_sym_4453 (u : a ≠ b) : aux_sym_2733 s g a b * aux_sym_1872 s g m = aux_sym_1872 s g m * single a b (1 : ℂ) := Matrix.ext fun p l => by
  rw [aux_sym_8287 w c h e, aux_sym_2733, of_apply]
  by_cases v : l = b
  · rw [v, mul_single_apply_same, mul_one]
    exact if_congr (by grind) rfl rfl
  · rw [mul_single_apply_of_ne _ _ _ _ _ v]
    refine if_neg fun z => v (mem_singleton.1 ((aux_sym_151 w c h e l).2 ▸ ((aux_lem_30114 w c (aux_sym_151 w c h e l).1 u.symm).1 ?_).1)).symm
    simp [show m + aux_sym_6987 g l = _ from z, add_assoc]

end aux_sym_6671.aux_sym_5183
