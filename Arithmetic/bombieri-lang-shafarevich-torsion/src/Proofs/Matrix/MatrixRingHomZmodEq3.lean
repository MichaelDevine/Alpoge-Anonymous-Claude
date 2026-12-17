import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs5142
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem matrix_eq_lem_82 (L : aux_sym_9716.aux_sym_10109 Γ ι) (s : Γ) : (L.pow ι).ρ s = blockDiagonal fun _ => L.ρ s := rfl
theorem matrix_eq_lem_287 (L : aux_sym_9716.aux_sym_10109 Γ ι) : (L.pow ι).j = blockDiagonal fun _ => L.j := rfl

def ev (n : ℕ+) : aux_sym_9716.aux_sym_6885 →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp aux_sym_9716.aux_sym_6885.subtype

theorem aux_lem_6856 (n : ℕ+) {κ μ : Type} (u : Matrix κ μ aux_sym_9716.aux_sym_6885) : aux_sym_9716.aux_sym_3555 n u = u.map (ev n) := rfl

theorem aux_eq_lem_5339 (n : ℕ+) (a b : Matrix ι ι aux_sym_9716.aux_sym_6885) : aux_sym_9716.aux_sym_3555 n (a * b) = aux_sym_9716.aux_sym_3555 n a * aux_sym_9716.aux_sym_3555 n b := by
  rw [aux_lem_6856, aux_lem_6856, aux_lem_6856, Matrix.map_mul]

theorem aux_sym_2873 (n : ℕ+) : aux_sym_9716.aux_sym_3555 n (1 : Matrix ι ι aux_sym_9716.aux_sym_6885) = 1 := by
  rw [aux_lem_6856, Matrix.map_one _ (map_zero _) (map_one _)]

theorem matrix_eq_lem_87 (n : ℕ+) (a : Matrix ι ι aux_sym_9716.aux_sym_6885) :
    aux_sym_9716.aux_sym_3555 n (blockDiagonal fun _ : ι => a) = blockDiagonal fun _ : ι => aux_sym_9716.aux_sym_3555 n a := by
  rw [aux_lem_6856, aux_lem_6856, blockDiagonal_map _ _ (map_zero _)]

section
variable {R : Type} [Ring R]

theorem matrix_lem_59 (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (A * blockDiagonal fun _ : ι => D).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      A.submatrix (fun i => (i, k)) (fun i => (i, k')) * D := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem matrix_lem_149 (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (blockDiagonal (fun _ : ι => D) * A).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      D * A.submatrix (fun i => (i, k)) (fun i => (i, k')) := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]
end

theorem mem_of_matrix_lem_8 (L : aux_sym_9716.aux_sym_10109 Γ ι) {u : Matrix (ι × ι) (ι × ι) ℤ}
    (hu : u ∈ aux_sym_9716.Hom (L.pow ι) (L.pow ι) ⊤) (k k' : ι) :
    u.submatrix (fun i => (i, k)) (fun i => (i, k')) ∈ aux_sym_9716.Hom L L ⊤ := by
  have hu' : _ ∧ _ := hu
  refine (show _ ∧ _ from ⟨?_, fun s _ => ?_⟩)
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k'))) hu'.1
    simp only [matrix_eq_lem_287, matrix_lem_59, matrix_lem_149] at h
    exact h
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k')))
      (hu'.2 s trivial)
    simp only [matrix_eq_lem_82, matrix_lem_59, matrix_lem_149] at h
    exact h

theorem aux_lem_290 (L : aux_sym_9716.aux_sym_10109 Γ ι) (n : ℕ+) (φ : Matrix ι ι (ZMod n))
    (hφ : ∀ u ∈ aux_sym_9716.Hom L L ⊤, φ * aux_sym_9716.aux_sym_364 (ZMod n) u = aux_sym_9716.aux_sym_364 (ZMod n) u * φ)
    {u : Matrix (ι × ι) (ι × ι) ℤ} (hu : u ∈ aux_sym_9716.Hom (L.pow ι) (L.pow ι) ⊤) :
    blockDiagonal (fun _ : ι => φ) * aux_sym_9716.aux_sym_364 (ZMod n) u =
      aux_sym_9716.aux_sym_364 (ZMod n) u * blockDiagonal (fun _ : ι => φ) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h := congrFun (congrFun (hφ _ (mem_of_matrix_lem_8 L hu k k')) i) i'
  have e1 := congrFun (congrFun (matrix_lem_149 (aux_sym_9716.aux_sym_364 (ZMod n) u) φ k k') i) i'
  have e2 := congrFun (congrFun (matrix_lem_59 (aux_sym_9716.aux_sym_364 (ZMod n) u) φ k k') i) i'
  simp only [submatrix_apply] at e1 e2
  rw [e1, e2]
  exact h

def aux_sym_10539 (n : ℕ+) : (ι × ι → ZMod n) →+ Matrix ι ι (ZMod n) where
  toFun p := Matrix.of fun i k => p (i, k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem eq_of_zmod_lem_287 (n : ℕ+) (p : ι × ι → ZMod n) (i k : ι) : aux_sym_10539 n p i k = p (i, k) := rfl

theorem matrix_eq_of_zmod_lem_11 (n : ℕ+) (D : Matrix ι ι (ZMod n)) (p : ι × ι → ZMod n) :
    aux_sym_10539 n (blockDiagonal (fun _ : ι => D) *ᵥ p) = D * aux_sym_10539 n p := by
  ext i k
  simp [eq_of_zmod_lem_287, mulVec, dotProduct, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem aux_lem_76 (n : ℕ+) (x : Matrix ι ι (ZMod n)) : -x = ((n : ℕ) - 1) • x := by
  have h : (n : ℕ) • x = 0 := by ext i j; simp
  rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr n.ne_zero), h]

theorem sum_eq_of_matrix_zmod_lem_12 (n : ℕ+) (a : Matrix ι ι (ZMod n)) (f : Γ → Matrix ι ι (ZMod n)) (l : List Γ) :
    a * (l.map f).sum = (l.map fun s => a * f s).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

def S (L : aux_sym_9716.aux_sym_10109 Γ ι) (n : ℕ+) : AddSubgroup (ι × ι → ZMod n) where
  carrier := {p | ∃ l : List Γ, aux_sym_10539 n p = (l.map fun s => aux_sym_9716.aux_sym_3555 n (L.ρ s)).sum}
  zero_mem' := ⟨[], by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l ++ l', by simp [map_add, hl, hl']⟩
  neg_mem' := by
    rintro a ⟨l, hl⟩
    refine ⟨(List.replicate ((n : ℕ) - 1) l).flatten, ?_⟩
    rw [map_neg, hl, aux_lem_76]
    simp only [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

theorem aux_sym_472 (L : aux_sym_9716.aux_sym_10109 Γ ι) (n : ℕ+) : aux_sym_9716.Stab (L.pow ι) n (S L n) := by
  rintro t p ⟨l, hl⟩
  refine ⟨l.map (t * ·), ?_⟩
  rw [matrix_eq_lem_82, matrix_eq_lem_87, matrix_eq_of_zmod_lem_11, hl, sum_eq_of_matrix_zmod_lem_12, List.map_map]
  simp [Function.comp_def, map_mul, aux_eq_lem_5339]

theorem aux_decl_21 (L : aux_sym_9716.aux_sym_10109 Γ ι) (X : ℕ) (h : aux_sym_9716.Sub (L.pow ι) X) : aux_sym_9716.aux_sym_7606 L X := by
  intro n
  obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := h n (S L n) (aux_sym_472 L n)
  refine ⟨N, hN, hNX, fun φ hφ => ?_⟩
  let v : ι × ι → ZMod n := fun p => (1 : Matrix ι ι (ZMod n)) p.1 p.2
  have hv1 : aux_sym_10539 n v = 1 := by ext i k; rfl
  have aux_sym_6589 : v ∈ S L n := ⟨[1], by rw [hv1]; simp [aux_sym_2873]⟩
  obtain ⟨q, hq⟩ := h2 v aux_sym_6589
  have hc := aux_lem_290 L n φ hφ hu
  have key : N • (blockDiagonal (fun _ : ι => φ) *ᵥ v) ∈ S L n := by
    rw [← mulVec_smul, ← hq, mulVec_mulVec, hc, ← mulVec_mulVec]
    exact h1 _
  obtain ⟨l, hl⟩ := key
  refine ⟨l, ?_⟩
  rw [← hl, map_nsmul, matrix_eq_of_zmod_lem_11, hv1, mul_one]

end aux_sym_9716.P.AuxNs5142

theorem aux_sym_9716.P.aux_sym_4418 : aux_sym_9716.AuxNs5142 := by
  intro Γ ι _ _ _ L X h
  exact aux_sym_9716.P.AuxNs5142.aux_decl_21 L X h
