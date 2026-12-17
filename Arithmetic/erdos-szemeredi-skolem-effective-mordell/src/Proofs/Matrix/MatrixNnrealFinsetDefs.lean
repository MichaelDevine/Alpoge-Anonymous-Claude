module

public import Proofs.Matrix.MatrixNnrealLe

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2498

structure AuxNs2430 (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure AuxNs2430.MatrixStruct (τ τ' : AuxNs2430 C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem le_of_matrix_lem_74 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))

omit [Fintype C] in
theorem le_of_matrix_lem_52 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by simpa [one_apply] using h
  exact le_rfl

theorem AuxNs2430.aux_exists_lem_422 (τ : AuxNs2430 C R) : ∃ f g, τ.MatrixStruct τ f g := by
  classical
  exact ⟨1, 1, le_of_matrix_lem_52, le_of_matrix_lem_52, vecMul_one _, by simp⟩

theorem AuxNs2430.aux_exists_lem_399 (τ τ' τ'' : AuxNs2430 C R) (h : ∃ f g, τ.MatrixStruct τ' f g) (h' : ∃ f g, τ'.MatrixStruct τ'' f g) :
    ∃ f g, τ.MatrixStruct τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f' * f, g' * g, le_of_matrix_lem_74 h'.col h.col, le_of_matrix_lem_74 h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]

instance : Preorder (AuxNs2430 C R) where
  le τ τ' := ∃ f g, τ.MatrixStruct τ' f g
  le_refl := AuxNs2430.aux_exists_lem_422
  le_trans := AuxNs2430.aux_exists_lem_399

theorem AuxNs2430.aux_exists_lem_366 (τ : AuxNs2430 C R) : ∃ f g, τ.MatrixStruct ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e) : c' = c).ge
  · ext c
    simp [vecMul_diagonal]

instance : OrderTop (AuxNs2430 C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := AuxNs2430.aux_exists_lem_366

variable (r : AuxNs1445 C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

open Classical in
def aux_sym_281 (τ : ι → AuxNs2430 C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def aux_sym_249 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def aux_sym_363 (τ : ι → AuxNs2430 C R) : ℝ≥0 := r.N Prod.snd Prod.snd (aux_sym_281 τ)
def aux_sym_21 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (aux_sym_281 τ) (aux_sym_249 τ t))

theorem le_of_matrix_lem_146 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) : aux_sym_363 r τ ≤ aux_sym_21 r τ t := le_of_matrix_lem_165 r _ _ _ _ _

theorem matrix_le_lem_22 (τ : ι → AuxNs2430 C R) : aux_sym_21 r τ (0 : Matrix κ ι ℚ) ≤ aux_sym_363 r τ := by
  classical
  refine aux_sym_351 r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [aux_sym_249]

theorem le_of_matrix_lem_89 (τ : ι → AuxNs2430 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : aux_sym_21 r τ (s * t) ≤ aux_sym_21 r τ t := by
  classical
  refine aux_sym_351 r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
  · rintro (k | k) (l | l) h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
    · simp at h
    · exact (of_not_not fun e => h (by simp [e]) : k.2 = l.2).ge
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    ext k l
    simp [aux_sym_249, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

theorem le_of_matrix_lem_10 (σ : κ → AuxNs2430 C R) (τ : ι → AuxNs2430 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : aux_sym_21 r τ (s * t) + aux_sym_363 r σ ≤ aux_sym_363 r τ + aux_sym_21 r σ s := by
  classical
  have h' : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).MatrixStruct (σ k) f g := fun k i => by
    by_cases e : t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout : aux_sym_249 σ s * (of fun (x : κ × C) (y : ι × C) => t x.1 y.1 * f x.1 y.1 x.2 y.2) = aux_sym_249 τ (s * t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [aux_sym_249, of_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold aux_sym_21 aux_sym_363
  rw [← hout]
  refine aux_sym_3775 r _ _ _ (of fun x y => t x.1 y.1 * g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e : t k i = 0
    · simp [aux_sym_281, mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [mul_apply] at this
      simp [aux_sym_281, mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem aux_sym_1434 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    aux_sym_281 (Sum.elim τ τ') x y =
      fromBlocks (aux_sym_281 τ) 0 0 (aux_sym_281 τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h : k = i <;> simp [aux_sym_281, h]
  · simp [aux_sym_281]
  · simp [aux_sym_281]
  · by_cases h : k = i <;> simp [aux_sym_281, h]

theorem aux_eq_lem_6605 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) : aux_sym_363 r (Sum.elim τ τ') = aux_sym_363 r τ + aux_sym_363 r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine aux_eq_lem_16501 r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact aux_sym_1434 τ τ'

theorem of_matrix_lem_203 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : aux_sym_21 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (aux_sym_281 τ) (aux_sym_249 τ t)) (fromRows 0 (aux_sym_249 τ' w)) 0 (fromRows (aux_sym_281 τ') (aux_sym_249 τ' t'))) := by
  refine aux_eq_lem_16501 r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [aux_sym_1434, aux_sym_249]

theorem le_of_matrix_lem_190 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : aux_sym_21 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = aux_sym_21 r τ t + aux_sym_21 r τ' t' ∧
      aux_sym_21 r τ t + aux_sym_21 r τ' t' ≤ aux_sym_21 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : (fromRows 0 (aux_sym_249 τ' (0 : Matrix κ ι' ℚ)) : Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [aux_sym_249]
  rw [of_matrix_lem_203, of_matrix_lem_203, h0]
  exact r.block _ _ _ _ _ _ _

def aux_sym_272 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) : ℝ≥0 := aux_sym_21 r τ t - aux_sym_363 r τ

theorem eq_of_matrix_lem_101 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) : (aux_sym_272 r τ t : ℝ) = aux_sym_21 r τ t - aux_sym_363 r τ :=
  NNReal.coe_sub (le_of_matrix_lem_146 r τ t)

theorem matrix_eq_zero_lem_24 (τ : ι → AuxNs2430 C R) : aux_sym_272 r τ (0 : Matrix κ ι ℚ) = 0 := tsub_eq_zero_of_le (matrix_le_lem_22 r τ)

theorem aux_lem_20336 (σ : κ → AuxNs2430 C R) (τ : ι → AuxNs2430 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : aux_sym_272 r τ (s * t) ≤ aux_sym_272 r σ s ∧ aux_sym_272 r τ (s * t) ≤ aux_sym_272 r τ t := by
  refine ⟨?_, tsub_le_tsub_right (le_of_matrix_lem_89 r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (le_of_matrix_lem_10 r σ τ s t h)
  rw [← NNReal.coe_le_coe, eq_of_matrix_lem_101, eq_of_matrix_lem_101]
  push_cast at this
  linarith

theorem le_of_matrix_lem_138 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : aux_sym_272 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = aux_sym_272 r τ t + aux_sym_272 r τ' t' ∧
      aux_sym_272 r τ t + aux_sym_272 r τ' t' ≤ aux_sym_272 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := le_of_matrix_lem_190 r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, eq_of_matrix_lem_101, aux_eq_lem_6605, h₁] at h₃ ⊢
  constructor <;> linarith

def aux_decl_506 : AuxNs6274 ℚ (AuxNs2430 C R) where
  rk _ τ t := aux_sym_272 r τ t
  aux_sym_1503 _ τ := matrix_eq_zero_lem_24 r τ
  aux_sym_10668 _ σ τ s t _ h := aux_lem_20336 r σ τ s t h
  fld_1169 _ _ τ τ' t t' w _ _ _ := le_of_matrix_lem_138 r τ τ' t t' w

end aux_sym_4249.AuxNs65.AuxNs2498
