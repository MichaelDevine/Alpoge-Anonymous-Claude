module

public import Proofs.Matrix.MatrixNnrealLe2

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

theorem le_of_matrix_lem_74 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c')
    (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c') (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht j c (right_ne_zero_of_mul hj)).trans (hs c' j (left_ne_zero_of_mul hj))

omit [Fintype C] in
theorem le_of_matrix_lem_52 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by_contra fun e => h (one_apply_ne e)
  exact le_rfl

theorem AuxNs2430.aux_exists_lem_422 (τ : AuxNs2430 C R) : ∃ f g, τ.MatrixStruct τ f g := by
  classical
  exact ⟨1, 1, le_of_matrix_lem_52, le_of_matrix_lem_52, vecMul_one _, by simp⟩

theorem AuxNs2430.aux_exists_lem_399 (τ τ' τ'' : AuxNs2430 C R) (h : ∃ f g, τ.MatrixStruct τ' f g)
    (h' : ∃ f g, τ'.MatrixStruct τ'' f g) : ∃ f g, τ.MatrixStruct τ'' f g := by
  obtain ⟨f, g, a⟩ := h
  obtain ⟨f', g', b⟩ := h'
  refine ⟨f' * f, g' * g, le_of_matrix_lem_74 b.col a.col, le_of_matrix_lem_74 b.row a.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, b.out, a.out]
  · rw [← Matrix.mul_assoc, b.con, Matrix.mul_assoc, a.con, Matrix.mul_assoc]

instance : Preorder (AuxNs2430 C R) where
  le τ τ' := ∃ f g, τ.MatrixStruct τ' f g
  le_refl := AuxNs2430.aux_exists_lem_422
  le_trans := AuxNs2430.aux_exists_lem_399

theorem AuxNs2430.aux_exists_lem_366 (τ : AuxNs2430 C R) : ∃ f g, τ.MatrixStruct ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, fun _ _ h => (h rfl).elim,
    by ext; simp [vecMul_diagonal], by simp⟩
  obtain rfl : c' = c := by_contra fun e => h (diagonal_apply_ne _ e)
  exact le_rfl

instance : OrderTop (AuxNs2430 C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := AuxNs2430.aux_exists_lem_366

variable (r : AuxNs1445 C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ]

open Classical in
def aux_sym_281 (τ : ι → AuxNs2430 C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def aux_sym_249 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def aux_sym_363 (τ : ι → AuxNs2430 C R) : ℝ≥0 := r.N Prod.snd Prod.snd (aux_sym_281 τ)
def aux_sym_21 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (aux_sym_281 τ) (aux_sym_249 τ t))

theorem le_of_matrix_lem_146 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) : aux_sym_363 r τ ≤ aux_sym_21 r τ t :=
  le_of_matrix_lem_165 r _ _ _ _ _

theorem matrix_le_lem_22 (τ : ι → AuxNs2430 C R) : aux_sym_21 r τ (0 : Matrix κ ι ℚ) ≤ aux_sym_363 r τ := by
  classical
  have e : fromRows (aux_sym_281 τ) (aux_sym_249 τ (0 : Matrix κ ι ℚ)) =
      fromRows (1 : Matrix (ι × R) (ι × R) ℚ) (0 : Matrix (κ × R) _ ℚ) * aux_sym_281 τ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]; congr 1; ext; simp [aux_sym_249]
  rw [aux_sym_21, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> simp_all [one_apply]

theorem le_of_matrix_lem_89 (τ : ι → AuxNs2430 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    aux_sym_21 r τ (s * t) ≤ aux_sym_21 r τ t := by
  classical
  let S : Matrix (μ × R) (κ × R) ℚ := of fun x y => if x.2 = y.2 then s x.1 y.1 else 0
  have e : fromRows (aux_sym_281 τ) (aux_sym_249 τ (s * t)) =
      fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S * fromRows (aux_sym_281 τ) (aux_sym_249 τ t) := by
    ext (⟨m, x⟩ | ⟨m, x⟩) ⟨i, c⟩ <;>
      simp [S, aux_sym_249, mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul,
        mul_assoc, one_apply]
  rw [aux_sym_21, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> rcases k with k | k <;> simp_all [S, one_apply]

theorem le_of_matrix_lem_10 (σ : κ → AuxNs2430 C R) (τ : ι → AuxNs2430 C R) (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    aux_sym_21 r τ (s * t) + aux_sym_363 r σ ≤ aux_sym_363 r τ + aux_sym_21 r σ s := by
  have : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).MatrixStruct (σ k) f g := fun k i =>
    if h0 : t k i = 0 then ⟨0, 0, (absurd h0 ·)⟩ else let ⟨f, g, a⟩ := h k i h0; ⟨f, g, fun _ => a⟩
  choose f g a using this
  let F : Matrix (κ × C) (ι × C) ℚ := of fun y z => t y.1 z.1 * f y.1 z.1 y.2 z.2
  let G : Matrix (κ × R) (ι × R) ℚ := of fun y z => t y.1 z.1 * g y.1 z.1 y.2 z.2
  have hout : aux_sym_249 σ s * F = aux_sym_249 τ (s * t) := by
    ext ⟨m, x⟩ ⟨i, c⟩
    simp only [aux_sym_249, F, mul_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : t k i = 0
    · simp [h0]
    · simp only [← (a k i h0).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hcon : aux_sym_281 σ * F = G * aux_sym_281 τ := by
    ext ⟨k, x⟩ ⟨i, c⟩
    simp [aux_sym_281, F, G, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [Fintype.sum_eq_single k fun _ e => by simp [Ne.symm e],
      Fintype.sum_eq_single i fun _ e => by simp [e]]
    by_cases h0 : t k i = 0
    · simp [h0]
    · have := congrFun (congrFun (a k i h0).con x) c
      simp only [mul_apply] at this
      simp only [↓reduceIte, mul_left_comm _ (t k i), mul_assoc, ← Finset.mul_sum, this]
  rw [aux_sym_21, aux_sym_21, aux_sym_363, aux_sym_363, ← hout]
  refine aux_sym_3775 r Prod.snd (aux_sym_249 σ s) F G (fun y z hz => ?_) (fun y z hz => ?_) hcon
  · exact (a _ _ (left_ne_zero_of_mul hz)).col _ _ (right_ne_zero_of_mul hz)
  · exact (a _ _ (left_ne_zero_of_mul hz)).row _ _ (right_ne_zero_of_mul hz)

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem aux_sym_1434 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    aux_sym_281 (Sum.elim τ τ') x y =
      fromBlocks (aux_sym_281 τ) 0 0 (aux_sym_281 τ') (Equiv.sumProdDistrib _ _ _ x)
        (Equiv.sumProdDistrib _ _ _ y) := by
  rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [aux_sym_281] <;>
    split_ifs <;> simp_all

theorem aux_eq_lem_6605 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) :
    aux_sym_363 r (Sum.elim τ τ') = aux_sym_363 r τ + aux_sym_363 r τ' := by
  refine (aux_eq_lem_16501 r (b := Sum.elim Prod.snd Prod.snd) (a := Sum.elim Prod.snd Prod.snd)
    (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ (aux_sym_1434 τ τ')).trans
    (r.block _ _ _ _ _ _ 0).1 <;> rintro ⟨_ | _, _⟩ <;> rfl

theorem of_matrix_lem_203 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) : aux_sym_21 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd))
        (Sum.elim Prod.snd Prod.snd) (fromBlocks (fromRows (aux_sym_281 τ) (aux_sym_249 τ t))
          (fromRows 0 (aux_sym_249 τ' w)) 0 (fromRows (aux_sym_281 τ') (aux_sym_249 τ' t'))) := by
  refine aux_eq_lem_16501 r (((Equiv.sumProdDistrib _ _ _).sumCongr
    (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _))
    (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) <;> rfl
  · rintro ⟨_ | _, _⟩ <;> rfl
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) ⟨_ | _, _⟩ <;> simp [aux_sym_281, aux_sym_249] <;> split_ifs <;> simp_all

theorem le_of_matrix_lem_190 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    aux_sym_21 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = aux_sym_21 r τ t + aux_sym_21 r τ' t' ∧
      aux_sym_21 r τ t + aux_sym_21 r τ' t' ≤ aux_sym_21 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : fromRows (0 : Matrix (ι × R) (ι' × C) ℚ) (aux_sym_249 τ' (0 : Matrix κ ι' ℚ)) = 0 := by
    ext (_ | _) _ <;> simp [aux_sym_249]
  rw [of_matrix_lem_203, of_matrix_lem_203, h0]
  exact r.block _ _ _ _ _ _ _

def aux_sym_272 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) : ℝ≥0 := aux_sym_21 r τ t - aux_sym_363 r τ

theorem eq_of_matrix_lem_101 (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ) :
    (aux_sym_272 r τ t : ℝ) = aux_sym_21 r τ t - aux_sym_363 r τ :=
  NNReal.coe_sub (le_of_matrix_lem_146 r τ t)

theorem matrix_eq_zero_lem_24 (τ : ι → AuxNs2430 C R) : aux_sym_272 r τ (0 : Matrix κ ι ℚ) = 0 :=
  tsub_eq_zero_of_le (matrix_le_lem_22 r τ)

theorem aux_lem_20336 (σ : κ → AuxNs2430 C R) (τ : ι → AuxNs2430 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    aux_sym_272 r τ (s * t) ≤ aux_sym_272 r σ s ∧ aux_sym_272 r τ (s * t) ≤ aux_sym_272 r τ t := by
  have h1 := NNReal.coe_le_coe.2 (le_of_matrix_lem_10 r σ τ s t h)
  have h2 := NNReal.coe_le_coe.2 (le_of_matrix_lem_89 r τ s t)
  push_cast at h1
  refine ⟨NNReal.coe_le_coe.1 ?_, NNReal.coe_le_coe.1 ?_⟩ <;> rw [eq_of_matrix_lem_101, eq_of_matrix_lem_101] <;> linarith

theorem le_of_matrix_lem_138 (τ : ι → AuxNs2430 C R) (τ' : ι' → AuxNs2430 C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    aux_sym_272 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = aux_sym_272 r τ t + aux_sym_272 r τ' t' ∧
      aux_sym_272 r τ t + aux_sym_272 r τ' t' ≤ aux_sym_272 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h1, h2⟩ := le_of_matrix_lem_190 r τ τ' t t' w
  have hb := congrArg ((↑) : ℝ≥0 → ℝ) (aux_eq_lem_6605 r τ τ')
  have h_step_48525 := congrArg ((↑) : ℝ≥0 → ℝ) h1
  have h2' := NNReal.coe_le_coe.2 h2
  push_cast at hb h_step_48525 h2'
  refine ⟨NNReal.coe_injective ?_, NNReal.coe_le_coe.1 ?_⟩ <;>
    simp only [NNReal.coe_add, eq_of_matrix_lem_101] <;> linarith

def aux_decl_506 : AuxNs6274 ℚ (AuxNs2430 C R) where
  rk _ τ t := aux_sym_272 r τ t
  aux_sym_1503 _ τ := matrix_eq_zero_lem_24 r τ
  aux_sym_10668 _ σ τ s t _ h := aux_lem_20336 r σ τ s t h
  fld_1169 _ _ τ τ' t t' w _ _ _ := le_of_matrix_lem_138 r τ τ' t t' w

end aux_sym_4249.AuxNs65.AuxNs2498
