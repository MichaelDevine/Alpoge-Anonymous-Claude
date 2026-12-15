module

public import Proofs.CoreArithmetic.CoreArithmeticNs1436TensorLiouvilleLe

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436

structure CoreArithmeticNs1386 (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure CoreArithmeticNs1386.MatrixStruct (τ τ' : CoreArithmeticNs1386 C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem core_arithmetic_le_of_matrix_lem_38 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))

omit [Fintype C] in
theorem core_arithmetic_le_of_matrix_lem_24 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by simpa [one_apply] using h
  exact le_rfl

theorem CoreArithmeticNs1386.core_arithmetic_exists_lem_1012 (τ : CoreArithmeticNs1386 C R) : ∃ f g, τ.MatrixStruct τ f g := by
  classical
  exact ⟨1, 1, core_arithmetic_le_of_matrix_lem_24, core_arithmetic_le_of_matrix_lem_24, vecMul_one _, by simp⟩

theorem CoreArithmeticNs1386.core_arithmetic_exists_lem_968 (τ τ' τ'' : CoreArithmeticNs1386 C R) (h : ∃ f g, τ.MatrixStruct τ' f g) (h' : ∃ f g, τ'.MatrixStruct τ'' f g) :
    ∃ f g, τ.MatrixStruct τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f' * f, g' * g, core_arithmetic_le_of_matrix_lem_38 h'.col h.col, core_arithmetic_le_of_matrix_lem_38 h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]

instance : Preorder (CoreArithmeticNs1386 C R) where
  le τ τ' := ∃ f g, τ.MatrixStruct τ' f g
  le_refl := CoreArithmeticNs1386.core_arithmetic_exists_lem_1012
  le_trans := CoreArithmeticNs1386.core_arithmetic_exists_lem_968

theorem CoreArithmeticNs1386.core_arithmetic_exists_lem_886 (τ : CoreArithmeticNs1386 C R) : ∃ f g, τ.MatrixStruct ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e) : c' = c).ge
  · ext c
    simp [vecMul_diagonal]

instance : OrderTop (CoreArithmeticNs1386 C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := CoreArithmeticNs1386.core_arithmetic_exists_lem_886

variable (r : CoreArithmeticNs760 C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

open Classical in
def convex_measure_le_lem_46 (τ : ι → CoreArithmeticNs1386 C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def core_arithmetic_eq_zero_lem_8 (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def ArtinGaloisStruct12 (τ : ι → CoreArithmeticNs1386 C R) : ℝ≥0 := r.N Prod.snd Prod.snd (convex_measure_le_lem_46 τ)
def coreArithmeticDef_8 (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (convex_measure_le_lem_46 τ) (core_arithmetic_eq_zero_lem_8 τ t))

theorem matrix_le_lem_186 (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) : ArtinGaloisStruct12 r τ ≤ coreArithmeticDef_8 r τ t := core_arithmetic_le_of_matrix_lem_84 r _ _ _ _ _

theorem matrix_abs_le_lem_14 (τ : ι → CoreArithmeticNs1386 C R) : coreArithmeticDef_8 r τ (0 : Matrix κ ι ℚ) ≤ ArtinGaloisStruct12 r τ := by
  classical
  refine tensor_liouville_le_lem_8 r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [core_arithmetic_eq_zero_lem_8]

theorem abs_le_of_matrix_lem_24 (τ : ι → CoreArithmeticNs1386 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : coreArithmeticDef_8 r τ (s * t) ≤ coreArithmeticDef_8 r τ t := by
  classical
  refine tensor_liouville_le_lem_8 r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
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
    simp [core_arithmetic_eq_zero_lem_8, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

theorem core_arithmetic_le_of_matrix_lem_4 (σ : κ → CoreArithmeticNs1386 C R) (τ : ι → CoreArithmeticNs1386 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : coreArithmeticDef_8 r τ (s * t) + ArtinGaloisStruct12 r σ ≤ ArtinGaloisStruct12 r τ + coreArithmeticDef_8 r σ s := by
  classical
  have h' : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).MatrixStruct (σ k) f g := fun k i => by
    by_cases e : t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout : core_arithmetic_eq_zero_lem_8 σ s * (of fun (x : κ × C) (y : ι × C) => t x.1 y.1 * f x.1 y.1 x.2 y.2) = core_arithmetic_eq_zero_lem_8 τ (s * t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [core_arithmetic_eq_zero_lem_8, of_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold coreArithmeticDef_8 ArtinGaloisStruct12
  rw [← hout]
  refine core_arithmetic_le_of_matrix_lem_32 r _ _ _ (of fun x y => t x.1 y.1 * g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e : t k i = 0
    · simp [convex_measure_le_lem_46, mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [mul_apply] at this
      simp [convex_measure_le_lem_46, mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem core_arithmetic_eq_lem_2964 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    convex_measure_le_lem_46 (Sum.elim τ τ') x y =
      fromBlocks (convex_measure_le_lem_46 τ) 0 0 (convex_measure_le_lem_46 τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h : k = i <;> simp [convex_measure_le_lem_46, h]
  · simp [convex_measure_le_lem_46]
  · simp [convex_measure_le_lem_46]
  · by_cases h : k = i <;> simp [convex_measure_le_lem_46, h]

theorem matrix_abs_lt_lem_30 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) : ArtinGaloisStruct12 r (Sum.elim τ τ') = ArtinGaloisStruct12 r τ + ArtinGaloisStruct12 r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine core_arithmetic_eq_lem_25568 r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact core_arithmetic_eq_lem_2964 τ τ'

theorem core_arithmetic_eq_of_matrix_lem_470 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : coreArithmeticDef_8 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (convex_measure_le_lem_46 τ) (core_arithmetic_eq_zero_lem_8 τ t)) (fromRows 0 (core_arithmetic_eq_zero_lem_8 τ' w)) 0 (fromRows (convex_measure_le_lem_46 τ') (core_arithmetic_eq_zero_lem_8 τ' t'))) := by
  refine core_arithmetic_eq_lem_25568 r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [core_arithmetic_eq_lem_2964, core_arithmetic_eq_zero_lem_8]

theorem core_arithmetic_le_of_matrix_lem_96 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : coreArithmeticDef_8 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = coreArithmeticDef_8 r τ t + coreArithmeticDef_8 r τ' t' ∧
      coreArithmeticDef_8 r τ t + coreArithmeticDef_8 r τ' t' ≤ coreArithmeticDef_8 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : (fromRows 0 (core_arithmetic_eq_zero_lem_8 τ' (0 : Matrix κ ι' ℚ)) : Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [core_arithmetic_eq_zero_lem_8]
  rw [core_arithmetic_eq_of_matrix_lem_470, core_arithmetic_eq_of_matrix_lem_470, h0]
  exact r.block _ _ _ _ _ _ _

def mvpolyPolySuppDef (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) : ℝ≥0 := coreArithmeticDef_8 r τ t - ArtinGaloisStruct12 r τ

theorem matrix_eq_zero_lem_32 (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) : (mvpolyPolySuppDef r τ t : ℝ) = coreArithmeticDef_8 r τ t - ArtinGaloisStruct12 r τ :=
  NNReal.coe_sub (matrix_le_lem_186 r τ t)

theorem matrix_ne_zero_lem_64 (τ : ι → CoreArithmeticNs1386 C R) : mvpolyPolySuppDef r τ (0 : Matrix κ ι ℚ) = 0 := tsub_eq_zero_of_le (matrix_abs_le_lem_14 r τ)

theorem core_arithmetic_eq_lem_15738 (σ : κ → CoreArithmeticNs1386 C R) (τ : ι → CoreArithmeticNs1386 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : mvpolyPolySuppDef r τ (s * t) ≤ mvpolyPolySuppDef r σ s ∧ mvpolyPolySuppDef r τ (s * t) ≤ mvpolyPolySuppDef r τ t := by
  refine ⟨?_, tsub_le_tsub_right (abs_le_of_matrix_lem_24 r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (core_arithmetic_le_of_matrix_lem_4 r σ τ s t h)
  rw [← NNReal.coe_le_coe, matrix_eq_zero_lem_32, matrix_eq_zero_lem_32]
  push_cast at this
  linarith

theorem core_arithmetic_le_of_matrix_lem_72 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : mvpolyPolySuppDef r (Sum.elim τ τ') (fromBlocks t 0 0 t') = mvpolyPolySuppDef r τ t + mvpolyPolySuppDef r τ' t' ∧
      mvpolyPolySuppDef r τ t + mvpolyPolySuppDef r τ' t' ≤ mvpolyPolySuppDef r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := core_arithmetic_le_of_matrix_lem_96 r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, matrix_eq_zero_lem_32, matrix_abs_lt_lem_30, h₁] at h₃ ⊢
  constructor <;> linarith

def coreArithmeticDef_338 : ConvexMeasureNs2012 ℚ (CoreArithmeticNs1386 C R) where
  rk _ τ t := mvpolyPolySuppDef r τ t
  artin_galois_iff_lem_94 _ τ := matrix_ne_zero_lem_64 r τ
  polynomial_rings_eq_lem_7218 _ σ τ s t _ h := core_arithmetic_eq_lem_15738 r σ τ s t h
  prop_fld_896 _ _ τ τ' t t' w _ _ _ := core_arithmetic_le_of_matrix_lem_72 r τ τ' t t' w

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
