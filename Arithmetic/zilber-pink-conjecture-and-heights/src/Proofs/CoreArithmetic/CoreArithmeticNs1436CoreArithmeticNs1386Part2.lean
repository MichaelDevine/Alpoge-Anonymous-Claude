module

public import Proofs.CoreArithmetic.CoreArithmeticNs1436TensorLiouvilleLePart2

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

theorem core_arithmetic_le_of_matrix_lem_38 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c')
    (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c') (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht j c (right_ne_zero_of_mul hj)).trans (hs c' j (left_ne_zero_of_mul hj))

omit [Fintype C] in
theorem core_arithmetic_le_of_matrix_lem_24 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by_contra fun e => h (one_apply_ne e)
  exact le_rfl

theorem CoreArithmeticNs1386.core_arithmetic_exists_lem_1012 (τ : CoreArithmeticNs1386 C R) : ∃ f g, τ.MatrixStruct τ f g := by
  classical
  exact ⟨1, 1, core_arithmetic_le_of_matrix_lem_24, core_arithmetic_le_of_matrix_lem_24, vecMul_one _, by simp⟩

theorem CoreArithmeticNs1386.core_arithmetic_exists_lem_968 (τ τ' τ'' : CoreArithmeticNs1386 C R) (h : ∃ f g, τ.MatrixStruct τ' f g)
    (h' : ∃ f g, τ'.MatrixStruct τ'' f g) : ∃ f g, τ.MatrixStruct τ'' f g := by
  obtain ⟨f, g, a⟩ := h
  obtain ⟨f', g', b⟩ := h'
  refine ⟨f' * f, g' * g, core_arithmetic_le_of_matrix_lem_38 b.col a.col, core_arithmetic_le_of_matrix_lem_38 b.row a.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, b.out, a.out]
  · rw [← Matrix.mul_assoc, b.con, Matrix.mul_assoc, a.con, Matrix.mul_assoc]

instance : Preorder (CoreArithmeticNs1386 C R) where
  le τ τ' := ∃ f g, τ.MatrixStruct τ' f g
  le_refl := CoreArithmeticNs1386.core_arithmetic_exists_lem_1012
  le_trans := CoreArithmeticNs1386.core_arithmetic_exists_lem_968

theorem CoreArithmeticNs1386.core_arithmetic_exists_lem_886 (τ : CoreArithmeticNs1386 C R) : ∃ f g, τ.MatrixStruct ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, fun _ _ h => (h rfl).elim,
    by ext; simp [vecMul_diagonal], by simp⟩
  obtain rfl : c' = c := by_contra fun e => h (diagonal_apply_ne _ e)
  exact le_rfl

instance : OrderTop (CoreArithmeticNs1386 C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := CoreArithmeticNs1386.core_arithmetic_exists_lem_886

variable (r : CoreArithmeticNs760 C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ]

open Classical in
def convex_measure_le_lem_46 (τ : ι → CoreArithmeticNs1386 C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def core_arithmetic_eq_zero_lem_8 (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def ArtinGaloisStruct12 (τ : ι → CoreArithmeticNs1386 C R) : ℝ≥0 := r.N Prod.snd Prod.snd (convex_measure_le_lem_46 τ)
def coreArithmeticDef_8 (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (convex_measure_le_lem_46 τ) (core_arithmetic_eq_zero_lem_8 τ t))

theorem matrix_le_lem_186 (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) : ArtinGaloisStruct12 r τ ≤ coreArithmeticDef_8 r τ t :=
  core_arithmetic_le_of_matrix_lem_84 r _ _ _ _ _

theorem matrix_abs_le_lem_14 (τ : ι → CoreArithmeticNs1386 C R) : coreArithmeticDef_8 r τ (0 : Matrix κ ι ℚ) ≤ ArtinGaloisStruct12 r τ := by
  classical
  have e : fromRows (convex_measure_le_lem_46 τ) (core_arithmetic_eq_zero_lem_8 τ (0 : Matrix κ ι ℚ)) =
      fromRows (1 : Matrix (ι × R) (ι × R) ℚ) (0 : Matrix (κ × R) _ ℚ) * convex_measure_le_lem_46 τ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]; congr 1; ext; simp [core_arithmetic_eq_zero_lem_8]
  rw [coreArithmeticDef_8, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> simp_all [one_apply]

theorem abs_le_of_matrix_lem_24 (τ : ι → CoreArithmeticNs1386 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    coreArithmeticDef_8 r τ (s * t) ≤ coreArithmeticDef_8 r τ t := by
  classical
  let S : Matrix (μ × R) (κ × R) ℚ := of fun x y => if x.2 = y.2 then s x.1 y.1 else 0
  have e : fromRows (convex_measure_le_lem_46 τ) (core_arithmetic_eq_zero_lem_8 τ (s * t)) =
      fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S * fromRows (convex_measure_le_lem_46 τ) (core_arithmetic_eq_zero_lem_8 τ t) := by
    ext (⟨m, x⟩ | ⟨m, x⟩) ⟨i, c⟩ <;>
      simp [S, core_arithmetic_eq_zero_lem_8, mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul,
        mul_assoc, one_apply]
  rw [coreArithmeticDef_8, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> rcases k with k | k <;> simp_all [S, one_apply]

theorem core_arithmetic_le_of_matrix_lem_4 (σ : κ → CoreArithmeticNs1386 C R) (τ : ι → CoreArithmeticNs1386 C R) (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    coreArithmeticDef_8 r τ (s * t) + ArtinGaloisStruct12 r σ ≤ ArtinGaloisStruct12 r τ + coreArithmeticDef_8 r σ s := by
  have : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).MatrixStruct (σ k) f g := fun k i =>
    if h0 : t k i = 0 then ⟨0, 0, (absurd h0 ·)⟩ else let ⟨f, g, a⟩ := h k i h0; ⟨f, g, fun _ => a⟩
  choose f g a using this
  let F : Matrix (κ × C) (ι × C) ℚ := of fun y z => t y.1 z.1 * f y.1 z.1 y.2 z.2
  let G : Matrix (κ × R) (ι × R) ℚ := of fun y z => t y.1 z.1 * g y.1 z.1 y.2 z.2
  have hout : core_arithmetic_eq_zero_lem_8 σ s * F = core_arithmetic_eq_zero_lem_8 τ (s * t) := by
    ext ⟨m, x⟩ ⟨i, c⟩
    simp only [core_arithmetic_eq_zero_lem_8, F, mul_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : t k i = 0
    · simp [h0]
    · simp only [← (a k i h0).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hcon : convex_measure_le_lem_46 σ * F = G * convex_measure_le_lem_46 τ := by
    ext ⟨k, x⟩ ⟨i, c⟩
    simp [convex_measure_le_lem_46, F, G, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [Fintype.sum_eq_single k fun _ e => by simp [Ne.symm e],
      Fintype.sum_eq_single i fun _ e => by simp [e]]
    by_cases h0 : t k i = 0
    · simp [h0]
    · have := congrFun (congrFun (a k i h0).con x) c
      simp only [mul_apply] at this
      simp only [↓reduceIte, mul_left_comm _ (t k i), mul_assoc, ← Finset.mul_sum, this]
  rw [coreArithmeticDef_8, coreArithmeticDef_8, ArtinGaloisStruct12, ArtinGaloisStruct12, ← hout]
  refine core_arithmetic_le_of_matrix_lem_32 r Prod.snd (core_arithmetic_eq_zero_lem_8 σ s) F G (fun y z hz => ?_) (fun y z hz => ?_) hcon
  · exact (a _ _ (left_ne_zero_of_mul hz)).col _ _ (right_ne_zero_of_mul hz)
  · exact (a _ _ (left_ne_zero_of_mul hz)).row _ _ (right_ne_zero_of_mul hz)

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem core_arithmetic_eq_lem_2964 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    convex_measure_le_lem_46 (Sum.elim τ τ') x y =
      fromBlocks (convex_measure_le_lem_46 τ) 0 0 (convex_measure_le_lem_46 τ') (Equiv.sumProdDistrib _ _ _ x)
        (Equiv.sumProdDistrib _ _ _ y) := by
  rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [convex_measure_le_lem_46] <;>
    split_ifs <;> simp_all

theorem matrix_abs_lt_lem_30 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) :
    ArtinGaloisStruct12 r (Sum.elim τ τ') = ArtinGaloisStruct12 r τ + ArtinGaloisStruct12 r τ' := by
  refine (core_arithmetic_eq_lem_25568 r (b := Sum.elim Prod.snd Prod.snd) (a := Sum.elim Prod.snd Prod.snd)
    (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ (core_arithmetic_eq_lem_2964 τ τ')).trans
    (r.block _ _ _ _ _ _ 0).1 <;> rintro ⟨_ | _, _⟩ <;> rfl

theorem core_arithmetic_eq_of_matrix_lem_470 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) : coreArithmeticDef_8 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd))
        (Sum.elim Prod.snd Prod.snd) (fromBlocks (fromRows (convex_measure_le_lem_46 τ) (core_arithmetic_eq_zero_lem_8 τ t))
          (fromRows 0 (core_arithmetic_eq_zero_lem_8 τ' w)) 0 (fromRows (convex_measure_le_lem_46 τ') (core_arithmetic_eq_zero_lem_8 τ' t'))) := by
  refine core_arithmetic_eq_lem_25568 r (((Equiv.sumProdDistrib _ _ _).sumCongr
    (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _))
    (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) <;> rfl
  · rintro ⟨_ | _, _⟩ <;> rfl
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) ⟨_ | _, _⟩ <;> simp [convex_measure_le_lem_46, core_arithmetic_eq_zero_lem_8] <;> split_ifs <;> simp_all

theorem core_arithmetic_le_of_matrix_lem_96 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    coreArithmeticDef_8 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = coreArithmeticDef_8 r τ t + coreArithmeticDef_8 r τ' t' ∧
      coreArithmeticDef_8 r τ t + coreArithmeticDef_8 r τ' t' ≤ coreArithmeticDef_8 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : fromRows (0 : Matrix (ι × R) (ι' × C) ℚ) (core_arithmetic_eq_zero_lem_8 τ' (0 : Matrix κ ι' ℚ)) = 0 := by
    ext (_ | _) _ <;> simp [core_arithmetic_eq_zero_lem_8]
  rw [core_arithmetic_eq_of_matrix_lem_470, core_arithmetic_eq_of_matrix_lem_470, h0]
  exact r.block _ _ _ _ _ _ _

def mvpolyPolySuppDef (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) : ℝ≥0 := coreArithmeticDef_8 r τ t - ArtinGaloisStruct12 r τ

theorem matrix_eq_zero_lem_32 (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ) :
    (mvpolyPolySuppDef r τ t : ℝ) = coreArithmeticDef_8 r τ t - ArtinGaloisStruct12 r τ :=
  NNReal.coe_sub (matrix_le_lem_186 r τ t)

theorem matrix_ne_zero_lem_64 (τ : ι → CoreArithmeticNs1386 C R) : mvpolyPolySuppDef r τ (0 : Matrix κ ι ℚ) = 0 :=
  tsub_eq_zero_of_le (matrix_abs_le_lem_14 r τ)

theorem core_arithmetic_eq_lem_15738 (σ : κ → CoreArithmeticNs1386 C R) (τ : ι → CoreArithmeticNs1386 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    mvpolyPolySuppDef r τ (s * t) ≤ mvpolyPolySuppDef r σ s ∧ mvpolyPolySuppDef r τ (s * t) ≤ mvpolyPolySuppDef r τ t := by
  have h1 := NNReal.coe_le_coe.2 (core_arithmetic_le_of_matrix_lem_4 r σ τ s t h)
  have h2 := NNReal.coe_le_coe.2 (abs_le_of_matrix_lem_24 r τ s t)
  push_cast at h1
  refine ⟨NNReal.coe_le_coe.1 ?_, NNReal.coe_le_coe.1 ?_⟩ <;> rw [matrix_eq_zero_lem_32, matrix_eq_zero_lem_32] <;> linarith

theorem core_arithmetic_le_of_matrix_lem_72 (τ : ι → CoreArithmeticNs1386 C R) (τ' : ι' → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    mvpolyPolySuppDef r (Sum.elim τ τ') (fromBlocks t 0 0 t') = mvpolyPolySuppDef r τ t + mvpolyPolySuppDef r τ' t' ∧
      mvpolyPolySuppDef r τ t + mvpolyPolySuppDef r τ' t' ≤ mvpolyPolySuppDef r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h1, h2⟩ := core_arithmetic_le_of_matrix_lem_96 r τ τ' t t' w
  have hb := congrArg ((↑) : ℝ≥0 → ℝ) (matrix_abs_lt_lem_30 r τ τ')
  have h_eq_hyp_8490 := congrArg ((↑) : ℝ≥0 → ℝ) h1
  have h2' := NNReal.coe_le_coe.2 h2
  push_cast at hb h_eq_hyp_8490 h2'
  refine ⟨NNReal.coe_injective ?_, NNReal.coe_le_coe.1 ?_⟩ <;>
    simp only [NNReal.coe_add, matrix_eq_zero_lem_32] <;> linarith

def coreArithmeticDef_338 : ConvexMeasureNs2012 ℚ (CoreArithmeticNs1386 C R) where
  rk _ τ t := mvpolyPolySuppDef r τ t
  artin_galois_iff_lem_94 _ τ := matrix_ne_zero_lem_64 r τ
  polynomial_rings_eq_lem_7218 _ σ τ s t _ h := core_arithmetic_eq_lem_15738 r σ τ s t h
  prop_fld_896 _ _ τ τ' t t' w _ _ _ := core_arithmetic_le_of_matrix_lem_72 r τ τ' t t' w

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
