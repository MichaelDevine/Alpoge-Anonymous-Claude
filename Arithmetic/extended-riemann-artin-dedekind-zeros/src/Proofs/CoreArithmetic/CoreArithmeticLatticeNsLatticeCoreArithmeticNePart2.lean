module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart6
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1436MatrixEq430Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart21
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticLatticeNs
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section lattice
variable (M : CoreArithmeticNs3730.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toCoreArithmeticNs170.Sub σ)

def IsCoreArithmeticNePred24 (X : M.toCoreArithmeticNs170.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toCoreArithmeticNs170.Sub σ}

theorem core_arithmetic_ne_lem_30 (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : IsCoreArithmeticNePred24 M K X ≤ IsCoreArithmeticNePred24 M K Y :=
  ENNReal.toReal_mono hY (M.convex_measure_le_lem_2076 h K)

theorem core_arithmetic_eq_lem_6832 (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    IsCoreArithmeticNePred24 M K (X ⊓ Y) = IsCoreArithmeticNePred24 M K X + IsCoreArithmeticNePred24 M K Y - IsCoreArithmeticNePred24 M K (X ⊔ Y) := by
  have hf : ∀ {Z}, Z ≤ T → M.rel Z K ≠ ∞ := fun h => ne_top_of_le_ne_top hT (M.convex_measure_le_lem_2076 h K)
  have e := congrArg ENNReal.toReal (M.core_arithmetic_eq_lem_17832 hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (hf hX') (hf hY'),
    ENNReal.toReal_add (hf (sup_le hX' hY')) (hf (inf_le_left.trans hX'))] at e
  unfold IsCoreArithmeticNePred24; linarith

theorem core_arithmetic_le_lem_866 {a b c d : M.toCoreArithmeticNs170.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    IsCoreArithmeticNePred24 M K (a ⊓ c) + IsCoreArithmeticNePred24 M K (b ⊓ d) - IsCoreArithmeticNePred24 M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤
      IsCoreArithmeticNePred24 M K (a ⊓ d) := by
  have hf : ∀ {Z}, Z ≤ (a ⊔ b) ⊔ (c ⊔ d) → M.rel Z K ≠ ∞ :=
    fun h => ne_top_of_le_ne_top hT (M.convex_measure_le_lem_2076 h K)
  have h1 := core_arithmetic_ne_lem_30 (inf_le_inf inf_le_left inf_le_right : (a ⊓ c) ⊓ (b ⊓ d) ≤ a ⊓ d)
    (hf (inf_le_left.trans (le_sup_left.trans le_sup_left)))
  have h2 := core_arithmetic_ne_lem_30 (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right) : (a ⊓ c) ⊔ (b ⊓ d) ≤ (a ⊔ b) ⊓ (c ⊔ d))
    (hf (inf_le_left.trans le_sup_left))
  rw [core_arithmetic_eq_lem_6832 (hf (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
    (inf_le_right.trans (le_sup_right.trans le_sup_right)))) (le_inf ha hc) (le_inf hb hd)
    le_sup_left le_sup_right] at h1
  linarith
end lattice

section det_ne_zero_of_lin_indep_lem
variable {M : CoreArithmeticNs170.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem matrix_le_lem_28 (v : σ → ℚ) (U : M.Sub Unit) : suppSumDef v U ≤ pow σ U := by
  have := sum_le_of_matrix_lem_28 (M := M) (Matrix.of fun (i : σ) (_ : Unit) => v i) U
  rwa [matrix_mem_lem_262] at this

theorem matrix_eq_lem_2984 [DecidableEq σ] (K : M.Sub Unit) :
    polynomial_rings_eq_lem_4394 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [submodule_le_lem_2]; unfold polynomial_rings_eq_lem_4394
  refine Finset.inf_congr rfl fun i _ => ?_
  congr 1; ext _ m; simp [IsCoreArithmeticExistsPred526, Matrix.one_apply, eq_comm]

end det_ne_zero_of_lin_indep_lem

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : CoreArithmeticNs760 C R} (ρ : CoreArithmeticNs1212 r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def submodule_abs_le_of_matrix_lem (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := det_ne_zero_of_lin_indep_lem v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem coeff_nat_deg_sum_le_lem_22 (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ submodule_abs_le_of_matrix_lem ρ k a v := le_sup_right

theorem matrix_le_lem_164 (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) :
    suppSumDef (fun m => v m i) (ρ.U (a i)) ≤ submodule_abs_le_of_matrix_lem ρ k a v :=
  le_sup_of_le_left (le_sup (f := fun i => suppSumDef (fun m => v m i) ((ρ.U ∘ a) i)) (mem_univ i))

theorem matrix_linear_le_lem {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, suppSumDef (fun m => v m i) (ρ.U (a i)) ≤ T) : submodule_abs_le_of_matrix_lem ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem core_arithmetic_eq_of_matrix_lem_692 (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (submodule_abs_le_of_matrix_lem ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at this
  rw [submodule_abs_le_of_matrix_lem, ρ.M.matrix_linear_eq_lem_12718, ← matrix_eq_lem_2984]; exact this

theorem matrix_ne_lem (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (submodule_abs_le_of_matrix_lem ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [core_arithmetic_eq_of_matrix_lem_692]; exact ENNReal.coe_ne_top

theorem core_arithmetic_eq_of_matrix_lem_748 (a : ι → C) (v : Matrix σ ι ℚ) :
    IsCoreArithmeticNePred24 ρ.M.toCoreArithmeticNs3730 (pow σ (ρ.K k)) (submodule_abs_le_of_matrix_lem ρ k a v) = r.N (fun _ : σ => k) a v := by
  rw [IsCoreArithmeticNePred24, core_arithmetic_eq_of_matrix_lem_692, ENNReal.coe_toReal]

theorem matrix_eq_lem_180 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    submodule_abs_le_of_matrix_lem ρ k (Sum.elim a a') (Matrix.fromCols v v') = submodule_abs_le_of_matrix_lem ρ k a v ⊔ submodule_abs_le_of_matrix_lem ρ k a' v' := by
  rw [submodule_abs_le_of_matrix_lem, submodule_abs_le_of_matrix_lem, submodule_abs_le_of_matrix_lem, Sum.comp_elim, CoreArithmeticNs1436.core_arithmetic_eq_of_matrix_lem_666, sup_sup_distrib_right]

theorem matrix_eq_lem_1580 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    IsCoreArithmeticNePred24 ρ.M.toCoreArithmeticNs3730 (pow σ (ρ.K k)) (submodule_abs_le_of_matrix_lem ρ k a v ⊓ submodule_abs_le_of_matrix_lem ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := matrix_eq_lem_180 ρ k a a' v v'
  rw [core_arithmetic_eq_lem_6832 (matrix_ne_lem ρ k _ _) (coeff_nat_deg_sum_le_lem_22 ρ k a v) (coeff_nat_deg_sum_le_lem_22 ρ k a' v')
    (hT ▸ le_sup_left) (hT ▸ le_sup_right), ← hT, core_arithmetic_eq_of_matrix_lem_748, core_arithmetic_eq_of_matrix_lem_748, core_arithmetic_eq_of_matrix_lem_748]

theorem card_eq_lem_486 [DecidableEq σ] (c : C) :
    submodule_abs_le_of_matrix_lem ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  show det_ne_zero_of_lin_indep_lem 1 (fun _ => ρ.U c) ⊔ _ = _
  rw [CoreArithmeticNs1436.matrix_eq_lem_2734, matrix_eq_lem_2984, submodule_eq_lem_430]
end span

theorem card_eq_lem_608 {C R : Type} [Preorder C] [Preorder R] (r : CoreArithmeticNs760 C R) (k : R) (c : C)
    (σ : Type) [Fintype σ] [DecidableEq σ] :
    (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.mvpoly_poly_eq_lem k c := by
  obtain ⟨ρ⟩ := r.core_arithmetic_eq_lem_7472
  have e : ∀ (τ : Type) [Fintype τ] [DecidableEq τ], (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    intro τ _ _
    rw [← ENNReal.coe_toReal, ← core_arithmetic_eq_of_matrix_lem_692 ρ k, card_eq_lem_486, ρ.M.card_eq_lem_648, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  rw [e σ, CoreArithmeticNs760.mvpoly_poly_eq_lem, e Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section IsMatrixMatrixLePred2
variable {C C' R : Type} {r : PolynomialRingsNs2058 (C × C') R} (ρ : CoreArithmeticNs1212 r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  [Fintype σ']

def IsMatrixMatrixLePred2 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    ρ.Sub (σ × σ') :=
  submodule_abs_le_of_matrix_lem ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem core_arithmetic_le_of_matrix_lem_30 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ IsMatrixMatrixLePred2 ρ k a v a' v' := coeff_nat_deg_sum_le_lem_22 ρ k _ _

theorem core_arithmetic_le_of_matrix_lem_22 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ)
    (i : ι) (j : ι') :
    suppSumDef (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ IsMatrixMatrixLePred2 ρ k a v a' v' :=
  matrix_le_lem_164 ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem matrix_eq_lem_454 (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ)
    (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    IsMatrixMatrixLePred2 ρ k a v a' v' ⊔ IsMatrixMatrixLePred2 ρ k b w a' v' =
      IsMatrixMatrixLePred2 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  apply le_antisymm (sup_le ?_ ?_) (matrix_linear_le_lem ρ k ((core_arithmetic_le_of_matrix_lem_30 ρ k a v a' v').trans le_sup_left) ?_)
  · exact matrix_linear_le_lem ρ k (core_arithmetic_le_of_matrix_lem_30 ρ k _ (Matrix.fromCols v w) a' v') fun i =>
      core_arithmetic_le_of_matrix_lem_22 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact matrix_linear_le_lem ρ k (core_arithmetic_le_of_matrix_lem_30 ρ k _ (Matrix.fromCols v w) a' v') fun i =>
      core_arithmetic_le_of_matrix_lem_22 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  rintro ⟨i | i, j⟩
  · exact le_sup_of_le_left (core_arithmetic_le_of_matrix_lem_22 ρ k a v a' v' i j)
  · exact le_sup_of_le_right (core_arithmetic_le_of_matrix_lem_22 ρ k b w a' v' i j)

theorem matrix_eq_lem_734 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C')
    (v' : Matrix σ' ι' ℚ) (w' : Matrix σ' κ' ℚ) :
    IsMatrixMatrixLePred2 ρ k a v a' v' ⊔ IsMatrixMatrixLePred2 ρ k a v b' w' =
      IsMatrixMatrixLePred2 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  apply le_antisymm (sup_le ?_ ?_) (matrix_linear_le_lem ρ k ((core_arithmetic_le_of_matrix_lem_30 ρ k a v a' v').trans le_sup_left) ?_)
  · exact matrix_linear_le_lem ρ k (core_arithmetic_le_of_matrix_lem_30 ρ k a v _ (Matrix.fromCols v' w')) fun i =>
      core_arithmetic_le_of_matrix_lem_22 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact matrix_linear_le_lem ρ k (core_arithmetic_le_of_matrix_lem_30 ρ k a v _ (Matrix.fromCols v' w')) fun i =>
      core_arithmetic_le_of_matrix_lem_22 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  rintro ⟨i, j | j⟩
  · exact le_sup_of_le_left (core_arithmetic_le_of_matrix_lem_22 ρ k a v a' v' i j)
  · exact le_sup_of_le_right (core_arithmetic_le_of_matrix_lem_22 ρ k a v b' w' i j)
end IsMatrixMatrixLePred2

theorem matrix_le_lem_166 {C R : Type} (r : PolynomialRingsNs2058 C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.MatrixStruct16 c c₀)
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v +
        r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.core_arithmetic_eq_lem_7472
  have hl : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [CoreArithmeticNs1212.low]
  have hX : submodule_abs_le_of_matrix_lem ρ k (fun i => (⟨a i, 0⟩ : Tag C)) v ≤ submodule_abs_le_of_matrix_lem ρ k (fun i => ⟨a i, c⟩) v :=
    matrix_linear_le_lem ρ k (coeff_nat_deg_sum_le_lem_22 ρ k _ _) fun i =>
      (abs_le_lem_1920 _ (ρ.mono_fld_14 (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (matrix_le_lem_164 ρ k (fun i => ⟨a i, c⟩) v i)
  have hY : submodule_abs_le_of_matrix_lem ρ k (fun i => (⟨a i, 0⟩ : Tag C)) v ≤ submodule_abs_le_of_matrix_lem ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine matrix_linear_le_lem ρ k (coeff_nat_deg_sum_le_lem_22 ρ k _ _) fun i => ?_
    rw [card_eq_lem_486]
    exact (matrix_le_lem_28 _ _).trans (matrix_linear_le_lem_1692 (hl ▸ ρ.tensor_liouville_le_lem_50 (hc (a i)) 0 (fun _ : Unit => k)))
  have h := core_arithmetic_ne_lem_30 (le_inf hX hY) (ne_top_of_le_ne_top (matrix_ne_lem ρ k _ v)
    (ρ.M.convex_measure_le_lem_2076 inf_le_left _))
  rw [core_arithmetic_eq_of_matrix_lem_748, matrix_eq_lem_1580] at h
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticLatticeNs
