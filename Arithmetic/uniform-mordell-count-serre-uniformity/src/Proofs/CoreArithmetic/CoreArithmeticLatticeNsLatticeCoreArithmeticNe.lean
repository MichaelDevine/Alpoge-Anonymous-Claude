module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart3
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1436MatrixEq430
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart8
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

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
  have fin {Z : M.toCoreArithmeticNs170.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.convex_measure_le_lem_2076 h K)
  have h := congrArg ENNReal.toReal (M.core_arithmetic_eq_lem_17832 hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [IsCoreArithmeticNePred24]
  linarith

theorem core_arithmetic_le_lem_866 {a b c d : M.toCoreArithmeticNs170.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    IsCoreArithmeticNePred24 M K (a ⊓ c) + IsCoreArithmeticNePred24 M K (b ⊓ d) - IsCoreArithmeticNePred24 M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ IsCoreArithmeticNePred24 M K (a ⊓ d) := by
  have fin {Z : M.toCoreArithmeticNs170.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.convex_measure_le_lem_2076 (h.trans le_sup_left) K)
  have matrix_linear_exists_of_matrix_lem_30 := core_arithmetic_eq_lem_6832 (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : IsCoreArithmeticNePred24 M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ IsCoreArithmeticNePred24 M K (a ⊓ d) :=
    core_arithmetic_ne_lem_30 (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : IsCoreArithmeticNePred24 M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ IsCoreArithmeticNePred24 M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    core_arithmetic_ne_lem_30 (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section det_ne_zero_of_lin_indep_lem
variable {M : CoreArithmeticNs170.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem core_arithmetic_le_of_matrix_lem_44 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : suppSumDef (fun m => q m i) (U i) ≤ det_ne_zero_of_lin_indep_lem q U :=
  le_sup (f := fun i => suppSumDef (fun m => q m i) (U i)) (mem_univ i)

theorem matrix_le_lem_28 (v : σ → ℚ) (U : M.Sub Unit) : suppSumDef v U ≤ pow σ U := by
  simpa only [matrix_mem_lem_262, suppSumDef] using sum_le_of_matrix_lem_28 (Matrix.of fun i (_ : Unit) => v i) U

theorem matrix_eq_lem_2984 [DecidableEq σ] (K : M.Sub Unit) : polynomial_rings_eq_lem_4394 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [submodule_le_lem_2, polynomial_rings_eq_lem_4394]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [IsCoreArithmeticExistsPred526, Matrix.one_apply, eq_comm]

theorem matrix_eq_lem_2734 [DecidableEq σ] (U : M.Sub Unit) : det_ne_zero_of_lin_indep_lem (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (CoreArithmeticNs1436.matrix_eq_lem_2734 _).trans (matrix_eq_lem_2984 U)
end det_ne_zero_of_lin_indep_lem

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : CoreArithmeticNs760 C R} (ρ : CoreArithmeticNs1212 r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def submodule_abs_le_of_matrix_lem (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := det_ne_zero_of_lin_indep_lem v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem coeff_nat_deg_sum_le_lem_22 (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ submodule_abs_le_of_matrix_lem ρ k a v := le_sup_right

theorem matrix_le_lem_164 (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : suppSumDef (fun m => v m i) (ρ.U (a i)) ≤ submodule_abs_le_of_matrix_lem ρ k a v :=
  (core_arithmetic_le_of_matrix_lem_44 v (ρ.U ∘ a) i).trans le_sup_left

theorem matrix_linear_le_lem {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, suppSumDef (fun m => v m i) (ρ.U (a i)) ≤ T) : submodule_abs_le_of_matrix_lem ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem core_arithmetic_eq_of_matrix_lem_692 (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (submodule_abs_le_of_matrix_lem ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [submodule_abs_le_of_matrix_lem, ρ.M.matrix_linear_eq_lem_12718, ← matrix_eq_lem_2984]
  exact h

theorem matrix_ne_lem (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (submodule_abs_le_of_matrix_lem ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [core_arithmetic_eq_of_matrix_lem_692]
  exact ENNReal.coe_ne_top

theorem core_arithmetic_eq_of_matrix_lem_748 (a : ι → C) (v : Matrix σ ι ℚ) :
    IsCoreArithmeticNePred24 ρ.M.toCoreArithmeticNs3730 (pow σ (ρ.K k)) (submodule_abs_le_of_matrix_lem ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (core_arithmetic_eq_of_matrix_lem_692 ρ k a v)

theorem matrix_eq_lem_180 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    submodule_abs_le_of_matrix_lem ρ k (Sum.elim a a') (Matrix.fromCols v v') = submodule_abs_le_of_matrix_lem ρ k a v ⊔ submodule_abs_le_of_matrix_lem ρ k a' v' := by
  rw [submodule_abs_le_of_matrix_lem, Sum.comp_elim, CoreArithmeticNs1436.core_arithmetic_eq_of_matrix_lem_666, sup_sup_distrib_right]
  rfl

theorem matrix_eq_lem_1580 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    IsCoreArithmeticNePred24 ρ.M.toCoreArithmeticNs3730 (pow σ (ρ.K k)) (submodule_abs_le_of_matrix_lem ρ k a v ⊓ submodule_abs_le_of_matrix_lem ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := matrix_ne_lem ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [matrix_eq_lem_180] at hT
  rw [core_arithmetic_eq_lem_6832 hT (coeff_nat_deg_sum_le_lem_22 ..) (coeff_nat_deg_sum_le_lem_22 ..) le_sup_left le_sup_right, ← matrix_eq_lem_180, core_arithmetic_eq_of_matrix_lem_748, core_arithmetic_eq_of_matrix_lem_748,
    core_arithmetic_eq_of_matrix_lem_748]

theorem card_eq_lem_486 [DecidableEq σ] (c : C) : submodule_abs_le_of_matrix_lem ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [submodule_eq_lem_430, ← matrix_eq_lem_2734 (ρ.U c)]
  rfl
end span

theorem card_eq_lem_608 {C R : Type} [Preorder C] [Preorder R] (r : CoreArithmeticNs760 C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.mvpoly_poly_eq_lem k c := by
  obtain ⟨ρ⟩ := r.core_arithmetic_eq_lem_7472
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← core_arithmetic_eq_of_matrix_lem_748 ρ, card_eq_lem_486, IsCoreArithmeticNePred24, ρ.M.card_eq_lem_648, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [CoreArithmeticNs760.mvpoly_poly_eq_lem, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section IsMatrixMatrixLePred2
variable {C C' R : Type} {r : PolynomialRingsNs2058 (C × C') R} (ρ : CoreArithmeticNs1212 r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def IsMatrixMatrixLePred2 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  submodule_abs_le_of_matrix_lem ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem core_arithmetic_le_of_matrix_lem_30 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ IsMatrixMatrixLePred2 ρ k a v a' v' := le_sup_right

theorem core_arithmetic_le_of_matrix_lem_22 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    suppSumDef (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ IsMatrixMatrixLePred2 ρ k a v a' v' :=
  matrix_le_lem_164 ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem matrix_eq_lem_454 (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    IsMatrixMatrixLePred2 ρ k a v a' v' ⊔ IsMatrixMatrixLePred2 ρ k b w a' v' = IsMatrixMatrixLePred2 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (matrix_linear_le_lem ρ k (coeff_nat_deg_sum_le_lem_22 ..) fun i => ?_) (matrix_linear_le_lem ρ k (coeff_nat_deg_sum_le_lem_22 ..) fun i => ?_))
    (matrix_linear_le_lem ρ k (le_sup_of_le_left (coeff_nat_deg_sum_le_lem_22 ..)) ?_)
  · exact core_arithmetic_le_of_matrix_lem_22 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact core_arithmetic_le_of_matrix_lem_22 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (core_arithmetic_le_of_matrix_lem_22 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (core_arithmetic_le_of_matrix_lem_22 ρ k b w a' v' i j)

theorem matrix_eq_lem_734 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    IsMatrixMatrixLePred2 ρ k a v a' v' ⊔ IsMatrixMatrixLePred2 ρ k a v b' w' = IsMatrixMatrixLePred2 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (matrix_linear_le_lem ρ k (coeff_nat_deg_sum_le_lem_22 ..) fun i => ?_) (matrix_linear_le_lem ρ k (coeff_nat_deg_sum_le_lem_22 ..) fun i => ?_))
    (matrix_linear_le_lem ρ k (le_sup_of_le_left (coeff_nat_deg_sum_le_lem_22 ..)) ?_)
  · exact core_arithmetic_le_of_matrix_lem_22 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact core_arithmetic_le_of_matrix_lem_22 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (core_arithmetic_le_of_matrix_lem_22 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (core_arithmetic_le_of_matrix_lem_22 ρ k a v b' w' i j)
end IsMatrixMatrixLePred2

theorem matrix_le_lem_166 {C R : Type} (r : PolynomialRingsNs2058 C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.MatrixStruct16 c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.core_arithmetic_eq_lem_7472
  have high : submodule_abs_le_of_matrix_lem ρ k (fun i => ⟨a i, 0⟩) v ≤ submodule_abs_le_of_matrix_lem ρ k (fun i => ⟨a i, c⟩) v :=
    matrix_linear_le_lem ρ k (coeff_nat_deg_sum_le_lem_22 ..) fun i =>
      (abs_le_lem_1920 _ (ρ.mono_fld_14 (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (matrix_le_lem_164 ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : submodule_abs_le_of_matrix_lem ρ k (fun i => ⟨a i, 0⟩) v ≤ submodule_abs_le_of_matrix_lem ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine matrix_linear_le_lem ρ k (coeff_nat_deg_sum_le_lem_22 ..) fun i => (matrix_le_lem_28 ..).trans ?_
    rw [card_eq_lem_486]
    simpa [CoreArithmeticNs1212.low] using matrix_linear_le_lem_1692 (ι := σ) (ρ.tensor_liouville_le_lem_50 (hc (a i)) 0 fun _ : Unit => k)
  have meet := core_arithmetic_ne_lem_30 (le_inf high plain)
    (ne_top_of_le_ne_top (matrix_ne_lem ρ k _ v) (ρ.M.convex_measure_le_lem_2076 inf_le_left _))
  rw [matrix_eq_lem_1580, core_arithmetic_eq_of_matrix_lem_748] at meet
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticLatticeNs
