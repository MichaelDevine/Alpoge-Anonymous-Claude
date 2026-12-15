import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic1952Part2
import Proofs.MatrixLinear.MatrixLinearNs2708Zmod206
import Proofs.WittSubspace.CoreArithmeticNs2430MatrixMatrix110Part2
import Proofs.WittSubspace.CoreArithmeticNs2430WittSubspaceMatrixPart3

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.WittSubspaceNs792

section matrixDerivDef_4
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
  {ξ : MatrixZmodStruct10 W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def primeZmodDef_46 : Unit × Bool → towerBound → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_2158 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (h : α ≠ γ) :
    MatrixLinearNs1134 (fun ω x => primeZmodDef_46 Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert IsConvexMeasureExistsPred82.comp (convex_measure_prop_of_surj_lem_8 f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, primeZmodDef_46]

omit [NeZero p] in
theorem witt_subspace_prop_of_matrix_lem_40 (h : α ≠ γ) (z : WittSubspaceNs46 p) :
    IsFrame (matrixZmodMatrixDef_14 α γ z (1 : Matrix A A (WittSubspaceNs46 p))) := by
  have e : (fun a l => ((matrixZmodMatrixDef_14 α γ z (1 : Matrix A A (WittSubspaceNs46 p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [matrixZmodMatrixDef_14, matrixMatrixDef_234, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold IsFrame
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero
      (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

def matrixDef_112 (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 :=
  fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem matrix_eq_lem_2976 : IsFrame (1 : Matrix A A (WittSubspaceNs46 p)) := by
  have e : (fun a l => ((1 : Matrix A A (WittSubspaceNs46 p)) a l).coeff 0) = (1 : Matrix A A (AlgClosureLoc6 p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold IsFrame
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem combinatorics_graph_prop_lem_688 (z : WittSubspaceNs46 p) : IsFrame (matrixDef_474 () z) := by
  unfold IsFrame
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [matrixDef_474] at this

omit [Fintype A] in
theorem witt_subspace_eq_lem_878 : coreArithmeticDef_1952 α γ j = Pi.single (α, j) 1 + matrixDef_112 γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [coreArithmeticDef_1952, matrixDef_112, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

theorem witt_subspace_eq_lem_1212 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittSubspaceNs46 p) :
    ξ Z (matrixZmodMatrixDef_14 α γ z 1) (coreArithmeticDef_1952 α γ j) =
      ξ (primeZmodDef_46 Z α γ) (matrixDef_474 () z) (Pi.single ((), j) 1) ⊞₂ ξ Z 1 (matrixDef_112 γ j) := by
  have hw := witt_subspace_prop_of_matrix_lem_40 h z
  rw [witt_subspace_eq_lem_878, fr.add _ _ _ _ IsConvexMeasureExistsPred82 hw]
  let h_step_hyp_27438 : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let h_step_hyp_32914 : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have h_step_hyp_8390 : ∀ u, h_step_hyp_27438 u = α := fun _ => rfl
  have h_step_hyp_51530 : ∀ u, h_step_hyp_32914 u = γ := fun _ => rfl
  have s1 := fr.sub Z (matrixZmodMatrixDef_14 α γ z 1) h_step_hyp_27438 (Pi.single (α, j) 1) IsConvexMeasureExistsPred82 hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (matrixZmodMatrixDef_14 α γ z 1) h_step_hyp_32914 (matrixDef_112 γ j) IsConvexMeasureExistsPred82 hw fun q hq => by
    simp only [matrixDef_112]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have witt_subspace_eq_lem_2272 := fr.sub Z 1 h_step_hyp_32914 (matrixDef_112 γ j) IsConvexMeasureExistsPred82 matrix_eq_lem_2976 fun q hq => by
    simp only [matrixDef_112]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : primeZmodDef_46 Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, primeZmodDef_46]
  have pl := fr.pull Z L (matrixDef_474 () z) (Pi.single ((), j) 1) IsConvexMeasureExistsPred82 (by
    convert witt_subspace_eq_lem_2158 IsConvexMeasureExistsPred82 h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (combinatorics_graph_prop_lem_688 z)
  rw [← hL] at pl
  rw [s1, s2, witt_subspace_eq_lem_2272, pl]
  congr 1
  · congr 1
    · funext u l
      simp [h_step_hyp_8390, matrixZmodMatrixDef_14, matrixMatrixDef_234, matrixDef_474, Matrix.mul_apply, L, Fintype.sum_prod_type,
          Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [h_step_hyp_8390, Pi.single_apply]
  · congr 1
    funext u l
    simp [h_step_hyp_51530, matrixZmodMatrixDef_14, matrixMatrixDef_234, Matrix.one_apply, h]

omit [Fintype A] in
theorem witt_subspace_le_lem_1136 (h : α ≠ γ) (m : ℕ) :
    Heights.core_arithmetic_eq_of_matrix_lem_476 (fun i => coreArithmeticDef_1952 α γ j (α, i)) (m + 1) ≤
        Heights.core_arithmetic_eq_of_matrix_lem_476 (fun i => coreArithmeticDef_1952 α γ j (γ, i)) m := by
  have hα : ∀ i, coreArithmeticDef_1952 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [coreArithmeticDef_1952, h]
  have hγ : ∀ i, coreArithmeticDef_1952 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [coreArithmeticDef_1952, Ne.symm h]
  unfold Heights.core_arithmetic_eq_of_matrix_lem_476
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte,
                                                                            le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

theorem witt_teichmuller_coeff_eq_lem_22 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittSubspaceNs46 p) :
    ξ Z (matrixZmodMatrixDef_14 α γ z 1) (coreArithmeticDef_1952 α γ j) =
      ξ Z (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p (z.coeff 0)) 1) (coreArithmeticDef_1952 α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have det_exists_lem_30 : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at det_exists_lem_30
  obtain ⟨χ, hχ⟩ := det_exists_lem_30
  have e : matrixZmodMatrixDef_14 α γ z (1 : Matrix A A (WittSubspaceNs46 p)) =
      (matrixZmodMatrixDef_14 α γ t (1 : Matrix A A (WittSubspaceNs46 p))).updateRow α
      (matrixZmodMatrixDef_14 α γ t (1 : Matrix A A (WittSubspaceNs46 p)) α +
          ((p : WittSubspaceNs46 p) ^ 1 * χ) • matrixZmodMatrixDef_14 α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [matrixZmodMatrixDef_14, matrixMatrixDef_234, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : WittSubspaceNs46 p) * χ := by linear_combination (-1 : WittSubspaceNs46 p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [matrixZmodMatrixDef_14, matrixMatrixDef_234, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.wittSubspaceDef_454 Z _ _ α γ 1 χ h IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_40 h t) (witt_subspace_le_lem_1136 h)]

theorem witt_subspace_eq_lem_1662 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : MatrixLinearNs1134 (fun ω (_ : Unit) => Z a ω) :=
    IsConvexMeasureExistsPred82.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun _ : Unit =>
        Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have artin_galois_le_lem_2234 := fr.sub Z 1 ia (Pi.single (a, i) 1) IsConvexMeasureExistsPred82 matrix_eq_lem_2976 fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) IsConvexMeasureExistsPred82 (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) matrix_eq_lem_2976
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, artin_galois_le_lem_2234]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def wittSubspaceDef_604 (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := coreArithmeticDef_1952 γ α j

omit [Fintype A] in
theorem witt_subspace_eq_zero_lem_250 (a : A) (hj : (j : ℕ) = 0) : matrixDef_112 a j = 0 := by
  funext x
  simp [matrixDef_112, hj]

omit [Fintype A] in
theorem witt_subspace_eq_lem_358 (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    matrixDef_112 a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [matrixDef_112, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem witt_subspace_eq_zero_lem_218 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) :
    ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) IsConvexMeasureExistsPred82 matrix_eq_lem_2976
  rwa [zero_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at this

def sumDef_306 (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 A n κ x y * b y

theorem witt_subspace_eq_lem_1978 (a a' c : A × Fin n → ℝ≥0) : sumDef_306 κ (a + a') c =
    sumDef_306 κ a c + sumDef_306 κ a' c := by
  simp only [sumDef_306, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem witt_subspace_eq_zero_lem_120 (a c c' : A × Fin n → ℝ≥0) : sumDef_306 κ a (c + c') =
    sumDef_306 κ a c + sumDef_306 κ a c' := by
  simp only [sumDef_306, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem witt_subspace_eq_zero_lem_212 (c : A × Fin n → ℝ≥0) : sumDef_306 κ 0 c = 0 := by simp [sumDef_306]

theorem witt_subspace_eq_zero_lem_86 (a : A × Fin n → ℝ≥0) : sumDef_306 κ a 0 = 0 := by simp [sumDef_306]

theorem witt_subspace_ne_lem_42 (x y : A × Fin n) : sumDef_306 κ (Pi.single x 1) (Pi.single y 1) =
    matrixMatrixDef_4 A n κ x y := by
  simp only [sumDef_306, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem witt_subspace_eq_lem_78 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (h : α ≠ γ) :
    tensorLiouvilleDef_126 (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (coreArithmeticDef_1952 α γ j)) = ((j : ℕ) + 1) * κ ∧
    tensorLiouvilleDef_126 (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (wittSubspaceDef_604 α γ j)) = (j : ℕ) * κ ∧
    norm_integral_eq_of_measurable_lem (ξ Z 1 (coreArithmeticDef_1952 α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← convex_measure_eq_zero_lem_266, fr.gram _ _ _ _ IsConvexMeasureExistsPred82 matrix_eq_lem_2976, fr.gram _ _ _ _ IsConvexMeasureExistsPred82 matrix_eq_lem_2976,
      fr.gram _ _ _ _ IsConvexMeasureExistsPred82 matrix_eq_lem_2976]
  change sumDef_306 κ _ _ = _ ∧ sumDef_306 κ _ _ = _ ∧ sumDef_306 κ _ _ = _
  rw [wittSubspaceDef_604, witt_subspace_eq_lem_878, witt_subspace_eq_lem_878]
  simp only [witt_subspace_eq_lem_1978, witt_subspace_eq_zero_lem_120, witt_subspace_ne_lem_42]
  by_cases hj : (j : ℕ) = 0
  · simp only [witt_subspace_eq_zero_lem_250 _ hj, witt_subspace_eq_zero_lem_212, witt_subspace_eq_zero_lem_86, matrixMatrixDef_4, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [witt_subspace_eq_lem_358 _ hk, witt_subspace_ne_lem_42, matrixMatrixDef_4, hk]
    simp [h, Ne.symm h]
    ring

def matrixDef_340 (α γ : A) : Matrix Bool A (WittSubspaceNs46 p) :=
  fun b l => (1 : Matrix A A (WittSubspaceNs46 p)) (if b then γ else α) l

def IsWittSubspaceNePred (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem matrix_ne_lem_4 (h : α ≠ γ) (b : Bool) : IsWittSubspaceNePred h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem matrix_eq_lem_2020 (h : α ≠ γ) (z : WittSubspaceNs46 p) :
    matrixMatrixDef_24 z (matrixDef_340 α γ) = (matrixZmodMatrixDef_14 α γ z (1 : Matrix A A (WittSubspaceNs46 p))).submatrix
        (IsWittSubspaceNePred h) id := by
  funext b l
  cases b <;> simp [matrixMatrixDef_24, matrixZmodMatrixDef_14, matrixMatrixDef_234, matrixDef_340, matrix_ne_lem_4, Matrix.one_apply, h]

omit [NeZero p] in
theorem witt_subspace_prop_of_matrix_lem_24 (h : α ≠ γ) (z : WittSubspaceNs46 p) : IsFrame (matrixMatrixDef_24 z (matrixDef_340 α γ)) := by
  rw [matrix_eq_lem_2020 h]
  exact (witt_subspace_prop_of_matrix_lem_40 h z).comp _ (IsWittSubspaceNePred h).injective

theorem witt_subspace_eq_lem_1122 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittSubspaceNs46 p) :
    ξ Z (matrixZmodMatrixDef_14 α γ z 1) (coreArithmeticDef_1952 α γ j) =
        ξ Z (matrixMatrixDef_24 z (matrixDef_340 α γ)) (wittSubspaceDef_758 j) := by
  rw [fr.sub Z _ (IsWittSubspaceNePred h) _ IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_40 h z) fun q hq => ?_, matrix_eq_lem_2020 h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [coreArithmeticDef_1952, wittSubspaceDef_758, matrix_ne_lem_4, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [matrix_ne_lem_4, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [matrix_ne_lem_4, e]⟩
    simp [coreArithmeticDef_1952, hα, hγ]

theorem witt_teichmuller_eq_lem_24 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (h : α ≠ γ) {a b : AlgClosureLoc6 p}
    (hab : a ≠ b) :
    tensorLiouvilleDef_126 (ξ Z (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p a) 1) (coreArithmeticDef_1952 α γ j))
      (ξ Z (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p b) 1) (coreArithmeticDef_1952 α γ j)) =
          2 * (j : ℕ) * κ := by
  rw [witt_subspace_eq_lem_1122 fr IsConvexMeasureExistsPred82 h, witt_subspace_eq_lem_1122 fr IsConvexMeasureExistsPred82 h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : IsFrame (matrixDef_340 α γ : Matrix Bool A (WittSubspaceNs46 p)) :=
      matrix_eq_lem_2976.comp _ (IsWittSubspaceNePred h).injective
  have P := witt_subspace_eq_lem_2534 p W n ζ ξ κ fr Z (matrixDef_340 α γ) j ta tb ta IsConvexMeasureExistsPred82 hw hu
  obtain ⟨G₁, G₂, -⟩ := core_arithmetic_eq_lem_4684 p W n ζ ξ κ fr Z (matrixMatrixDef_24 ta (matrixDef_340 α γ)) j IsConvexMeasureExistsPred82
      (witt_subspace_prop_of_matrix_lem_24 h ta)
  have box := CoreArithmeticNs2318.convex_measure_eq_lem_2582 (ξ Z (matrixMatrixDef_24 ta (matrixDef_340 α γ)) (wittSubspaceDef_758 j))
    (ξ Z (matrixMatrixDef_24 tb (matrixDef_340 α γ)) (wittSubspaceDef_758 j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
theorem witt_subspace_eq_lem_998 (h : α ≠ γ) :
    mass_2 n κ (fun i => coreArithmeticDef_1952 α γ j (α, i)) - mass_2 n κ
        (fun i => coreArithmeticDef_1952 α γ j (γ, i)) = κ := by
  have hα : ∀ i, coreArithmeticDef_1952 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [coreArithmeticDef_1952, h]
  have hγ : ∀ i, coreArithmeticDef_1952 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [coreArithmeticDef_1952, Ne.symm h]
  simp only [Heights.mass_2, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have coeff_ne_zero_of_val_lem : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [coeff_ne_zero_of_val_lem]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring

variable (b : CoreArithmeticNs168 ζ κ (fun _ : Unit => (j : ℕ)) (primeZmodDef_46 Z α γ))

theorem zmod_eq_lem_364 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (side : Bool) :
    artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) ((b.X ()).ζ (coreArithmeticDef_62 ((p : ZMod (p ^ ((j : ℕ) + 1))) • convexMeasureDef_40 side.toNat))) =
      ξ Z 1 (matrixDef_112 (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, _root_.zero_smul, show coreArithmeticDef_62 (0 : IsSubmoduleIffPred42 p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).witt_subspace_eq_of_mvpoly_poly_lem_350.bot, witt_subspace_eq_zero_lem_250 _ hj,
      witt_subspace_eq_zero_lem_218 fr IsConvexMeasureExistsPred82]
    exact ConvexMeasureNs826.convex_measure_eq_zero_lem_734 _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have matrix_linear_eq_lem_14132 : k < n := by omega
    have hln : ∀ a : IsSubmoduleIffPred42 p (j : ℕ), coreArithmeticDef_62 ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) =
        mvpolyPolyDef_42 a ((⟨k, matrix_linear_eq_lem_14132⟩ : Fin n) + 1) := by
      intro a
      simp only [MatrixLinearNs1650.mvpolyPolyDef_42, coreArithmeticDef_62]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, witt_subspace_eq_lem_358 _ hk]
    cases side
    · have e := b.zmod_le_fld_2 () 0 ⟨k, matrix_linear_eq_lem_14132⟩ (by simp; omega)
      simp only [zmodZmodDef, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
      refine e.trans ?_
      exact witt_subspace_eq_lem_1662 fr IsConvexMeasureExistsPred82 α _
    · have e := b.abelianHeightsDef_790 () ⟨k, matrix_linear_eq_lem_14132⟩ (by simp; omega)
      refine e.trans ?_
      exact witt_subspace_eq_lem_1662 fr IsConvexMeasureExistsPred82 γ _

theorem zmod_eq_lem_758 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) :
    artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) ((b.X ()).ζ (coreArithmeticDef_62 ((p : ZMod (p ^ ((j : ℕ) + 1))) • convexMeasureDef_40 1))) =
        ξ Z 1 (matrixDef_112 γ j) :=
  zmod_eq_lem_364 b fr IsConvexMeasureExistsPred82 true

theorem witt_subspace_eq_lem_466 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) :
    artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) ((b.X ()).ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.zmod_le_fld_2 () 0 j le_rfl
  simp only [zmodZmodDef, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
  have hln : coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p (j : ℕ)) = MatrixLinearNs1650.mvpolyPolyDef_42 (convexMeasureDef_40 0) ((j : ℕ) + 1) := by
    simp [MatrixLinearNs1650.mvpolyPolyDef_42, coreArithmeticDef_62]
  rw [hln]
  exact e.trans (witt_subspace_eq_lem_1662 fr IsConvexMeasureExistsPred82 α j)

theorem zmod_eq_lem_850 (fr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) :
    artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) ((b.X ()).ζ (coreArithmeticDef_62 (convexMeasureDef_40 1)) ⊞₂ (b.X ()).ζ
        (coreArithmeticDef_62 ((p : ZMod (p ^ ((j : ℕ) + 1))) • convexMeasureDef_40 0))) =
      ξ Z 1 (wittSubspaceDef_604 α γ j) := by
  rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150]
  have e := b.abelianHeightsDef_790 () j le_rfl
  have hln : coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j : ℕ)) = MatrixLinearNs1650.mvpolyPolyDef_42 (convexMeasureDef_40 1) ((j : ℕ) + 1) := by
    simp [MatrixLinearNs1650.mvpolyPolyDef_42, coreArithmeticDef_62]
  rw [hln, e, show ζ (fun _ : Unit => primeZmodDef_46 Z α γ ((), true)) (Pi.single ((), j) 1) =
      ξ Z 1 (Pi.single (γ, j) 1)
    from witt_subspace_eq_lem_1662 fr IsConvexMeasureExistsPred82 γ j]
  have low := zmod_eq_lem_364 b fr IsConvexMeasureExistsPred82 false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [artin_galois_eq_lem_1890] at low
  rw [low, wittSubspaceDef_604, witt_subspace_eq_lem_878, fr.add _ _ _ _ IsConvexMeasureExistsPred82 matrix_eq_lem_2976]
end matrixDerivDef_4
end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.WittSubspaceNs792
