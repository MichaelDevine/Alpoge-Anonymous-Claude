import Proofs.CoreArithmetic.CoreArithmeticNs2430WittSubspaceWeightsPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2430InjZmodEqPart2
import Proofs.WittSubspace.CoreArithmeticNs2854WittSubspaceMatrixPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceWeightsNs10

section Weights

variable {n : ℕ} {σ : Type} [DecidableEq σ]

def coreArithmeticDef_712 (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

def sumDef_54 [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ n κ x y * b y

def sumDef_620 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)

theorem core_arithmetic_eq_lem_11342 [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    sumDef_54 κ a (b + b') = sumDef_54 κ a b + sumDef_54 κ a b' := by
  simp only [sumDef_54, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem witt_subspace_eq_lem_3320 [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    sumDef_54 κ (θ • b + r) e = θ * sumDef_54 κ b e + sumDef_54 κ r e := by
  simp only [sumDef_54, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem core_arithmetic_eq_lem_17416 [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    sumDef_54 κ r (coreArithmeticDef_712 q) = κ * sumDef_620 r q.1 q.2 := by
  simp only [sumDef_54, coreArithmeticDef_712, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [sumDef_620, Heights.matrixMatrixDef_4, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [Heights.matrixMatrixDef_4, hρ]
  · simp

omit [DecidableEq σ] in
theorem witt_subspace_eq_lem_2886 (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    sumDef_620 r ρ 0 = (core_arithmetic_eq_of_matrix_lem_476 (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [sumDef_620, core_arithmetic_eq_of_matrix_lem_476]

omit [DecidableEq σ] in
theorem witt_subspace_eq_lem_2054 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    sumDef_620 r ρ (k + 1) = sumDef_620 r ρ k + (core_arithmetic_eq_of_matrix_lem_476 (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [sumDef_620, core_arithmetic_eq_of_matrix_lem_476, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1),
        min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring

theorem witt_subspace_eq_lem_2572 (α γ : σ) (h : 0 < n) :
    coreArithmeticDef_1952 α γ (⟨0, h⟩ : Fin n) = coreArithmeticDef_712 (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [coreArithmeticDef_1952, coreArithmeticDef_712, Fin.ext_iff]

theorem witt_subspace_eq_lem_582 {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    coreArithmeticDef_1952 α γ (⟨k + 1, h⟩ : Fin n) =
        coreArithmeticDef_712 (α, ⟨k + 1, h⟩) + coreArithmeticDef_712 (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [coreArithmeticDef_1952, coreArithmeticDef_712, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [coreArithmeticDef_1952, coreArithmeticDef_712, Fin.ext_iff, hl]
    · simp [coreArithmeticDef_1952, coreArithmeticDef_712, hl, hl']

theorem witt_subspace_eq_lem_3484 [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ)
    (j : Fin n)
    (hj : core_arithmetic_eq_of_matrix_lem_476 (fun i => r (α, i)) j = core_arithmetic_eq_of_matrix_lem_476 (fun i => r (γ, i)) j) :
    sumDef_54 κ r (coreArithmeticDef_1952 α γ j) = sumDef_54 κ r (coreArithmeticDef_1952 γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [witt_subspace_eq_lem_2572, witt_subspace_eq_lem_2572, core_arithmetic_eq_lem_17416, core_arithmetic_eq_lem_17416]
    simp only [witt_subspace_eq_lem_2886]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [witt_subspace_eq_lem_582 hαγ, witt_subspace_eq_lem_582 hαγ.symm, core_arithmetic_eq_lem_11342, core_arithmetic_eq_lem_11342,
      core_arithmetic_eq_lem_17416, core_arithmetic_eq_lem_17416, core_arithmetic_eq_lem_17416, core_arithmetic_eq_lem_17416]
    simp only [witt_subspace_eq_lem_2054]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring

theorem witt_subspace_le_lem_1340 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun i => coreArithmeticDef_1952 α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold core_arithmetic_eq_of_matrix_lem_476
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [coreArithmeticDef_1952, hαγ, hi]) (by simp)]
  simp [coreArithmeticDef_1952]

theorem witt_subspace_le_lem_610 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun i => coreArithmeticDef_1952 α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold core_arithmetic_eq_of_matrix_lem_476
  cases k with
  | zero => simp [coreArithmeticDef_1952, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [coreArithmeticDef_1952, hαγ.symm]
      omega) (by simp)]
    simp [coreArithmeticDef_1952, hαγ.symm]

theorem witt_subspace_eq_lem_816 (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun i => θ * f i + g i) m = θ * core_arithmetic_eq_of_matrix_lem_476 f m + core_arithmetic_eq_of_matrix_lem_476 g m := by
  simp only [core_arithmetic_eq_of_matrix_lem_476, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem witt_subspace_le_lem_904 (f : Fin n → ℝ≥0) (i : Fin n) : core_arithmetic_eq_of_matrix_lem_476 f i = f i + core_arithmetic_eq_of_matrix_lem_476 f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have core_arithmetic_eq_lem_15176 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [core_arithmetic_eq_of_matrix_lem_476, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem witt_subspace_exists_lem_30 {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : IsConvexMeasureLePred8 (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • coreArithmeticDef_1952 X Y j + r ∧
      (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun i => r (Y, i)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun i => r (X, i)) m) ∧
      core_arithmetic_eq_of_matrix_lem_476 (fun i => r (X, i)) j = core_arithmetic_eq_of_matrix_lem_476 (fun i => r (Y, i)) j := by
  set e := coreArithmeticDef_1952 X Y j with he
  set θ : ℝ≥0 := core_arithmetic_eq_of_matrix_lem_476 (fun i => a (X, i)) j - core_arithmetic_eq_of_matrix_lem_476 (fun i => a (Y, i)) j with hθ
  have h_norm_le_hyp_48 : (θ : ℝ) = core_arithmetic_eq_of_matrix_lem_476 (fun i => a (X, i)) j - core_arithmetic_eq_of_matrix_lem_476 (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, coreArithmeticDef_1952]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := witt_subspace_le_lem_904 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have core_arithmetic_eq_lem_23628 := NNReal.coe_le_coe.2 h4
      push_cast at h5 core_arithmetic_eq_lem_23628 ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := witt_subspace_le_lem_904 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have core_arithmetic_eq_lem_23628 := NNReal.coe_le_coe.2 h4
      push_cast at h5 core_arithmetic_eq_lem_23628 ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have h_step_hyp_24042 : ∀ ρ m, (core_arithmetic_eq_of_matrix_lem_476 (fun i => a (ρ, i)) m : ℝ) =
      θ * core_arithmetic_eq_of_matrix_lem_476 (fun i => e (ρ, i)) m + core_arithmetic_eq_of_matrix_lem_476 (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := witt_subspace_eq_lem_816 θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) :=
        funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := h_step_hyp_24042 X m
    have h2 := h_step_hyp_24042 Y m
    rw [he, witt_subspace_le_lem_1340 hXY] at h1
    rw [he, witt_subspace_le_lem_610 hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases h_le_hyp_3750 : m ≤ (j : ℕ)
      · have h_step_hyp_23508 : m = j := by omega
        rw [ite_eq_left h_le_hyp_3750] at h1
        subst h_step_hyp_23508
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right h_le_hyp_3750] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := h_step_hyp_24042 X j
    have h2 := h_step_hyp_24042 Y j
    rw [he, witt_subspace_le_lem_1340 hXY, ite_eq_left le_rfl] at h1
    rw [he, witt_subspace_le_lem_610 hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith

end Weights

section Frames

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
  {ξ : MatrixZmodStruct10 W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
  {Z : A → towerBound → ZMod (p ^ n)}

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
theorem matrix_eq_of_prime_lem_24 {M : Matrix σ A (WittSubspaceNs46 p)} (hM : IsFrame M) (v : σ → WittSubspaceNs46 p)
    (core_arithmetic_eq_lem_15176 : ∀ α, IsUnit (v α)) :
    IsFrame (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (core_arithmetic_eq_lem_15176 α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0)
        (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold IsFrame
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
theorem matrix_eq_lem_436 {M : Matrix σ A (WittSubspaceNs46 p)} {X Y : σ} (hXY : X ≠ Y) (d : WittSubspaceNs46 p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : WittSubspaceNs46 p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : WittSubspaceNs46 p)) Y d α * M α l) Y +
          ((p : WittSubspaceNs46 p) ^ 0 * 1) • (Matrix.of fun α l =>
              Function.update (fun _ => (1 : WittSubspaceNs46 p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]

omit [NeZero p] [Fintype σ] in
theorem witt_subspace_eq_lem_2672 {Y : σ} {d : WittSubspaceNs46 p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : WittSubspaceNs46 p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]

omit [NeZero p] [Fintype A] [DecidableEq A] in
theorem witt_subspace_prop_of_matrix_prime_lem {M : Matrix σ A (WittSubspaceNs46 p)} (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y)
    {d : WittSubspaceNs46 p}
    (hd : IsUnit d) : IsFrame (M.updateRow Y (d • M Y + M X)) := by
  rw [matrix_eq_lem_436 hXY d]
  exact CoreArithmeticNs2854.WittSubspaceNs398.witt_subspace_prop_of_matrix_prime_lem (matrix_eq_of_prime_lem_24 hM _ (witt_subspace_eq_lem_2672 hd)) (Ne.symm hXY) _

theorem witt_subspace_eq_of_matrix_lem_48 (hr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω))
    {M : Matrix σ A (WittSubspaceNs46 p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittSubspaceNs46 p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun i => b (Y, i)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [matrix_eq_lem_436 hXY d, hr.wittSubspaceDef_454 Z _ b Y X 0 1 (Ne.symm hXY) IsConvexMeasureExistsPred82
      (matrix_eq_of_prime_lem_24 hM _ (witt_subspace_eq_lem_2672 hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ IsConvexMeasureExistsPred82 hM (witt_subspace_eq_lem_2672 hd)

theorem witt_subspace_eq_of_matrix_lem_72 (hr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω))
    {M : Matrix σ A (WittSubspaceNs46 p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittSubspaceNs46 p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun i => b (Y, i)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun i => b (X, i)) m) :
    ξ Z (matrixZmodMatrixDef_14 X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q =>
        b (Equiv.swap X Y q.1, q.2) := by
  have hH : IsFrame (matrixZmodMatrixDef_14 X Y d M) :=
      CoreArithmeticNs2854.WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 (WittSubspaceNs462.inj_eq_lem_208 hXY) d hM
  rw [← witt_subspace_eq_of_matrix_lem_48 hr IsConvexMeasureExistsPred82 hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_prime_lem hM hXY hd) fun q hq =>
        absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, matrixZmodMatrixDef_14, matrixMatrixDef_234, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, matrixZmodMatrixDef_14, matrixMatrixDef_234, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, matrixZmodMatrixDef_14, matrixMatrixDef_234, h1, Equiv.swap_apply_of_ne_of_ne h2 h1,
            Ne.symm h2]
  · funext q
    simp

theorem witt_subspace_eq_of_matrix_lem_142 (hr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω))
    {M : Matrix σ A (WittSubspaceNs46 p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittSubspaceNs46 p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun i => r (Y, i)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : core_arithmetic_eq_of_matrix_lem_476 (fun i => r (X, i)) j = core_arithmetic_eq_of_matrix_lem_476 (fun i => r (Y, i)) j) :
    tensorLiouvilleDef_126 (ξ Z M r) (ξ Z (matrixZmodMatrixDef_14 X Y d M) (coreArithmeticDef_1952 X Y j)) =
             sumDef_54 κ r (coreArithmeticDef_1952 X Y j) := by
  have he : ∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun i => coreArithmeticDef_1952 X Y j (Y, i)) m ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun i => coreArithmeticDef_1952 X Y j (X, i)) m := by
    intro m
    rw [witt_subspace_le_lem_1340 hXY, witt_subspace_le_lem_610 hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => coreArithmeticDef_1952 X Y j (Equiv.swap X Y q.1, q.2)) =
      coreArithmeticDef_1952 Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [coreArithmeticDef_1952, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [coreArithmeticDef_1952, hXY, Ne.symm hXY]
      · simp [coreArithmeticDef_1952, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [witt_subspace_eq_of_matrix_lem_72 hr IsConvexMeasureExistsPred82 hM hXY hd he, hswap, ← witt_subspace_eq_of_matrix_lem_48 hr IsConvexMeasureExistsPred82 hM hXY hd hr₁,
    hr.gram Z _ r _ IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_prime_lem hM hXY hd)]
  exact (witt_subspace_eq_lem_3484 κ r hXY j hr₂).symm

end Frames

end WittSubspaceWeightsNs10

open Classical in
theorem witt_subspace_eq_lem_1652 : WittSubspaceWeightsNs10 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c IsConvexMeasureExistsPred82 hw hinj hI hP
  obtain ⟨B₀, core_arithmetic_eq_lem_21894, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ :=
      fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, IsFrame (matrixMatrixDef_234 top bot t w) :=
      fun t => CoreArithmeticNs2854.WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 hinj t hw
  have h_step_hyp_40852 : ∀ (t : WittSubspaceNs46 p) {M : Matrix σ A (WittSubspaceNs46 p)}, IsFrame M →
      IsFrame (matrixZmodMatrixDef_14 (top β) (bot β) t M) :=
    fun t _ hM => CoreArithmeticNs2854.WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 (WittSubspaceNs462.inj_eq_lem_208 hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := coreArithmeticDef_1952 (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, coreArithmeticDef_1952]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have h_step_hyp_52800 : ∀ t, ξ Z (matrixMatrixDef_234 top bot t w) e = ξ Z (matrixZmodMatrixDef_14 (top β) (bot β) t w) e :=
      fun t =>
    WittSubspaceNs462.witt_subspace_eq_of_matrix_lem_86 hr IsConvexMeasureExistsPred82 S (hframe t) (h_step_hyp_40852 t hw)
        (WittSubspaceNs462.witt_subspace_eq_of_matrix_inj_lem_4 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 core_arithmetic_eq_lem_21894 h (Finset.mem_insert_self _ _)
  have supp_deg_mem_lem : ∀ t, ξ Z (matrixMatrixDef_234 top bot t w) (θ • e) = θ • ξ Z (matrixMatrixDef_234 top bot t w) e :=
      fun t =>
    hr.smul Z _ θ e IsConvexMeasureExistsPred82 (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_1786, supp_deg_mem_lem]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (h_step_hyp_52800 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra h_step_hyp_23630
    apply ht
    rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_1786, supp_deg_mem_lem]
    exact congrArg (θ • ·) ((hB t h_step_hyp_23630 _ (WittVector.teichmuller_coeff_zero p t)).1.trans
        (h_step_hyp_52800 _).symm)
  have matrix_linear_eq_lem_5466 : (θ • c).matrix_linear_le_lem_12 ≤ θ * (mass_2 n κ (fun i => e (top β, i)) - mass_2 n κ fun i =>
      e (bot β, i)) := by
    have h : (θ • c).matrix_linear_le_lem_12 = θ * c.matrix_linear_le_lem_12 := by
      simp [ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs2026.ConvexMeasureNs1422.sum_eq_lem_966, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have matrix_linear_eq_lem_7668 : sumDef_164 κ top bot (θ • e) =
      θ * (mass_2 n κ (fun i => e (top β, i)) - mass_2 n κ fun i => e (bot β, i)) := by
    unfold sumDef_164
    rw [Finset.sum_eq_single β]
    · simp only [Heights.mass_2, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ coeff_ne_zero_of_val_lem
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact coeff_ne_zero_of_val_lem (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact coeff_ne_zero_of_val_lem (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Heights.mass_2, h1, h2]
    · simp
  have core_arithmetic_eq_lem_15176 : ∀ v, tensorLiouvilleDef_126 (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a)
      (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) e) ≤
      c.convex_measure_le_lem_46 (zmodZmodDef_250 (N v : ZMod p)) (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) := by
    intro v
    set u : WittSubspaceNs46 p := (N v : WittSubspaceNs46 p) with hu
    set M := matrixMatrixDef_234 top bot u w with hM
    obtain ⟨val_fld_6330, r, hθ₁, hsplit, hr₁, hr₂⟩ := WittSubspaceWeightsNs10.witt_subspace_exists_lem_30 hXY (hI β) j
    have matrix_linear_exists_lem_288 : zmodZmodDef_250 (N v : ZMod p) = ((u.coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p) : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) := by
      simp only [zmodZmodDef_250, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 core_arithmetic_eq_lem_21894 h (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have h_step_hyp_26934 := hB _ huB u rfl
    have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (ξ Z M e) ^ 2 = WittSubspaceWeightsNs10.sumDef_54 κ e e := by
      rw [← convex_measure_eq_zero_lem_266]
      exact hr.gram Z M e e IsConvexMeasureExistsPred82 (hframe u)
    have h_le_hyp_14472 : norm_integral_eq_of_measurable_lem (ξ Z w e) ^ 2 = WittSubspaceWeightsNs10.sumDef_54 κ e e := by
      rw [← convex_measure_eq_zero_lem_266]
      exact hr.gram Z w e e IsConvexMeasureExistsPred82 hw
    have h_step_hyp_32810 : norm_integral_eq_of_measurable_lem c = norm_integral_eq_of_measurable_lem (ξ Z M e) := by
      rw [← ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080 c ((u.coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p) : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)), h_step_hyp_26934.1,
          hM, h_step_hyp_52800]
    have hcon : WittSubspaceWeightsNs10.sumDef_54 κ e e ≤ c.convex_measure_le_lem_46 (zmodZmodDef_250 (N v : ZMod p)) (ξ Z M e) := by
      rw [← h_le_hyp_14472, matrix_linear_exists_lem_288, hM, h_step_hyp_52800]
      exact h_step_hyp_26934.2
    have hlip := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_lem_2242 c (zmodZmodDef_250 (N v : ZMod p)) (ξ Z M e) (val_fld_6330 • ξ Z M e)
    have hdist : dist (ξ Z M e) (val_fld_6330 • ξ Z M e) = (1 - val_fld_6330) * norm_integral_eq_of_measurable_lem (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - val_fld_6330 := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (val_fld_6330 • ξ Z M e) ^ 2 = ((1 - val_fld_6330) * norm_integral_eq_of_measurable_lem (ξ Z M e)) ^ 2 := by
        rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (convex_measure_eq_zero_lem_728 _)) two_ne_zero).1 h2
    have hcst : tensorLiouvilleDef_126 (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) (ξ Z M r)) c =
        WittSubspaceWeightsNs10.sumDef_54 κ r e := by
      refine tendsto_nhds_unique (ConvexMeasureNs2026.ConvexMeasureNs1422.tendsto_eq_lem_522 _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
          ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : MatrixLinearNs370.AlgClosureLoc6 p => (t : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra h_step_hyp_23630
        apply hx
        have h_step_hyp_27086 : t ∉ B₀ := fun h => h_step_hyp_23630 (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => h_step_hyp_23630 (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := WittSubspaceNs462.witt_subspace_eq_of_matrix_lem_86 hr IsConvexMeasureExistsPred82 S (h_step_hyp_40852 (t' - u) (hframe u))
            (h_step_hyp_40852 t' hw)
          (WittSubspaceNs462.witt_subspace_eq_of_matrix_inj_lem hinj β t' u w) he0
        beta_reduce
        rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, (hB t h_step_hyp_27086 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (WittSubspaceWeightsNs10.witt_subspace_eq_of_matrix_lem_142 hr IsConvexMeasureExistsPred82 (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = val_fld_6330 • ξ Z M e ⊞₂ ξ Z M r := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r IsConvexMeasureExistsPred82 (hframe u), hr.smul Z _ val_fld_6330 e IsConvexMeasureExistsPred82 (hframe u)]
    have prod_prop_lem := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 c (zmodZmodDef_250 (N v : ZMod p)) (val_fld_6330 • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at prod_prop_lem
    have hip : tensorLiouvilleDef_126 (ξ Z M a) (ξ Z M e) = val_fld_6330 * WittSubspaceWeightsNs10.sumDef_54 κ e e + WittSubspaceWeightsNs10.sumDef_54 κ
        r e := by
      rw [hr.gram Z M a e IsConvexMeasureExistsPred82 (hframe u)]
      conv_lhs => rw [hsplit]
      exact WittSubspaceWeightsNs10.witt_subspace_eq_lem_3320 κ val_fld_6330 e r e
    have hsq : (1 - (val_fld_6330 : ℝ)) * norm_integral_eq_of_measurable_lem (ξ Z M e) * norm_integral_eq_of_measurable_lem (ξ Z M e) =
        (1 - val_fld_6330) * WittSubspaceWeightsNs10.sumDef_54 κ e e := by
      rw [mul_assoc, ← sq, h_step_hyp_16176]
    rw [hdist, h_step_hyp_32810, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, tensorLiouvilleDef_126 (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a)
      (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) (θ • e)) ≤
      (θ • c).convex_measure_le_lem_46 (zmodZmodDef_250 (N v : ZMod p)) (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) := by
    intro v
    rw [supp_deg_mem_lem, convex_measure_eq_lem_5064, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_lt_lem_58]
    exact mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_15176 v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
