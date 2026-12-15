import Proofs.WittSubspace.Frames2MatrixZmodStruct6Part2
import Proofs.WittSubspace.AllDegreesFormPeriodicWittSubspaceLe
import Proofs.CoreArithmetic.CombinatoricsGraphNs638AlgebraCoreArithmeticEq
import Proofs.WittSubspace.Frames2WittTeichmullerMatrixPart5
import Proofs.WittSubspace.Frames2WittTeichmullerMatrixPart4

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceRuleNs4

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section h_step_hyp_25920
variable [Fact p.Prime]

def matrixDef_12 (α γ : σ) (y : WittSubspaceNs46 p) : Matrix σ σ (WittSubspaceNs46 p) := 1 + Matrix.single α γ y

theorem matrix_ne_lem_20 [Fintype σ] {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) (x y : WittSubspaceNs46 p) : matrixDef_12 α γ x * matrixDef_12 α γ y =
    matrixDef_12 α γ (x + y) := by
  simp only [matrixDef_12, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ coeff_ne_zero_of_val_lem.symm, add_zero,
    Matrix.single_add]
  abel

theorem matrix_eq_lem_1830 [Fintype σ] {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) (y : WittSubspaceNs46 p) : IsUnit (matrixDef_12 α γ y) :=
  IsUnit.of_mul_eq_one (matrixDef_12 α γ (-y)) (by
      rw [matrix_ne_lem_20 coeff_ne_zero_of_val_lem, add_neg_cancel, matrixDef_12, Matrix.single_zero, add_zero])

theorem witt_subspace_eq_of_matrix_lem_104 [Fintype σ] {w : Matrix σ σ (WittSubspaceNs46 p)} (h : IsUnit w) : IsFrame w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold IsFrame
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrix_eq_lem_436 {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) (y : WittSubspaceNs46 p) :
    (1 : Matrix σ σ (WittSubspaceNs46 p)).updateRow α
        (Pi.single α (1 : WittSubspaceNs46 p) + y • (Pi.single γ (1 : WittSubspaceNs46 p) : σ → WittSubspaceNs46 p)) =
      matrixDef_12 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [matrixDef_12, Matrix.updateRow_apply, coeff_ne_zero_of_val_lem.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [matrixDef_12, Matrix.updateRow_apply, hc, Matrix.one_apply_ne coeff_ne_zero_of_val_lem]
      · simp [matrixDef_12, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [matrixDef_12, Matrix.updateRow_apply, hr, Ne.symm hr]

def matrixDef_258 (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem witt_subspace_eq_lem_1218 (α γ : σ) (c : ℤ) :
    (matrixDef_258 α γ c).map (Int.cast : ℤ → WittSubspaceNs46 p) = matrixDef_12 α γ (c : WittSubspaceNs46 p) := by
  refine Matrix.ext fun r c => ?_
  simp only [matrixDef_258, matrixDef_12, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem sum_zmod_eq_lem_12 [Fintype σ] {n : ℕ} (E : σ → towerBound → ZMod (p ^ n)) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (c : ℕ) :
    (fun β ω => ∑ δ, ((matrixDef_258 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [matrixDef_258, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul,
        Finset.sum_add_distrib]
  · simp [matrixDef_258, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem matrix_abs_le_lem_12 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : core_arithmetic_eq_of_matrix_lem_476 b l' ≤ core_arithmetic_eq_of_matrix_lem_476 b l := by
  unfold core_arithmetic_eq_of_matrix_lem_476
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def matrixMatrixDef_16 (γ : σ) (s : WittSubspaceNs46 p) (w : Matrix σ σ (WittSubspaceNs46 p)) : Matrix σ σ (WittSubspaceNs46 p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem witt_subspace_prop_of_matrix_lem_12 [Fintype σ] (γ : σ) {s : WittSubspaceNs46 p} (hs : IsUnit s) {w : Matrix σ σ (WittSubspaceNs46 p)}
    (hw : IsUnit w) :
    IsUnit (matrixMatrixDef_16 γ s w) := by
  have e : matrixMatrixDef_16 γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [matrixMatrixDef_16, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem witt_teichmuller_eq_lem_8 {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) (z : WittSubspaceNs46 p) :
    wittTeichmullerMatrixDef_2 γ t (matrixMatrixDef_16 γ (WittVector.teichmuller p
        ((t⁻¹ : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) : MatrixLinearNs370.AlgClosureLoc6 p)) (matrixDef_12 α γ z)) =
      matrixDef_12 α γ (z * WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p)) := by
  have ht : WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p) * WittVector.teichmuller p
      ((t⁻¹ : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) : MatrixLinearNs370.AlgClosureLoc6 p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [wittTeichmullerMatrixDef_2, matrixMatrixDef_16, matrixDef_12, Matrix.of_apply, Matrix.add_apply,
          Matrix.single_apply, ite_true, coeff_ne_zero_of_val_lem,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases h_step_hyp_29964 : r = α
      · subst h_step_hyp_29964; simp [wittTeichmullerMatrixDef_2, matrixMatrixDef_16, matrixDef_12, Matrix.single_apply, hr, mul_comm]
      · simp [wittTeichmullerMatrixDef_2, matrixMatrixDef_16, matrixDef_12, Matrix.single_apply, hr, Ne.symm h_step_hyp_29964,
            Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [wittTeichmullerMatrixDef_2, matrixMatrixDef_16, matrixDef_12, Matrix.single_apply, hc, Ne.symm hc,
          Matrix.one_apply_ne (Ne.symm hc)]
    · simp [wittTeichmullerMatrixDef_2, matrixMatrixDef_16, matrixDef_12, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem witt_teichmuller_matrix_eq_lem_10 (γ : σ) (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    wittTeichmullerMatrixDef_2 γ t (1 : Matrix σ σ (WittSubspaceNs46 p)) =
        matrixMatrixDef_16 γ (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [wittTeichmullerMatrixDef_2, matrixMatrixDef_16]
    · simp [wittTeichmullerMatrixDef_2, matrixMatrixDef_16, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [wittTeichmullerMatrixDef_2, matrixMatrixDef_16, hc]
    · simp [wittTeichmullerMatrixDef_2, matrixMatrixDef_16, hc, Matrix.one_apply_ne hr]

end h_step_hyp_25920

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n}

theorem witt_subspace_eq_of_matrix_zmod_lem_4 (hU : MatrixZmodStruct16 ξ) (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ)
    {s : WittSubspaceNs46 p}
    (hs : IsUnit s) {w : Matrix σ σ (WittSubspaceNs46 p)} (hE : MatrixLinearNs1134 fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (matrixMatrixDef_16 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (witt_subspace_eq_of_matrix_lem_104 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem zmod_le_lem_100 (lim : CoreArithmeticNs2248) (hξ : MatrixSumZmodStruct4 ζ ξ) (hU : MatrixZmodStruct16 ξ) (a : σ × Fin n → ℝ≥0)
    {α γ : σ}
    (coeff_ne_zero_of_val_lem : α ≠ γ) (i : ℕ) (h_step_hyp_24042 : ∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (m + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m)
    (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → towerBound → ZMod (p ^ n)) (χ : WittSubspaceNs46 p), (MatrixLinearNs1134 fun ω β => E β ω) →
      ξ E (matrixDef_12 α γ ((p : WittSubspaceNs46 p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (witt_subspace_eq_of_matrix_lem_104 (matrix_eq_lem_1830 coeff_ne_zero_of_val_lem _)) ?_, hξ.base E a hE]
    intro r c
    have e : matrixDef_12 α γ ((p : WittSubspaceNs46 p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (WittSubspaceNs46 p)) r c =
        Matrix.single α γ ((p : WittSubspaceNs46 p) ^ (i + j) * χ) r c := by
      simp [matrixDef_12]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := abs_eq_lem_532 p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : WittSubspaceNs46 p) ^ (i + j) * χ = (p : WittSubspaceNs46 p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := Units.mk0 (t 0) h0
    set s : WittSubspaceNs46 p := WittVector.teichmuller p ((u⁻¹ : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) : MatrixLinearNs370.AlgClosureLoc6 p)
    have primeSpectrumIdealPrimeDef : WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact primeSpectrumIdealPrimeDef)
    set z : WittSubspaceNs46 p := (p : WittSubspaceNs46 p) ^ (i + j) + (p : WittSubspaceNs46 p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p) = (p : WittSubspaceNs46 p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := primeSpectrumIdealPrimeDef
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : WittSubspaceNs46 p) ^ (i + (j + 1)) * χ') * hts'
    have hF := sum_zmod_eq_lem_12 (p := p) E coeff_ne_zero_of_val_lem (i + j)
    have h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω β => ∑ δ, ((matrixDef_258 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E
        δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((matrixDef_258 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω :=
              fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert CombinatoricsGraphNs638.core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have h_le_hyp_10802 : ∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun l => a (α, l)) (m + (i + j)) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun l => a (γ, l)) m := fun m =>
      (matrix_abs_le_lem_12 _ (by omega)).trans (h_step_hyp_24042 m)
    have hmid : ξ E (matrixDef_12 α γ z) a = ζ E a := by
      have e : matrixDef_12 α γ z = matrixDef_12 α γ ((p : WittSubspaceNs46 p) ^ (i + (j + 1)) * (χ' * s)) *
          (matrixDef_258 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → WittSubspaceNs46 p) := by
        have hz' : (p : WittSubspaceNs46 p) ^ (i + (j + 1)) * (χ' * s) +
            (((p : ℤ) ^ (i + j) : ℤ) : WittSubspaceNs46 p) = z := by
          simp only [z]; push_cast; ring
        rw [witt_subspace_eq_lem_1218, matrix_ne_lem_20 coeff_ne_zero_of_val_lem, hz']
      rw [e, ← hξ.pull E _ _ a hE h_exp_le_hyp_114 (witt_subspace_eq_of_matrix_lem_104 (matrix_eq_lem_1830 coeff_ne_zero_of_val_lem _)),
        ih (j + 1) (by omega) _ (χ' * s) h_exp_le_hyp_114, hF, hξ.wittSubspaceDef_454 E a α γ (i + j) 1 coeff_ne_zero_of_val_lem hE h_le_hyp_10802]
    obtain ⟨N, -, hN⟩ := hξ.convexMeasureDef_208 E γ hE
    have hA := hN (matrixMatrixDef_16 γ s (matrixDef_12 α γ z)) a u
        (witt_subspace_eq_of_matrix_lem_104 (witt_subspace_prop_of_matrix_lem_12 γ hs (matrix_eq_lem_1830 coeff_ne_zero_of_val_lem z)))
    beta_reduce at hA
    rw [witt_teichmuller_eq_lem_8 coeff_ne_zero_of_val_lem, hz, witt_subspace_eq_of_matrix_zmod_lem_4 hU E a γ hs hE (matrix_eq_lem_1830 coeff_ne_zero_of_val_lem z),
        hmid] at hA
    have hB := hN (1 : Matrix σ σ (WittSubspaceNs46 p)) a u (witt_subspace_eq_of_matrix_lem_104 isUnit_one)
    beta_reduce at hB
    rw [witt_teichmuller_matrix_eq_lem_10, witt_subspace_eq_of_matrix_zmod_lem_4 hU E a γ (IsUnit.of_mul_eq_one _ primeSpectrumIdealPrimeDef) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end WittSubspaceRuleNs4

open WittSubspaceRuleNs4 in
theorem witt_subspace_eq_lem_3544 : WittSubspaceRuleNs4 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ coeff_ne_zero_of_val_lem hE h_step_hyp_24042
  rw [matrix_eq_lem_436 coeff_ne_zero_of_val_lem]
  simpa using zmod_le_lem_100 lim hξ hU a coeff_ne_zero_of_val_lem i h_step_hyp_24042 n 0 (by omega) E χ hE

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs866

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_lem_3374 {L : Type*} [CoreArithmeticExtendNs4 L] (e : PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureLatticeNs L) (x y : FilteredRingGrading L) :
    dist (e • x) (e • y) = dist x y :=
  FilteredRingGrading.convex_measure_eq_lem_2630 _ _ _ (PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureLatticeNs.convex_measure_le_lem_1476 e x y)

def matrixSumZmodDef_8 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) :
    Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d *
      (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem sum_zmod_eq_lem_28 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((matrixSumZmodDef_8 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [matrixSumZmodDef_8, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem witt_subspace_eq_of_zmod_lem_16 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    [NeZero q]
    {Y : A ⊕ B → towerBound → ZMod q} (hY : MatrixLinearNs1134 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    MatrixLinearNs1134 fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)

theorem zmod_eq_lem_1092 {q : ℕ} [NeZero q] {E : towerBound → ZMod q} (hE : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun ω (_ : Unit) =>
    E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)

theorem zmod_eq_of_matrix_coeff_lem {C : Type} (w : Matrix Unit C (WittSubspaceNs46 p)) (x : C) (h : (w () x).coeff 0 ≠ 0) :
    IsFrame w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem witt_subspace_eq_of_zmod_lem_4 {W : MatrixLinearNs370.primeZmodDef_40 p} [NeZero p] {n : ℕ} {ζ : SchemesCurvesNs758 W n}
    {ξ : MatrixZmodStruct10 W n} {κ : ℝ}
    (rule : MatrixSumZmodStruct8 ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → towerBound → ZMod (p ^ n)} (hY : MatrixLinearNs1134 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ)
    (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((matrixSumZmodDef_8 b l d).map (Int.cast : ℤ → WittSubspaceNs46 p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := zmod_eq_lem_1092 (witt_subspace_eq_of_zmod_lem_16 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((matrixSumZmodDef_8 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => sum_zmod_eq_lem_28 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (matrixSumZmodDef_8 b l d) (1 : Matrix Unit Unit (WittSubspaceNs46 p)) a hY
    (by simpa only [sum_zmod_eq_lem_28] using hU)
    (zmod_eq_of_matrix_coeff_lem _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem witt_subspace_le_of_zmod_lem {q : ℕ} {U X X' : towerBound → ZMod q} (hX : MatrixLinearNs370.Loc X) (hX' : MatrixLinearNs370.Loc X')
    (d : ℤ) :
    MatrixLinearNs370.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ MatrixLinearNs370.H fun ω =>
        X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact MatrixLinearNs370.log_card_sum_le_lem_82 ((hX.mvpoly_poly_eq_lem_28 hX').convex_measure_eq_lem_7476 fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem witt_subspace_prop_of_zmod_lem_2 {W : MatrixLinearNs370.primeZmodDef_40 p} [NeZero p] {n : ℕ} {ζ : SchemesCurvesNs758 W n}
    {ξ : MatrixZmodStruct10 W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : MatrixSumZmodStruct8 ζ ξ κ) (hz : ZmodZmodStruct ζ κ κ₁ l) {A B : Type} [Fintype A]
        [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → towerBound → ZMod (p ^ n)} {V : B → towerBound → ZMod (p ^ n)}
    (hY : MatrixLinearNs1134 fun ω α => Sum.elim Z V α ω) (hY' : MatrixLinearNs1134 fun ω α => Sum.elim Z' V α ω) (b : B)
    (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((matrixSumZmodDef_8 b k d).map (Int.cast : ℤ → WittSubspaceNs46 p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((matrixSumZmodDef_8 b k d).map (Int.cast : ℤ → WittSubspaceNs46 p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(MatrixLinearNs370.H fun ω => Z k ω - Z' k ω) := by
  rw [witt_subspace_eq_of_zmod_lem_4 rule hY, witt_subspace_eq_of_zmod_lem_4 rule hY']
  refine (hz.mod _ _ _ (witt_subspace_eq_of_zmod_lem_16 hY b k d) (witt_subspace_eq_of_zmod_lem_16 hY' b k d)).trans ?_
  have IsConvexMeasureExistsPred82 : MatrixLinearNs370.Loc fun ω => Z k ω := hY.1.convex_measure_eq_lem_7476 fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : MatrixLinearNs370.Loc fun ω => Z' k ω := hY'.1.convex_measure_eq_lem_7476 fun ω ω' e => congrFun e (Sum.inl k)
  have hH := witt_subspace_le_of_zmod_lem (U := V b) IsConvexMeasureExistsPred82 hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem witt_subspace_eq_lem_1074 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    matrixDef_822 b k c (0 : MatrixLinearNs370.AlgClosureLoc6 p) = (matrixSumZmodDef_8 b k 0).map (Int.cast : ℤ → WittSubspaceNs46 p) := by
  ext u x
  rcases x with x | x <;> simp [matrixDef_822, matrixSumZmodDef_8, Pi.single_apply]

theorem witt_teichmuller_matrix_eq_lem_8 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    wittTeichmullerMatrixDef_2 (Sum.inr b) t (matrixDef_822 b k c (t : MatrixLinearNs370.AlgClosureLoc6 p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p) * (matrixSumZmodDef_8 b k ((p : ℤ) ^ c)).map
          (Int.cast : ℤ → WittSubspaceNs46 p) u x := by
  ext u x
  rcases x with x | x <;> simp [matrixDef_822, matrixSumZmodDef_8, wittTeichmullerMatrixDef_2, Pi.single_apply] <;> split_ifs <;>
      simp [mul_comm]

end WittSubspaceNs866

open WittSubspaceNs866 WittSubspaceNs204 in
theorem witt_subspace_eq_zero_lem_42 : WittSubspaceNs866 := by
  intro h_ne_zero_hyp_354 p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' h_step_hyp_50694 b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [witt_subspace_eq_lem_1074]
    exact witt_subspace_prop_of_zmod_lem_2 rule hz hY hY' b k 0 j
  set core_arithmetic_eq_lem_19620 : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := Units.mk0 t ht
  set r := (matrixSumZmodDef_8 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittSubspaceNs46 p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := h_step_hyp_50694 b
  have h_not_hyp_146 : IsFrame (matrixDef_822 b k c t) := zmod_eq_of_matrix_coeff_lem _ (Sum.inr b) (by simp [matrixDef_822])
  have artin_galois_le_lem_3434 : IsFrame r := zmod_eq_of_matrix_coeff_lem _ (Sum.inr b) (by simp [r, matrixSumZmodDef_8])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) :=
      fun _ => core_arithmetic_eq_lem_19620.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → towerBound → ZMod (p ^ n)}, (MatrixLinearNs1134 fun ω α => Y α ω) →
      ξ Y (wittTeichmullerMatrixDef_2 (Sum.inr b) core_arithmetic_eq_lem_19620 (matrixDef_822 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (core_arithmetic_eq_lem_19620 : MatrixLinearNs370.AlgClosureLoc6 p) from rfl, witt_teichmuller_matrix_eq_lem_8]
    exact rule.unit _ _ _ _ hY artin_galois_le_lem_3434 hu
  set T := fun D => PlacedTensorLiouville.MatrixLinearNs1650.convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D core_arithmetic_eq_lem_19620))
  have artin_galois_le_lem_2912 : ∀ {Y : A ⊕ B → towerBound → ZMod (p ^ n)}, (MatrixLinearNs1134 fun ω α => Y α ω) →
      IsZmodPropPred24 ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (T D • ξ Y (matrixDef_822 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (matrixDef_822 b k c t) a core_arithmetic_eq_lem_19620 h_not_hyp_146
  obtain ⟨c₁, h₁⟩ := artin_galois_le_lem_2912 hY hN
  obtain ⟨c₂, h₂⟩ := artin_galois_le_lem_2912 hY' hN'
  have h_step_hyp_38800 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → MatrixLinearExpansionNs y y' e → dist y y' ≤ e :=
    fun y y' e he h => (h_ne_zero_hyp_354 p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, h_le_hyp_11480, h_le_hyp_440, h_le_hyp_740, h_step_hyp_13614⟩ := (h₁.and
      (h₂.and ((prime_le_lem_94 (p := p) c₁ (half_pos hε)).and
    (prime_le_lem_94 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := h_step_hyp_38800 _ _ _ (half_pos hε).le (h_le_hyp_11480.mono h_le_hyp_740)
  have d₂ := h_step_hyp_38800 _ _ _ (half_pos hε).le (h_le_hyp_440.mono h_step_hyp_13614)
  have bound := witt_subspace_prop_of_zmod_lem_2 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← witt_subspace_eq_lem_3374 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (matrixDef_822 b k c t) a) (ξ (Sum.elim Z V) r a)
      (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (matrixDef_822 b k c t) a)]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end
