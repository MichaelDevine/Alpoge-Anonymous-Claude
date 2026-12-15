import Proofs.WittSubspace.Frames2WittTeichmullerMatrixPart4
import Proofs.WittSubspace.Frames2MatrixEq2976
import Proofs.WittSubspace.Frames2MatrixZmodStruct6Part2
import Proofs.WittSubspace.WittSubspaceNs702MatrixZmod6Part2

section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (MatrixLinearExpansionNs convexMeasureDef_274 ConvexMeasureCellNs8)

namespace WittSubspaceNs242

variable {p : ℕ} [Fact p.Prime]

open MatrixLinearNs1256

theorem witt_teichmuller_matrix_ne_lem {σ : Type} [DecidableEq σ] (α γ : σ) :
    matrixDetDef_52 α γ (0 : WittSubspaceNs46 p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDetDef_52, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [matrixDetDef_52, Matrix.updateRow_ne hk]

theorem witt_teichmuller_matrix_eq_lem_6 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    (h : α ≠ γ) (i : ℕ)
    (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i) * Matrix.diagonal
        (Function.update 1 γ (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p))) *
        matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [matrixDetDef_52, h, mul_comm]
    · simp [matrixDetDef_52, Pi.single_apply, hl, h]
  · simp [matrixDetDef_52, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem witt_subspace_eq_lem_1112 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (matrixDetDef_52 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittSubspaceNs46 p) =
        matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDetDef_52, Pi.single_apply]
  · simp [matrixDetDef_52, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem sum_zmod_eq_lem_42 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → towerBound → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((matrixDetDef_52 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [matrixDetDef_52, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixDetDef_52, Matrix.one_apply, hk]

theorem witt_subspace_eq_of_zmod_lem_6 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {E : σ → towerBound → ZMod q}
    (hE : MatrixLinearNs1134 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    MatrixLinearNs1134 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k =>
      E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (MatrixLinearNs370.convex_measure_eq_lem_4216 f)

end WittSubspaceNs242

open WittSubspaceNs242 MatrixLinearNs1256 in
theorem witt_teichmuller_eq_lem_48 : WittSubspaceNs242 := by
  intro lim h_step_hyp_16080 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t coeff_ne_zero_of_val_lem hE h_step_hyp_24042
  show ξ E (matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : WittSubspaceNs46 p, IsFrame (matrixDetDef_52 α γ c) := fun c =>
    WittSubspaceNs986.witt_subspace_prop_of_matrix_det_lem _ (by rw [det_eq_lem_156 coeff_ne_zero_of_val_lem]; exact isUnit_one)
  have hU := witt_subspace_eq_of_zmod_lem_6 hE coeff_ne_zero_of_val_lem ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := sum_zmod_eq_lem_42 (p := p) coeff_ne_zero_of_val_lem i E
  have int : ξ E (matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → towerBound → ZMod (p ^ n) => MatrixLinearNs1134 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (matrixDetDef_52 α γ ((p : ℤ) ^ i)) 1 a hE hU'
        (WittSubspaceNs986.witt_subspace_prop_of_matrix_det_lem 1 (by simp))
    have e : 1 * (matrixDetDef_52 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittSubspaceNs46 p) =
        matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i) := by
      rw [Matrix.one_mul, witt_subspace_eq_lem_1112]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans
          (hR.wittSubspaceDef_454 E a α γ i 1 coeff_ne_zero_of_val_lem hE h_step_hyp_24042)
  by_cases ht : t = 0
  · subst ht
    have e : matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, witt_teichmuller_matrix_ne_lem]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := Units.mk0 t ht
  have core_arithmetic_eq_lem_19620 : WittVector.teichmuller p t = WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p) := rfl
  have diag : ∀ E' : σ → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p))))
          a = ζ E' a := by
    intro E' h_exp_le_hyp_114
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a
        (Function.update (1 : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) γ u) h_exp_le_hyp_114
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) γ u k : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
            MatrixLinearNs370.AlgClosureLoc6 p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := h_step_hyp_16080 lim p W n ζ ξ κ hn hp hex hR hT _ a
      (WittSubspaceNs204.witt_teichmuller_matrix_prop_lem_2 γ u) diag E _ hE
    (frame ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p))) *
      matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p)) =
      wittTeichmullerMatrixDef_2 γ u (matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i)) := by
    rw [← witt_teichmuller_matrix_eq_lem_6 coeff_ne_zero_of_val_lem i u, WittSubspaceNs204.witt_teichmuller_matrix_eq_lem_2]
  obtain ⟨N, keep, tor⟩ := hR.convexMeasureDef_208 E γ hE
  have h := tor (matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [core_arithmetic_eq_lem_19620]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| WittSubspaceNs888.witt_subspace_eq_lem_2438
      lim N (keep a) _ h

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville Arithmetic2.AllDegreesForm

namespace WittSubspaceNs530

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_zero_of_coeff_lem_4 {x : WittSubspaceNs46 p} (hx : x.coeff 0 = 0) : (p : WittSubspaceNs46 p) ∣ x := by
  have det_exists_lem_30 : x ∈ RingHom.ker (WittVector.constantCoeff : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at det_exists_lem_30

def wittCoeffDef_18 {u : WittSubspaceNs46 p} (hu : IsUnit u) : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ :=
  (hu.map (WittVector.constantCoeff : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p)).unit

theorem witt_coeff_eq_lem_108 {u : WittSubspaceNs46 p} (hu : IsUnit u) : (wittCoeffDef_18 hu : MatrixLinearNs370.AlgClosureLoc6 p) =
    u.coeff 0 := by
  simp [wittCoeffDef_18, WittVector.constantCoeff_apply]

def wittTeichmullerDef_4 {u : WittSubspaceNs46 p} (hu : IsUnit u) : WittSubspaceNs46 p :=
  WittVector.teichmuller p (((wittCoeffDef_18 hu)⁻¹ : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) : MatrixLinearNs370.AlgClosureLoc6 p) * u

theorem witt_teichmuller_eq_lem_36 {u : WittSubspaceNs46 p} (hu : IsUnit u) :
    WittVector.teichmuller p (wittCoeffDef_18 hu : MatrixLinearNs370.AlgClosureLoc6 p) * wittTeichmullerDef_4 hu = u := by
  rw [wittTeichmullerDef_4, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem witt_teichmuller_coeff_dvd_lem {u : WittSubspaceNs46 p} (hu : IsUnit u) : (wittTeichmullerDef_4 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, wittTeichmullerDef_4, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← witt_coeff_eq_lem_108 hu,
        Units.inv_mul]

theorem witt_dvd_lem {u : WittSubspaceNs46 p} (hu : IsUnit u) : (p : WittSubspaceNs46 p) ∣ wittTeichmullerDef_4 hu - 1 := by
  apply witt_subspace_eq_zero_of_coeff_lem_4
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      witt_teichmuller_coeff_dvd_lem, sub_self]

theorem witt_teichmuller_matrix_eq_lem_4 {u : WittSubspaceNs46 p} (hu : IsUnit u) : IsUnit (wittTeichmullerDef_4 hu) :=
  ((wittCoeffDef_18 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem matrix_prop_of_coeff_lem {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → WittSubspaceNs46 p}
    (core_arithmetic_eq_lem_15176 : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w) :
             IsFrame (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul,
        WittVector.constantCoeff_apply, core_arithmetic_eq_lem_15176, one_mul,
      WittVector.constantCoeff_apply]
  unfold IsFrame
  rw [hrows]
  exact hw

end WittSubspaceNs530

open WittSubspaceNs530 in
theorem witt_subspace_eq_lem_1808 : WittSubspaceNs530 := by
  intro h_ne_zero_hyp_354 h_step_hyp_24002 h_step_hyp_13604 h_step_hyp_19804 p _ _ W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT A σ _ _ _ Z w a u IsConvexMeasureExistsPred82 hw hu
  classical
  set t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := fun α => wittCoeffDef_18 (hu α)
  set v : σ → WittSubspaceNs46 p := fun α => wittTeichmullerDef_4 (hu α)
  have h_eq_hyp_8270 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p)) *
          (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc,
        witt_teichmuller_eq_lem_36]
  have h_step_hyp_57910 : IsUnit (Matrix.diagonal fun α =>
      WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have h_step_hyp_44282 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => witt_teichmuller_matrix_eq_lem_4 (hu α)
  rw [h_eq_hyp_8270, h_step_hyp_24002 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT _ a h_step_hyp_57910
      (fun E hE => h_step_hyp_13604 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT E a t hE) Z _ IsConvexMeasureExistsPred82
      (matrix_prop_of_coeff_lem (fun α => witt_teichmuller_coeff_dvd_lem (hu α)) hw),
    h_step_hyp_24002 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT _ a h_step_hyp_44282
      (fun E hE => h_step_hyp_19804 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT E a v hE fun α =>
          witt_dvd_lem (hu α)) Z w IsConvexMeasureExistsPred82 hw]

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

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

def matrixDef_414 {A : Type} (r : A → WittSubspaceNs46 p) : Matrix Unit A (WittSubspaceNs46 p) := Matrix.of fun _ => r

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

def CoreArithmeticNs260 : Prop := IsPrimePrimeNePred fun ζ ξ κ => MatrixSumZmodStruct8 ζ ξ κ → ∀ l, MatrixSumZmodStruct6 ξ l →
    MatrixSumZmodStruct2 ξ l

def WittSubspaceNs866 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ κ => MatrixSumZmodStruct8 ζ ξ κ →
  ∀ κ₁ l, ZmodZmodStruct ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → towerBound → ZMod (p ^ n)) (V : B → towerBound → ZMod (p ^ n)),
    MatrixLinearNs1134 (fun ω α => Sum.elim Z V α ω) → MatrixLinearNs1134 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, IsZmodPropPred24 ζ ξ (Sum.elim Z V) (.inr b) N ∧
        IsZmodPropPred24 ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : MatrixLinearNs370.AlgClosureLoc6 p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (matrixDef_822 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (matrixDef_822 b k c t) (Pi.single ((), j) 1)) ≤
            4 * l * √(MatrixLinearNs370.H fun ω => Z k ω - Z' k ω)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville.Heights Arithmetic2.AllDegreesForm

def WittSubspaceWittNs2 : Prop := CoreArithmeticNs2248 → IsWittTeichmullerPrimeExistsPred2 → WittSubspaceFramesNs → WittSubspaceNs866 →
  IsPrimePrimeNePred fun ζ ξ κ => MatrixSumZmodStruct8 ζ ξ κ → ∀ κ₁ l, ZmodZmodStruct ζ κ κ₁ l → MatrixSumZmodStruct6 ξ l

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_1418 (digits : IsWittTeichmullerPrimeExistsPred2) (artin_galois_eq_lem_4804 : WittSubspaceFramesNs) (leaf : WittSubspaceNs866)
    (matrixDef_414 : WittSubspaceWittNs2) (reduce : CoreArithmeticNs260) : IsWittSubspaceEqPred32 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (matrixDef_414 lim digits artin_galois_eq_lem_4804 leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace CoreArithmeticNs260

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
  {ξ : MatrixZmodStruct10 W n} {κ : ℝ}

theorem sum_le_of_matrix_zmod_lem (rule : MatrixSumZmodStruct8 ζ ξ κ) {l : ℝ≥0} (one : MatrixSumZmodStruct6 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → towerBound → ZMod (p ^ n))
        (w : Matrix σ A (WittSubspaceNs46 p))
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (hZ' : MatrixLinearNs1134 fun ω α => Z' α ω) (hw : IsFrame w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have IsAbsEventuallyPred18 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have coeff_ne_zero_of_val_lem : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne coeff_ne_zero_of_val_lem 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) =
        (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : IsFrame (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ IsConvexMeasureExistsPred82 hw IsAbsEventuallyPred18, rule.sub Z' w i _ hZ' hw IsAbsEventuallyPred18, restrict]
  exact one Z Z' _ x.2 IsConvexMeasureExistsPred82 hZ' frame

theorem abelian_heights_eq_zero_lem_126 (rule : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (hY : MatrixLinearNs1134 fun ω α => Y α ω)
    (hw : IsFrame w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem integral_le_lem (rule : MatrixSumZmodStruct8 ζ ξ κ) {l : ℝ≥0} (one : MatrixSumZmodStruct6 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p))
        (a : σ × Fin n → ℝ≥0)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (hZ' : MatrixLinearNs1134 fun ω α => Z' α ω) (hw : IsFrame w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, abelian_heights_eq_zero_lem_126 rule Z w IsConvexMeasureExistsPred82 hw, abelian_heights_eq_zero_lem_126 rule Z' w hZ' hw, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ IsConvexMeasureExistsPred82 hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ IsConvexMeasureExistsPred82 hw,
          rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
          a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (sum_le_of_matrix_zmod_lem rule one Z Z' w IsConvexMeasureExistsPred82 hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end CoreArithmeticNs260

theorem core_arithmetic_eq_lem_658 : CoreArithmeticNs260 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a IsConvexMeasureExistsPred82 hZ' hw
  exact CoreArithmeticNs260.integral_le_lem rule one Z Z' w a IsConvexMeasureExistsPred82 hZ' hw

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2

end

end
