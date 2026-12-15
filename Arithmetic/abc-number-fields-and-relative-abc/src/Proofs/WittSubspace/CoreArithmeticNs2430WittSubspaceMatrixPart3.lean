import Proofs.CoreArithmetic.CoreArithmeticNs2430CombinatoricsGraphNs272Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmeticNs2942Part2
import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs594

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_of_matrix_inj_lem_6 {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittSubspaceNs46 p) {M : Matrix σ A (WittSubspaceNs46 p)}
    (hM : IsFrame M) :
    IsFrame (matrixMatrixDef_234 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → MatrixLinearNs370.AlgClosureLoc6 p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixMatrixDef_234, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def matrixMatrixDef_78 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittSubspaceNs46 p)
    (w : Matrix σ A (WittSubspaceNs46 p))
    (S : Finset B) : Matrix σ A (WittSubspaceNs46 p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem witt_subspace_eq_of_matrix_lem_10 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittSubspaceNs46 p)
    (w : Matrix σ A (WittSubspaceNs46 p))
    (S : Finset B) : matrixMatrixDef_78 top bot t w S =
        matrixMatrixDef_234 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrixMatrixDef_78, matrixMatrixDef_234]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem witt_subspace_prop_of_matrix_inj_lem_2 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittSubspaceNs46 p) {w : Matrix σ A (WittSubspaceNs46 p)}
    (hw : IsFrame w)
    (S : Finset B) : IsFrame (matrixMatrixDef_78 top bot t w S) := by
  rw [witt_subspace_eq_of_matrix_lem_10]
  refine witt_subspace_prop_of_matrix_inj_lem_6 ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) =
      Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem witt_subspace_eq_of_matrix_inj_lem_2 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittSubspaceNs46 p) (w : Matrix σ A (WittSubspaceNs46 p))
    {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrixMatrixDef_78 top bot t w (insert β S) =
      (matrixMatrixDef_78 top bot t w S).updateRow (top β)
        (matrixMatrixDef_78 top bot t w S (top β) + ((p : WittSubspaceNs46 p) ^ 0 * t) • matrixMatrixDef_78 top bot t w S
            (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrixMatrixDef_78, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem witt_subspace_prop_of_matrix_inj_lem [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ξ : MatrixZmodStruct10 W n}
    {κ : ℝ} {ζ : SchemesCurvesNs758 W n} (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p))
        (top bot : B → σ) (t : WittSubspaceNs46 p)
    (b : σ × Fin n → ℝ≥0) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (matrixMatrixDef_234 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrixMatrixDef_78 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrixMatrixDef_78]
    | insert β S hβ ih =>
      have coeff_ne_zero_of_val_lem : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [witt_subspace_eq_of_matrix_inj_lem_2 hinj t w hβ, hR.wittSubspaceDef_454 Z _ b (top β) (bot β) 0 t coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82
          (witt_subspace_prop_of_matrix_inj_lem_2 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrixMatrixDef_234 top bot t w = matrixMatrixDef_78 top bot t w Finset.univ := by
    ext α l
    simp only [matrixMatrixDef_234, matrixMatrixDef_78]
  rw [hu]
  exact key _

end WittSubspaceNs594

theorem witt_subspace_eq_lem_2260 : WittSubspaceNs594 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b IsConvexMeasureExistsPred82 hw hinj hb
  have h_coeff_eq_hyp_48 : ∀ t, ξ Z (matrixMatrixDef_234 top bot t w) b = ξ Z w b := fun t =>
    WittSubspaceNs594.witt_subspace_prop_of_matrix_inj_lem hR Z w top bot t b IsConvexMeasureExistsPred82 hw hinj hb
  have hm : sumDef_164 κ top bot b = 0 := by
    unfold sumDef_164
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨MatrixLinearNs370.MatrixLinearNs1664.convex_measure_ne_lem_100 _, ?_, ?_, ?_⟩
  · rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, h_coeff_eq_hyp_48]
  · exact Eventually.of_forall fun t => by rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, h_coeff_eq_hyp_48]
  · simp only [h_coeff_eq_hyp_48, hm, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_108, ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_86, ENNReal.toReal_zero, sub_zero,
        le_refl]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs2942

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem core_arithmetic_eq_lem_11992 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ)
    (a b : σ × Fin n → ℝ≥0) :
    sumDef_164 κ top bot (a + b) = sumDef_164 κ top bot a + sumDef_164 κ top bot b := by
  unfold sumDef_164
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Heights.mass_2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem core_arithmetic_eq_lem_10506 {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ξ : MatrixZmodStruct10 W n} {κ : ℝ} {ζ : SchemesCurvesNs758 W n}
    (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → towerBound → ZMod (p ^ n)} {w : Matrix σ A (WittSubspaceNs46 p)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω))
    (hw : IsFrame w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w (b₁ + b₂)) = tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b₁) + tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ IsConvexMeasureExistsPred82 hw, hR.gram Z w a _ IsConvexMeasureExistsPred82 hw, hR.gram Z w a _ IsConvexMeasureExistsPred82 hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem integral_eq_lem_164 {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ξ : MatrixZmodStruct10 W n} {κ : ℝ} {ζ : SchemesCurvesNs758 W n}
    (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
        [Fintype B]
    {Z : A → towerBound → ZMod (p ^ n)} {w : Matrix σ A (WittSubspaceNs46 p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ}
    {s : WittSubspaceNs46 p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : MatrixZmodStruct2 ξ κ Z w top bot N s a b₁ c₁) (h₂ : MatrixZmodStruct2 ξ κ Z w top bot N s a b₂ c₂) :
    tensorLiouvilleDef_126 c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * Heights.matrixMatrixDef_4 σ n κ x y * b₂ y := by
  have hlim := (ConvexMeasureNs2026.ConvexMeasureNs1422.tendsto_eq_lem_522 c₁ c₂).comp
    (OnePoint.coe_injective (X := MatrixLinearNs370.AlgClosureLoc6 p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.generic, h₂.generic] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ IsConvexMeasureExistsPred82 (WittSubspaceNs594.witt_subspace_prop_of_matrix_inj_lem_6 hinj _ hw)).symm

end CoreArithmeticNs2942

theorem core_arithmetic_eq_lem_21746 : CoreArithmeticNs2942 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ IsConvexMeasureExistsPred82 hw hinj hN h₁ h₂
  have hfr : ∀ x, IsFrame (matrixMatrixDef_234 top bot x w) :=
      fun x => WittSubspaceNs594.witt_subspace_prop_of_matrix_inj_lem_6 hinj x hw
  have hip := CoreArithmeticNs2942.integral_eq_lem_164 hR IsConvexMeasureExistsPred82 hw hinj h₁ h₂
  have prod_prop_lem : ∀ t x, c₁.convex_measure_eq_lem_120 t = ξ Z (matrixMatrixDef_234 top bot x w) b₁ → c₂.convex_measure_eq_lem_120 t =
      ξ Z (matrixMatrixDef_234 top bot x w) b₂ →
      (c₁ ⊞₂ c₂).convex_measure_eq_lem_120 t = ξ Z (matrixMatrixDef_234 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4980 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ IsConvexMeasureExistsPred82 (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ IsConvexMeasureExistsPred82 (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, prod_prop_lem _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.generic, h₂.generic] with t e₁ e₂ using prod_prop_lem _ _ e₁ e₂
  · have matrix_linear_exists_lem_288 : Function.Injective fun v => zmodZmodDef_250 (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M,
        ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs (Finset.univ.map ⟨_, matrix_linear_exists_lem_288⟩)
          (Function.extend (fun v => zmodZmodDef_250 (N v : ZMod p))
            (fun v => ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) fun _ => 0) c =
        ∑ v, c.convex_measure_le_lem_46 (zmodZmodDef_250 (N v : ZMod p)) (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) - c.matrix_linear_le_lem_12 := by
      intro c
      rw [ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_map]
      refine congrArg (· - c.matrix_linear_le_lem_12) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 _ y c) (matrix_linear_exists_lem_288.extend_apply _ (fun _ => 0) v)
    have hsup := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_2942 (Finset.univ.map ⟨_, matrix_linear_exists_lem_288⟩)
      (Function.extend (fun v => zmodZmodDef_250 (N v : ZMod p))
        (fun v => ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [CoreArithmeticNs2942.core_arithmetic_eq_lem_11992, Finset.sum_congr rfl fun v _ =>
        CoreArithmeticNs2942.core_arithmetic_eq_lem_10506 hR IsConvexMeasureExistsPred82 (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def matrixDef_204 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def matrixMatrixDef_24 {A : Type} (t : WittSubspaceNs46 p) (w : Matrix Bool A (WittSubspaceNs46 p)) : Matrix Bool A (WittSubspaceNs46 p) :=
  matrixMatrixDef_234 (fun _ : Unit => false) (fun _ => true) t w

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

def WittSubspaceNs796 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n)
      (ξ : MatrixZmodStruct10 W n) (κ : ℝ),
    MatrixSumZmodStruct8 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix Bool A (WittSubspaceNs46 p)) (j : Fin n) (N N' s : WittSubspaceNs46 p), MatrixLinearNs1134 (fun ω α => Z α ω) →
          IsFrame w →
      IsUnit (N - N') →
      ξ Z (matrixMatrixDef_24 N w) (wittSubspaceDef_758 j) ⊞₂ ξ Z (matrixMatrixDef_24 N' w) (wittSubspaceDef_758 j) =
          ξ Z (matrixMatrixDef_24 s w) (matrixDef_204 j)

def CoreArithmeticNs1024 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n)
      (ξ : MatrixZmodStruct10 W n) (κ : ℝ),
    MatrixSumZmodStruct8 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix Bool A (WittSubspaceNs46 p)) (j : Fin n), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
      norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      tensorLiouvilleDef_126 (ξ Z w (wittSubspaceDef_758 j)) (ξ Z w (matrixDef_204 j)) = 2 * norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) ^ 2 - κ ∧
      tensorLiouvilleDef_126 (ξ Z w (matrixDef_204 j)) (ξ Z w (matrixDef_204 j)) + 4 * norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) ^ 2 -
        4 * tensorLiouvilleDef_126 (ξ Z w (wittSubspaceDef_758 j)) (ξ Z w (matrixDef_204 j)) = 2 * κ

def CoreArithmeticNs610 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * norm_integral_eq_of_measurable_lem z ^ 2 - κ ≤ tensorLiouvilleDef_126 h z → dist h V ≤ c * norm_integral_eq_of_measurable_lem z → tensorLiouvilleDef_126 z V = 2 * norm_integral_eq_of_measurable_lem z ^ 2 - κ →
    tensorLiouvilleDef_126 V V + 4 * norm_integral_eq_of_measurable_lem z ^ 2 - 4 * tensorLiouvilleDef_126 z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def WittSubspaceNs176 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n)
      (ξ : MatrixZmodStruct10 W n) (κ : ℝ),
    MatrixSumZmodStruct8 ζ ξ κ → IsMatrixInjZmodEqPred ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix Bool A (WittSubspaceNs46 p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0)
      (s : WittSubspaceNs46 p),
      MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : WittSubspaceNs46 p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * norm_integral_eq_of_measurable_lem (ξ Z (matrixMatrixDef_24 s w) (wittSubspaceDef_758 j)) ^ 2 - κ ≤
        tensorLiouvilleDef_126 (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p))
                 (fun v => c v • ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j))
          (coeffDef_52 s)) (ξ Z (matrixMatrixDef_24 s w) (wittSubspaceDef_758 j))

def IsPrimeInjSumLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (k : ℕ) (N : Fin (k + 2) → ℤ)
      (u : Fin (k + 2) → W.M.F)
    (s : WittSubspaceNs46 p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k,
        norm_integral_eq_of_measurable_lem (u v.succ.succ)

def WittSubspaceNs656 : Prop := WittSubspaceNs796 → CoreArithmeticNs1024 → CoreArithmeticNs610 → WittSubspaceNs176 → IsPrimeInjSumLePred →
    IsWittSubspaceEqPred612

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs1024

variable {n : ℕ}

def sumDef_54 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 Bool n κ x y * b y

def coreArithmeticDef_712 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem core_arithmetic_eq_lem_23166 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    sumDef_54 κ (a + a') b = sumDef_54 κ a b + sumDef_54 κ a' b := by
  simp only [sumDef_54, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem core_arithmetic_eq_lem_11342 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    sumDef_54 κ a (b + b') = sumDef_54 κ a b + sumDef_54 κ a b' := by
  simp only [sumDef_54, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem core_arithmetic_eq_lem_17416 (κ : ℝ) (q r : Bool × Fin n) :
    sumDef_54 κ (coreArithmeticDef_712 q) (coreArithmeticDef_712 r) = matrixMatrixDef_4 Bool n κ q r := by
  simp only [sumDef_54, coreArithmeticDef_712, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem core_arithmetic_lt_lem_650 (h : 0 < n) : wittSubspaceDef_758 (⟨0, h⟩ : Fin n) =
    coreArithmeticDef_712 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [wittSubspaceDef_758, coreArithmeticDef_712, Fin.ext_iff]

theorem core_arithmetic_eq_lem_21320 {k : ℕ} (h : k + 1 < n) :
    wittSubspaceDef_758 (⟨k + 1, h⟩ : Fin n) = coreArithmeticDef_712 (false, ⟨k + 1, h⟩) + coreArithmeticDef_712
        (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [wittSubspaceDef_758, coreArithmeticDef_712, Fin.ext_iff]

theorem core_arithmetic_eq_lem_3108 (h : 0 < n) :
    matrixDef_204 (⟨0, h⟩ : Fin n) = coreArithmeticDef_712 (false, ⟨0, h⟩) + coreArithmeticDef_712 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [matrixDef_204, coreArithmeticDef_712, Fin.ext_iff]

theorem core_arithmetic_eq_lem_20264 {k : ℕ} (h : k + 1 < n) :
    matrixDef_204 (⟨k + 1, h⟩ : Fin n) = (coreArithmeticDef_712 (false, ⟨k + 1, h⟩) + coreArithmeticDef_712
        (true, ⟨k + 1, h⟩)) +
      (coreArithmeticDef_712 (false, ⟨k, by omega⟩) + coreArithmeticDef_712 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [matrixDef_204, coreArithmeticDef_712, Fin.ext_iff]

end CoreArithmeticNs1024

open CoreArithmeticNs1024 in
theorem core_arithmetic_eq_lem_4684 : CoreArithmeticNs1024 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j IsConvexMeasureExistsPred82 hw
  have key : ∀ a b, tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b) = sumDef_54 κ a b := fun a b => hξ.gram Z w a b IsConvexMeasureExistsPred82 hw
  rw [← convex_measure_eq_zero_lem_266, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [core_arithmetic_lt_lem_650 hj, core_arithmetic_eq_lem_3108 hj]
    simp only [core_arithmetic_eq_lem_23166, core_arithmetic_eq_lem_11342, core_arithmetic_eq_lem_17416]
    simp [matrixMatrixDef_4]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [core_arithmetic_eq_lem_21320 hj, core_arithmetic_eq_lem_20264 hj]
    simp only [core_arithmetic_eq_lem_23166, core_arithmetic_eq_lem_11342, core_arithmetic_eq_lem_17416]
    simp [matrixMatrixDef_4]
    exact ⟨by ring, by ring, by ring⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville CoreArithmeticNs3666

namespace CoreArithmeticNs610

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem witt_subspace_le_lem_302 {h z V : X} {c : ℝ≥0} {κ : ℝ} (h_step_hyp_52662 : (c + 2) * norm_integral_eq_of_measurable_lem z ^ 2 - κ ≤ tensorLiouvilleDef_126 h z)
    (h_le_hyp_3440 : dist h V ≤ c * norm_integral_eq_of_measurable_lem z) (hzV : tensorLiouvilleDef_126 z V = 2 * norm_integral_eq_of_measurable_lem z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := convex_measure_le_lem_3684 h (c • z) V
  rw [convex_measure_eq_lem_5064] at hy
  have hn := convex_measure_le_lem_3988 (c • z) V
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_1146] at hn
  have hsq : dist h V ^ 2 ≤ (c * norm_integral_eq_of_measurable_lem z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h_le_hyp_3440 2
  rw [abs_le_lem_16] at hsq
  have hd := abs_le_lem_16 h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem witt_subspace_eq_lem_3156 {z V : X} {κ : ℝ} (h_exp_le_hyp_62 : tensorLiouvilleDef_126 V V + 4 * norm_integral_eq_of_measurable_lem z ^ 2 - 4 * tensorLiouvilleDef_126 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := abs_le_lem_16 V ((2 : ℝ≥0) • z)
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_exp_le_hyp_62]
  ring_nf

theorem witt_subspace_le_lem_46 (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤
    dist V ((2 : ℝ≥0) • z) := by
  rw [← convex_measure_mem_lem_142 c 2 z]
  simpa using convex_measure_eq_lem_7224 (c • z) V (c • z) ((2 : ℝ≥0) • z)

end CoreArithmeticNs610

theorem core_arithmetic_le_lem_2648 : CoreArithmeticNs610 := by
  intro p _ _ W h z V c κ h_step_hyp_52662 h_le_hyp_3440 hzV h_exp_le_hyp_62
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (CoreArithmeticNs610.witt_subspace_le_lem_302 h_step_hyp_52662 h_le_hyp_3440 hzV) (CoreArithmeticNs610.witt_subspace_le_lem_46 z V c)
    _ = √(2 * κ) := by rw [zero_add, CoreArithmeticNs610.witt_subspace_eq_lem_3156 h_exp_le_hyp_62]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end
