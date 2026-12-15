module
public import Proofs.CoreArithmetic.CompleteVarietiesLinearRecurrence166
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties

def CoreArithmeticNs2792 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s) (K A : V.SchemesCurvesNs8)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.PolynomialRingsNs10 g →
    K.IsSchemesCurvesIffPred46 (φ • SchemesCurvesPointsNs.finrankSubmoduleMatrixDef 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.MvpolyPolyStruct58 g K i (κ i)) →
    A.IsCoreArithmeticNeZeroPred6 m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.MvpolyPolyStruct58 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g j (finrank ℚ F)) (P.value_2 ∘ 𝒜.τ) ∨
    ∀ (c : Place F → Fin (q + 1)) (T : Finset (Place F)) (D : T → V.SchemesCurvesNs8) (h : T → V.K),
      (∀ w, 𝒜.IsCoprimeLePred18 P w (c w)) → (∀ w, (D w).IsClosedExistsPred2 ∧ 𝒜.MvpolyPolyStruct58 g (D w) (c w) (h w)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.value_2 (h w))) - w.1.logNorm) ≤
        1 / (j + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (a (c w))))) +
          err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

theorem CoreArithmeticNs2792.core_arithmetic_eq_lem_10550 {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h : CoreArithmeticNs2792 e err) :
    IsCoreArithmeticLePred134 (fun g => e g g) fun g => err g g := fun g => h g g

def threeFold (b j : ℕ) : ℕ := AbcStatement.tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))

def IsCoreArithmeticEqPred600 : Prop := CoreArithmeticNs2792 (fun g j d => threeFold (g + d) j) fun g j d L => L + threeFold (g + d) j

end Arithmetic2.V.SharpForm
