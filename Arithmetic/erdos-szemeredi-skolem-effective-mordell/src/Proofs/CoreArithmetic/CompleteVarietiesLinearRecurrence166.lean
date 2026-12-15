module
public import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticStruct320
public import Proofs.CoreArithmetic.MatrixLinearNs768CoreArithmeticStruct370

@[expose] public section

namespace Arithmetic2.CompleteVarieties
def linearRecurrenceDef_166 : ℕ → ℕ := V.EffectiveForm.jump^[2] V.MatrixLinearNs768.coreArithmeticDef_2614
def coreArithmeticDef_2840 : ℕ → ℕ := V.EffectiveForm.jump^[2] V.MatrixLinearNs768.coreArithmeticDef_2840
def factorial_2 (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end Arithmetic2.CompleteVarieties

noncomputable section
namespace Arithmetic2.CompleteVarieties
open NumberField Module Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

namespace SchemesCurvesPointsNs
variable {k : Type} [Field k] [NumberField k] (V : SchemesCurvesPointsNs k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure MatrixLinearNs52 (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  mvpolyPolyDef_1202 : ∀ i, MvpolyPolyIdealStruct80 (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  schemes_curves_ne_zero_lem_170 : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def MatrixLinearNs52.τ (𝒜 : V.MatrixLinearNs52 q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def MatrixLinearNs52.PolynomialRingsNs10 (𝒜 : V.MatrixLinearNs52 q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, AlgOfSize g 𝒜.τ (𝒜.t i j)

def MatrixLinearNs52.MvpolyPolyStruct58 (𝒜 : V.MatrixLinearNs52 q s) (g : ℕ) (D : V.SchemesCurvesNs8) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.IsSchemesCurvesMemPred18 (𝒜.U i) f ∧ AlgOfSize g 𝒜.τ f

def MatrixLinearNs52.IsCoprimeLePred18 (𝒜 : V.MatrixLinearNs52 q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.value_2 (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.value_2 (𝒜.t i j)) ≤ B

def SchemesCurvesNs8.IsCoreArithmeticNeZeroPred6 (A : V.SchemesCurvesNs8) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.AbelianHeightsNs520 m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end SchemesCurvesPointsNs

def IsCoreArithmeticLePred134 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s) (K A : V.SchemesCurvesNs8)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.PolynomialRingsNs10 g →
    K.IsSchemesCurvesIffPred46 (φ • SchemesCurvesPointsNs.finrankSubmoduleMatrixDef 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.MvpolyPolyStruct58 g K i (κ i)) →
    A.IsCoreArithmeticNeZeroPred6 m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.MvpolyPolyStruct58 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g (finrank ℚ F)) (P.value_2 ∘ 𝒜.τ) ∨
    ∀ (c : Place F → Fin (q + 1)) (T : Finset (Place F)) (D : T → V.SchemesCurvesNs8) (h : T → V.K),
      (∀ w, 𝒜.IsCoprimeLePred18 P w (c w)) → (∀ w, (D w).IsClosedExistsPred2 ∧ 𝒜.MvpolyPolyStruct58 g (D w) (c w) (h w)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.value_2 (h w))) - w.1.logNorm) ≤
        1 / (g + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def IsCoreArithmeticEqPred1300 : Prop := IsCoreArithmeticLePred134 (wittSubspaceDef_390 G) fun g d L => L + G (g + d)
def IsCoreArithmeticEqPred2884 : Prop := IsCoreArithmeticLePred134 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def IsCoreArithmeticLePred46 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s), 𝒜.PolynomialRingsNs10 g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (G g) (P.value_2 ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.IsCoprimeLePred18 P w i → ∀ j, w.norm (P.value_2 (𝒜.t i j)) ≤ w.bound (factorial_2 (G g))

def ExplicitInequalities : Prop := (Computable linearRecurrenceDef_166 ∧ IsCoreArithmeticEqPred1300 linearRecurrenceDef_166) ∧
  Computable coreArithmeticDef_2840 ∧ IsCoreArithmeticEqPred2884 coreArithmeticDef_2840 ∧ IsCoreArithmeticLePred46 coreArithmeticDef_2840

end Arithmetic2.CompleteVarieties
