module
public import Proofs.ZetaLSeries.CorollariesCoeffAbsNe
public import Proofs.CoreArithmetic.CorollariesAbsLe1798

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open scoped Classical in
def IsLinIndepNormLePred2 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → ∀ m : ℕ, 5 ≤ m →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), IsAbelianHeightsPropPred32 W L f → IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G →
      IsAbelianHeightsExistsPred116 f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (abelianHeightsDef_252 (K 49) : ℝ) ^ 2 * (4 / 3) ^ (k * k) *
            (2 / coreArithmeticDef_2072 (K 49)) ^ k * B *
            sizeRoot (1 / ((m : ℝ) + 1)) (K m) (abelianHeightsDef_422 W) *
            IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            matrixLinearDef_1100 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / coreArithmeticDef_2072 (K 49)) ^ (k - 1) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

def IsMatrixLinearEqPred1412 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    IsLogCardAbsNeZeroPred (coreArithmeticDef_2072 (K 49) / 2) (abelianHeightsDef_252 (K 49))

theorem matrix_linear_prop_lem_364 (h_step_hyp_54644 : IsCardNeZeroPred20) (h_step_hyp_40504 : IsAbelianHeightsEqPred524)
    (h_step_hyp_54988 : IsAbelianHeightsEqPred28) (hInt : IsAbelianHeightsEqPred164) (h_eq_hyp_1224 : IsAbelianHeightsLePred30) :
    IsLinIndepNormLePred2 := by
  intro K hK m hm W L M f G r k B hD hG hB P hP
  have hS := core_arithmetic_le_lem_1620 hInt h_eq_hyp_1224 hK
  obtain ⟨hc, hL⟩ := h_step_hyp_40504 _ hS
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have prop_fld_734 : 1 / ((m : ℝ) + 1) < 1 / 5 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  exact h_step_hyp_54644 _ _ _ _ (by positivity) prop_fld_734 (abs_le_lem_1798 (hK m)) (hK m) hc hL (h_step_hyp_54988 _ hS)
    W L M f G r k B hD hG hB P hP

theorem matrix_linear_prop_lem_1476 (h_step_hyp_29500 : IsCardNeZeroPred16) (h_step_hyp_40504 : IsAbelianHeightsEqPred524)
    (h_step_hyp_54988 : IsAbelianHeightsEqPred28) (hInt : IsAbelianHeightsEqPred164) (h_eq_hyp_1224 : IsAbelianHeightsLePred30) :
    IsMatrixLinearEqPred1412 := by
  intro K hK
  have hS := core_arithmetic_le_lem_1620 hInt h_eq_hyp_1224 hK
  obtain ⟨hc, hL⟩ := h_step_hyp_40504 _ hS
  exact h_step_hyp_29500 _ _ hc hL (h_step_hyp_54988 _ hS)

end Corollaries
