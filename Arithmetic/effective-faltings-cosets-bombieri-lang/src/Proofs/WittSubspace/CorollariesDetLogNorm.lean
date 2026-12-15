module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

@[expose] public section

namespace Corollaries

open Filter Topology

def IsDetLogNormExistsPred : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((matrixDef_144 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(wittSubspaceDef_58 A B)^[m] (v b)‖ +
          3 * j * C * logAbsDef A B)

def IsWittSubspaceEqPred834 : Prop := IsMvpolyPolyLogExistsPred22 → IsCoprimeNeZeroPred2 → IsDetLogNormExistsPred

def IsPadicValDetPrimeNeZeroPred : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ p : ℕ, p.Prime →
    ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ), j ≤ m → (∀ b, IsCoprime (v b 0) (v b 1)) →
      (matrixDef_144 A B j v).det ≠ 0 →
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m *
            (padicValNat p (Int.gcd ((wittSubspaceDef_58 A B)^[m] (v b) 0) ((wittSubspaceDef_58 A B)^[m] (v b) 1)) : ℝ) -
          3 * j * (padicValInt p (4 * wittSubspaceDef_222 A B) : ℝ)) ≤
          (padicValInt p (matrixDef_144 A B j v).det : ℝ)

def IsWittSubspaceEqPred1392 : Prop := IsCoprimeNeZeroPred2 → IsPadicValDetPrimeNeZeroPred

def IsWittSubspaceEqPred618 : Prop :=
  IsTendstoNeZeroPred → IsWittSubspaceExistsPred218 → IsCoprimeNeZeroPred2 → IsDetLogNormExistsPred → IsPadicValDetPrimeNeZeroPred → IsDetNeZeroPred10 →
    IsDetPrimeNeZeroPred → IsPrimeCoprimeExistsPred10 → IsLogPrimeInjExistsPred

def IsWittSubspaceEqPred1144 : Prop :=
  IsTendstoNeZeroPred → IsWittSubspaceExistsPred218 → IsCoprimeNeZeroPred2 → IsMvpolyPolyLogExistsPred22 → IsAbsExistsPred128

theorem witt_subspace_prop_lem_200 (hU : IsWittSubspaceEqPred834) (hL : IsWittSubspaceEqPred1392)
    (hP : IsWittSubspaceEqPred618) : IsWittSubspaceEqPred208 :=
  fun hC hF h_step_hyp_40530 hA h_step_hyp_28710 hDiv hN ↦ hP hC hF h_step_hyp_40530 (hU hA h_step_hyp_40530) (hL h_step_hyp_40530) h_step_hyp_28710 hDiv hN

end Corollaries
