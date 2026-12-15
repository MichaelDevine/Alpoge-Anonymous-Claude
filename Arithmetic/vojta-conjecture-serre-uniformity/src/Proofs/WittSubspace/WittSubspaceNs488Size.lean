module
public import Proofs.MatrixLinear.WittSubspaceNs488Place
public import Proofs.AbelianHeights.AbelianHeightsNs460AbelianHeights2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs488
open Module Real NumberField Matrix AbcStatement
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ := v.elim (fun v => v a ^ v.mult) fun w => w a

structure IsSubadditiveTensorNorm (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  lin_indep_det_exists_of_matrix_lem : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace IsSubadditiveTensorNorm
variable (g : IsSubadditiveTensorNorm K n)
def height_2 (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) / finrank ℚ K
def convex_measure_eq_lem_7024 : ℝ := (∑ᶠ v, (log (size v (g.A v).det) + ∑ j, g.y v j)) / finrank ℚ K
def mass_2 : ℝ := (∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (Ideal.absNorm w.maximalIdeal.asIdeal)) / finrank ℚ K
def Bounded2 (κ : ℝ) : Prop :=
  (∑ᶠ v, (log (⨆ p : Fin n × Fin n, max 1 (max (size v (g.A v p.1 p.2)) (size v ((g.A v)⁻¹ p.1 p.2)))) +
    ∑ j, |g.y v j|)) / finrank ℚ K ≤ κ ∧ g.mass_2 ≤ κ ∧ IntermediateField.adjoin ℚ {a : K | ht a ≤ κ} = ⊤
def Over (g' : IsSubadditiveTensorNorm K' n) (ι : K →+* K') : Prop := ∀ v', ∃ (v : InfinitePlace K ⊕ FinitePlace K) (e : ℕ),
  (∀ a, size v' (ι a) = size v a ^ e) ∧ g'.A v' = (g.A v).map ι ∧ g'.y v' = e • g.y v
def Dual (g' : IsSubadditiveTensorNorm K n) : Prop := ∀ v, g'.A v = (g.A v)⁻¹ᵀ ∧ g'.y v = -g.y v
def FinrankLinIndepSumStruct (r T : ℕ) (κ b : ℝ) : Prop := ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ι : K →+* K')
  (g' : IsSubadditiveTensorNorm K' n) (x : Fin r → Fin n → K'), finrank ℚ K' ≤ T ∧ g.Over g' ι ∧ g'.Bounded2 κ ∧
    LinearIndependent K' x ∧ (∀ a j, ht (x a j) ≤ κ) ∧ ∑ a, g'.height_2 (x a) ≤ b
end IsSubadditiveTensorNorm

def IsDiscrAbsExistsPred : Prop := ∀ n, 0 < n → ∀ (K : Type) [Field K] [NumberField K] (g : IsSubadditiveTensorNorm K n),
  ∃ x ≠ 0, g.height_2 x ≤ g.convex_measure_eq_lem_7024 / n + g.mass_2 + log |(discr K : ℝ)| + 2
def IsAbsExistsPred180 : Prop := ∀ (n : ℕ) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
  (ι : K →+* K') (g : IsSubadditiveTensorNorm K n), (∃ g', g.Over g' ι) ∧ ∀ g', g.Over g' ι → g'.convex_measure_eq_lem_7024 = g.convex_measure_eq_lem_7024 ∧
    (∀ x, x ≠ 0 → g'.height_2 (ι ∘ x) = g.height_2 x) ∧
    ∀ κ, g.Bounded2 κ → IntermediateField.adjoin ℚ {a : K' | ht a ≤ κ} = ⊤ → g'.Bounded2 κ
def IsLogHeightFinrankLinIndepExistsPred : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (g : IsSubadditiveTensorNorm K n),
  (∀ x (c : K), x ≠ 0 → c ≠ 0 → g.height_2 (c • x) = g.height_2 x) ∧
  (∀ κ x, g.Bounded2 κ → x ≠ 0 → |g.height_2 x - Height.logHeight x / finrank ℚ K| ≤ κ + n) ∧
  (∀ x : Fin n → Fin n → K, LinearIndependent K x → g.convex_measure_eq_lem_7024 ≤ ∑ a, g.height_2 (x a) + n ^ 2) ∧
  ∃ g', g.Dual g' ∧ g'.convex_measure_eq_lem_7024 = -g.convex_measure_eq_lem_7024 ∧ ∀ κ, g.Bounded2 κ → g'.Bounded2 κ
def IsWittSubspaceExistsPred240 : Prop := ∀ n, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g g' : IsSubadditiveTensorNorm K (n + 1))
  (l : Fin (n + 1) → K) (κ : ℝ), 1 ≤ κ → g.Dual g' → l ≠ 0 → g.Bounded2 κ → (∀ j, ht (l j) ≤ κ) →
    ∃ e : IsSubadditiveTensorNorm K n, e.Bounded2 (C * κ) ∧ e.convex_measure_eq_lem_7024 = g.convex_measure_eq_lem_7024 + g'.height_2 l ∧
      ∀ T κ' b, κ ≤ κ' → e.FinrankLinIndepSumStruct 1 T κ' b → g.FinrankLinIndepSumStruct 1 T (C * κ') (b + C)
def IsFinrankExistsPred88 (n : ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : IsSubadditiveTensorNorm K n), finrank ℚ K ≤ d → g.Bounded2 (C * J) →
    g.FinrankLinIndepSumStruct 1 T (C' * J) (g.convex_measure_eq_lem_7024 / n + δ * J)
def IsLinIndepSumExistsPred2 : Prop := ∀ n, 0 < n → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g : IsSubadditiveTensorNorm K n)
  (x : Fin n → Fin n → K) (κ : ℝ), 1 ≤ κ → g.Bounded2 κ → LinearIndependent K x → (∀ a j, ht (x a j) ≤ κ) →
    ∃ e : IsSubadditiveTensorNorm K n, e.Bounded2 (C * κ) ∧ e.convex_measure_eq_lem_7024 = g.convex_measure_eq_lem_7024 - ∑ a, g.height_2 (x a) ∧
      ∀ T κ' b, κ ≤ κ' → e.FinrankLinIndepSumStruct 1 T κ' b → g.FinrankLinIndepSumStruct n T κ' (∑ a, g.height_2 (x a) + b + C)
def IsInfPlaceFinPlaceFinrankExistsPred : Prop := ∀ n, ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : IsSubadditiveTensorNorm K n), finrank ℚ K ≤ d → g.Bounded2 (C * J) →
    g.FinrankLinIndepSumStruct n T (C' * J) (g.convex_measure_eq_lem_7024 + δ * J)
def finrankMatrixDetDef {r t : ℕ} (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ) (B : Fin r → Fin t → K) : ℝ :=
  (∑ᶠ v, log (⨆ s : Fin r ↪ Fin t, size v (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y v (s e)))) / finrank ℚ K
def IsInfPlaceFinPlaceLinIndepExistsPred : Prop := ∀ t, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ), (Function.support y).Finite → ∀ (a b c : ℕ)
  (P : Fin a → Fin t → K) (Q : Fin b → Fin t → K) (R : Fin c → Fin t → K),
    LinearIndependent K (Fin.append (Fin.append P Q) R) →
    finrankMatrixDetDef y (Fin.append (Fin.append P Q) R) + finrankMatrixDetDef y P ≤
      finrankMatrixDetDef y (Fin.append P Q) + finrankMatrixDetDef y (Fin.append P R) + C

def IsWittSubspaceEqPred192 : Prop := IsDiscrAbsExistsPred → IsAbsExistsPred180 → IsLogHeightFinrankLinIndepExistsPred → AbelianHeightsNs460.CombinatoricsGraphNs18 → IsFinrankExistsPred88 2
def IsWittSubspaceLtPred18 : Prop := IsAbsExistsPred180 → IsLogHeightFinrankLinIndepExistsPred → IsWittSubspaceExistsPred240 → IsFinrankExistsPred88 2 → ∀ n, 0 < n → IsFinrankExistsPred88 n
def IsWittSubspaceLtPred38 : Prop := IsAbsExistsPred180 → IsLogHeightFinrankLinIndepExistsPred → IsLinIndepSumExistsPred2 → (∀ n, 0 < n → IsFinrankExistsPred88 n) → IsInfPlaceFinPlaceFinrankExistsPred
def TensorLiouvilleTellNs2 : Prop := IsAbsExistsPred180 → IsLogHeightFinrankLinIndepExistsPred → IsInfPlaceFinPlaceFinrankExistsPred → IsInfPlaceFinPlaceLinIndepExistsPred → WittSubspaceNs20

end Arithmetic2.WittSubspaceNs488
