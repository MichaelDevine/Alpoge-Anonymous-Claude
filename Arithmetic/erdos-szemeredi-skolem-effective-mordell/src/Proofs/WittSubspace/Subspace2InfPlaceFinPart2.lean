module
public import Proofs.WittSubspace.Subspace2SubmoduleLePred16
public import Proofs.WittSubspace.Subspace2FinPlaceDiscr
public import Proofs.WittSubspace.Subspace2InfPlaceFinPart3

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def IsInfPlaceFinPlaceFinrankLePred10 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsExpLePred6 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R)
      (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R), Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), WittSubspaceNs322 (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (finPlaceIdealNormIdealDef_4 T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (finPlaceDiscrLogDef K h₁ + S₀) ≤ h →
      affineHeight (finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def IsWittSubspaceEqPred1560 : Prop :=
  ∀ (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_hyp_4840 : ℕ → ℕ → ℕ → ℕ), IsInfPlaceFinPlaceFinrankNeZeroPred IsArtinGaloisEqPred2136 → IsInfPlaceFinPlaceFinrankLePred2 C₃ →
    IsInfPlaceFinPlaceFinrankLePred8 h_step_hyp_4840 → MatrixStruct120 → MatrixDetProdStruct4 → MatrixDetProdStruct2 → LinIndepCardStruct4 → IsInfPlaceFinPlaceFinrankLePred10 (kappa37 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840)

def wittSubspaceDef_554 (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def IsWittSubspaceEqPred1238 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 : ℕ → ℕ), IsInfPlaceFinPlaceExistsPred2 →
    IsInfPlaceFinPlaceFinrankLePred2 C₃ → IsInfPlaceFinPlaceFinrankLePred4 C₇ → IsSubmoduleLePred16 → IsSubmoduleExistsPred10 → IsFinrankLogExistsPred4 Cₛ → IsInfPlaceFinPlaceDiscrExistsPred6 h_step_hyp_44312 →
    IsInfPlaceFinPlaceFinrankLePred10 G → IsWittSubspaceLePred158 (kappa38 G C₃ C₇ Cₛ h_step_hyp_44312) wittSubspaceDef_554

def IsSubmoduleEqPred4 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    IsRigid (wittSubspaceDef_928 (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ IsSumNeZeroPred34 x

def IsWittSubspaceEqPred586 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 : ℕ → ℕ), IsInfPlaceFinPlaceExistsPred2 →
    IsInfPlaceFinPlaceFinrankLePred2 C₃ → IsInfPlaceFinPlaceFinrankLePred4 C₇ → IsInfPlaceFinPlaceDiscrExistsPred6 h_step_hyp_44312 → IsInfPlaceFinPlaceFinrankLePred10 G → IsSubmoduleEqPred4 →
    IsWittSubspaceLePred142 fun n d t => kappa38 G C₃ C₇ (fun _ _ _ => 0) h_step_hyp_44312 n (n + 1) d t

end Arithmetic2.Roth.Subspace2
