import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceNs1120
import Proofs.WittSubspace.Subspace2MatrixMatrix218Part2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix

def IsInfPlaceFinPlaceExistsPred : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R)
    (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R), Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), WittSubspaceNs322 (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b x lam

def IsMatrixNormSumExistsPred : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def IsInfPlaceFinPlaceFinrankLePred14 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsExpLePred6 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R)
      (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R), Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), WittSubspaceNs322 (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b| ≤ C n R d * finPlaceDiscrLogDef K h₁

def IsInfPlaceDiscrFinrankExistsPred (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def IsInfPlaceFinPlaceFinrankLePred6 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsExpLePred6 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R)
      (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R), Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), WittSubspaceNs322 (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * finPlaceDiscrLogDef K h₁) * min (lam i) (lam j)

def MatrixStruct78 : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    matrixMatrixDef_300 s (M * N) = matrixMatrixDef_300 s M * matrixMatrixDef_300 s N ∧ matrixMatrixDef_300 s (1 : Matrix (Fin n) (Fin n)
        A) = 1 ∧
    ∀ u : Fin s → Fin n → A, finrankSubmoduleMatrixDef (fun b => M *ᵥ u b) = matrixMatrixDef_300 s M *ᵥ finrankSubmoduleMatrixDef u

def MatrixDetProdStruct10 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def MatrixDetProdStruct6 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def LinIndepCardStruct2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) →
        K),
      ξ ≠ 0 ∧ affineHeight ξ = affineHeight (finrankSubmoduleMatrixDef (wittSubspaceDef_278 u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ matrix_eq_zero_lem_168 : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = finrankSubmoduleMatrixDef (fun a : Fin (n - k) => u (J.orderEmbOfFin matrix_eq_zero_lem_168 a))

def IsInfPlaceFinPlaceFinrankLePred16 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsExpLePred6 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R)
      (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R), Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), WittSubspaceNs322 (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (finPlaceDiscrLogDef K h₁ + Real.log (finPlaceIdealNormIdealDef_4 T) + S₀) ≤ h →
      affineHeight (finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def kappa37 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_hyp_4840 : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + h_step_hyp_4840 n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, IsArtinGaloisEqPred2136 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def IsWittSubspaceEqPred276 : Prop :=
  ∀ (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_hyp_4840 : ℕ → ℕ → ℕ → ℕ), IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136 → IsInfPlaceFinPlaceFinrankLePred14 C₃ →
    IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840 → MatrixStruct78 → MatrixDetProdStruct10 → MatrixDetProdStruct6 →
        LinIndepCardStruct2 → IsInfPlaceFinPlaceFinrankLePred16 (kappa37 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840)

def IsInfPlaceFinPlaceFinrankLePred (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsExpLePred6 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R)
      (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R), Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), WittSubspaceNs322 (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * affineHeight (finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk.le)) + C n R d * finPlaceDiscrLogDef K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      submoduleDef_86 L (finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk.le)) = Submodule.span K {finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk.le)}

def IsSubmoduleLePred6 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    IsExpLePred6 L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), IsRigid L T →
      submoduleDef_6 T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def IsSubmoduleExistsPred44 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ affineHeight y ≤ submoduleDef_6 T

def IsFinrankLogExistsPred2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      IsExpLePred6 (fun r j => (m r : K) * L r j) (C n R d * (1 + listHeight L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + listHeight L)

def IsInfPlaceFinPlaceDiscrExistsPred4 (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, infiniteNorm w (μ • x) ≤ Real.exp (affineHeight x + C d * (1 + Real.log |(discr K :
          ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finiteNorm v (μ • x)

def kappa38 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + h_step_hyp_44312 d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def IsWittSubspaceEqPred614 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 : ℕ → ℕ), IsInfPlaceFinPlaceExistsPred →
    IsInfPlaceFinPlaceFinrankLePred14 C₃ → IsInfPlaceFinPlaceFinrankLePred C₇ → IsSubmoduleLePred6 → IsSubmoduleExistsPred44 →
        IsFinrankLogExistsPred2 Cₛ → IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312 →
    IsInfPlaceFinPlaceFinrankLePred16 G → IsWittSubspaceLePred138 (kappa38 G C₃ C₇ Cₛ h_step_hyp_44312)

def IsGaloisDiscrFinrankExistsPred2 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def WittSubspaceStruct24 : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), affineHeight (fun i => ι (x i)) = affineHeight x

def WittSubspaceStruct334 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    affineHeight (fun i => g (x i)) = affineHeight x

def FinrankLogStruct2 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (absDef_380 z) ≤ (Module.finrank ℚ M : ℝ) * affineHeight y + Real.log (Module.finrank ℚ M)

def sumDef_204 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e
      t) + d.factorial + 1

def IsWittSubspaceEqPred1364 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ →
      ℕ), IsWittSubspaceLePred138 A → IsGaloisDiscrFinrankExistsPred2 C → WittSubspaceStruct24 →
    WittSubspaceStruct334 → FinrankLogStruct2 → IsWittSubspaceLePred64 (sumDef_204 A C)

end ExplicitBounds.WittSubspaceNs696
