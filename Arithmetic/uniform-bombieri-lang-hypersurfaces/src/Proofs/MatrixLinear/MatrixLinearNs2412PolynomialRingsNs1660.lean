import Proofs.MatrixLinear.MatrixLinearNs718
import Proofs.ArtinGalois.SConvexMeasureNs1988
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs2412
open IntermediateField Filter ArtinGaloisNs3042 Submodule
open MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
noncomputable section
variable (k : Type) [Field k]
class PolynomialRingsNs1660 (K : Type) [Field K] [Algebra k K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField k K).FG
  reg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)
abbrev CoreArithmeticNs2910 := ∀ (K : Type) [Field K] [Algebra k K], ℕ → ValuationSubring K
variable {k} in
structure PolynomialRingsNs6 (W : CoreArithmeticNs2910 k) : Prop where
  matrix_linear_eventually_lem_106 : ∀ᶠ p in CombinatoricsGraphNs812, (W k p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [Algebra k K] [PolynomialRingsNs1660 k K] (a : K), ∀ᶠ p in CombinatoricsGraphNs812, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [PolynomialRingsNs1660 k K] [Algebra k K'] [PolynomialRingsNs1660 k K'] (α : K →ₐ[k] K'),
    ∀ᶠ p in CombinatoricsGraphNs812, (W K' p).comap (α : K →+* K') = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [Algebra k K] [PolynomialRingsNs1660 k K] [Algebra k K'] [PolynomialRingsNs1660 k K'] [Algebra K K'] [IsScalarTower k K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], LinearIndependent (PolynomialRingsNs1156 (W K p)) (matrixLinearDef_666 (W K' p) ∘ g)
  matrix_linear_mem_lem_1406 : ∀ (K ι : Type) [Field K] [Algebra k K] [PolynomialRingsNs1660 k K] [Finite ι] (z : ι → K), AlgebraicIndependent k z →
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W k p) (W K p)], AlgebraicIndependent (PolynomialRingsNs1156 (W k p)) (matrixLinearDef_666 (W K p) ∘ z)
def ArtinGaloisStruct8 : Prop := ∃ W : CoreArithmeticNs2910 k, PolynomialRingsNs6 W
def IsArtinGaloisEqPred2076 (P : ∀ (_ : CoreArithmeticNs2910 k) (K K' : Type) [Field K] [Field K'] [Algebra k K] [PolynomialRingsNs1660 k K] [Algebra k K'] [PolynomialRingsNs1660 k K'] [Algebra K K'] [IsScalarTower k K K'], Prop) : Prop :=
  ∀ W : CoreArithmeticNs2910 k, PolynomialRingsNs6 W → ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [PolynomialRingsNs1660 k K] [Algebra k K'] [PolynomialRingsNs1660 k K'] [Algebra K K'] [IsScalarTower k K K'], P W K K'
def IsSubmoduleIffPred48 : Prop := IsArtinGaloisEqPred2076 k fun W K K' _ _ _ _ _ _ _ _ => (∀ᶠ p in CombinatoricsGraphNs812, Nonempty (ArtinGaloisNs2824 (W K p) (W K' p)) ∧ CharP (PolynomialRingsNs1156 (W K p)) p ∧ PerfectField (PolynomialRingsNs1156 (W k p))) ∧
  (∀ p [ArtinGaloisNs2824 (W K p) (W K' p)] U a, a ∈ IsPolynomialRingsExistsPred102 (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ matrixLinearDef_666 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], IsPolynomialRingsExistsPred102 (W K p) (W K' p) (span K s) = span _ (matrixLinearDef_666 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (PolynomialRingsNs1156 (W K p)) (matrixLinearDef_666 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], IsPolynomialRingsExistsPred102 (W K p) (W K' p) (U * U') = IsPolynomialRingsExistsPred102 _ _ U * IsPolynomialRingsExistsPred102 _ _ U' ∧
    IsPolynomialRingsExistsPred102 (W K p) (W K' p) (U ⊔ U') = IsPolynomialRingsExistsPred102 _ _ U ⊔ IsPolynomialRingsExistsPred102 _ _ U' ∧ (IsPolynomialRingsExistsPred102 (W K p) (W K' p) U ≤ IsPolynomialRingsExistsPred102 _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in CombinatoricsGraphNs812, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (matrixLinearDef_666 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ matrixLinearDef_666 (W K' p) g' = matrixLinearDef_666 _ g)
def IsFinrankEventuallyPred2 : Prop := IsArtinGaloisEqPred2076 k fun W K K' _ _ _ _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)],
    Module.finrank (PolynomialRingsNs1156 (W K p)) (PolynomialRingsNs1156 (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (PolynomialRingsNs1156 (W K p)) _ (matrixLinearDef_666 (W K' p) a) = matrixLinearDef_666 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, MatrixLinearNs718 (k := k) z D → ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W k p) (W K p)],
    ∃ D', MatrixLinearNs718 (k := PolynomialRingsNs1156 (W k p)) (matrixLinearDef_666 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (matrixLinearDef_666 _ a) = matrixLinearDef_666 _ (D i a)
def IsMatrixLinearEventuallyPred32 : Prop := ∀ W : CoreArithmeticNs2910 k, PolynomialRingsNs6 W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [PolynomialRingsNs1660 k Ω] [Algebra k Y] [PolynomialRingsNs1660 k Y] [Algebra k R] [PolynomialRingsNs1660 k R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : ArtinGaloisNs818 ν Ω Y R), S.ConvexMeasureSitesNs2 k → S.Full a n e → ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Ω p) (W Y p)] [ArtinGaloisNs2824 (W Y p) (W R p)]
    [ArtinGaloisNs2824 (W k p) (W Ω p)] [ArtinGaloisNs2824 (W k p) (W Y p)] [ArtinGaloisNs2824 (W k p) (W R p)], ∃ S' : ArtinGaloisNs818 ν (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W Y p)) (PolynomialRingsNs1156 (W R p)),
      S'.ConvexMeasureSitesNs2 (PolynomialRingsNs1156 (W k p)) ∧ S'.Full a n e ∧ S'.t = matrixLinearDef_666 _ ∘ S.t ∧ S'.y = matrixLinearDef_666 _ ∘ S.y ∧ S'.x = matrixLinearDef_666 _ ∘ S.x ∧ S'.E n a = IsPolynomialRingsExistsPred102 _ _ (S.E n a)

section
variable {k} {L σ : Type} [Field L] [Algebra k L] [PolynomialRingsNs1660 k L] [Fintype σ] [DecidableEq σ]
def CoreArithmeticNs3170 (W : CoreArithmeticNs2910 k) (z : σ → L) (s : ℕ) (G : Submodule k L) (I : Finset ℕ) (H : ℕ → Submodule k L) (U : Set L) : Prop :=
  ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W k p) (W L p)] C, MatrixLinearNs240 p (matrixLinearDef_666 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ IsPolynomialRingsExistsPred102 (W k p) (W L p) G ^ j * IsPolynomialRingsExistsPred102 _ _ (H r), C g ∈ matrixLinearDef_666 (W L p) '' U
variable (k) in
def CoreArithmeticNs1746 {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over k O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def IsPolynomialRingsEqPred1216 (P : ∀ {L σ : Type} [Field L] [Algebra k L] [PolynomialRingsNs1660 k L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule k L → Finset ℕ → (ℕ → Submodule k L) →
    (Set L → Prop) → Prop) : Prop := ∀ W : CoreArithmeticNs2910 k, PolynomialRingsNs6 W → ∀ (L σ : Type) [Field L] [Algebra k L] [PolynomialRingsNs1660 k L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  MatrixLinearNs718 (k := k) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (CoreArithmeticNs3170 W z s G I H)
def IsNcardExistsPred28 : Prop := IsPolynomialRingsEqPred1216 k fun {L _ _ _ _ _ _} _ _ _ _ _ ArtinGaloisNs636 => ∃ M : Submodule k L, M.FG ∧ ArtinGaloisNs636 M
def IsFinrankLogAbsExistsPred : Prop := IsPolynomialRingsEqPred1216 k fun {L _ _ _ _ _ _} z s G I H ArtinGaloisNs636 => ∀ (M : Submodule k L) O u i D (w : L), M.FG → ArtinGaloisNs636 M → MatrixLinearNs718 (k := k) u D → CoreArithmeticNs1746 k O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * matrix_linear_eq_lem_128 D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * matrix_linear_eq_lem_128 D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, ArtinGaloisNs636 M'
def PolynomialRingsNs1500 : Prop := IsPolynomialRingsEqPred1216 k fun {L _ _ _ _ _ _} _ _ _ _ _ ArtinGaloisNs636 => ∀ (M : Submodule k L) (Ω : Type) [Field Ω] [Algebra k Ω] [PolynomialRingsNs1660 k Ω] [Algebra Ω L] [IsScalarTower k Ω L] (U : Submodule Ω L),
  M.FG → U.FG → ArtinGaloisNs636 M → ArtinGaloisNs636 U → ArtinGaloisNs636 (M ∩ U)
def MatrixLinearNs84 : Prop := ∀ (L σ : Type) [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, MatrixLinearNs718 (k := k) u D → CoreArithmeticNs1746 k O u i →
  O.valuation (matrix_linear_eq_lem_128 D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (matrix_linear_eq_lem_128 D z * u i) < 1)
def IsMatrixLinearExistsPred196 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [PolynomialRingsNs1660 k Ω] [Algebra k Y] [PolynomialRingsNs1660 k Y] [Algebra k R] [PolynomialRingsNs1660 k R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : ArtinGaloisNs818 ν Ω Y R), S.ConvexMeasureSitesNs2 k → S.Full a n e → ∀ (L : Type) [Field L] [Algebra k L] [PolynomialRingsNs1660 k L] [Algebra Ω L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, MatrixLinearNs718 (k := k) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over k O → (∀ j, algebraMap Ω R (b j) ∈ O) → valDef_34 O S.x ^ s ≤ valDef_34 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, MatrixLinearNs718 (k := k) u D → CoreArithmeticNs1746 k O u i →
    O.valuation (g * matrix_linear_eq_lem_128 D (S.Z ι) * u i) ^ s < max 1 (valDef_34 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, valDef_34 O (ι j ∘ X) ^ a
def IsMatrixLinearEqPred730 : Prop := IsMatrixLinearExistsPred424 → MvpolyPolyAnalyticStruct4 → IsMatrixEventuallyPred2 → ArtinGaloisStruct8 k → IsSubmoduleIffPred48 k → IsFinrankEventuallyPred2 k → IsMatrixLinearEventuallyPred32 k → IsNcardExistsPred28 k → IsFinrankLogAbsExistsPred k → PolynomialRingsNs1500 k → MatrixLinearNs84 k → IsMatrixLinearExistsPred196 k
def LinearRecurrenceNs138 (Ω L : Type) [Field Ω] [Field L] [CharZero L] [Algebra Ω L] : Prop := ∀ a : L, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField Ω L)
def IsMatrixLinearExistsPred148 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [CharZero Ω] [CharZero Y] [CharZero R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : ArtinGaloisNs818 ν Ω Y R), LinearRecurrenceNs138 Ω Y → LinearRecurrenceNs138 Ω R → S.ConvexMeasureSitesNs2 ℚ → S.Full a n e → ∀ (L : Type) [Field L] [CharZero L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), LinearRecurrenceNs138 Ω L → (∃ D, MatrixLinearNs718 (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → valDef_34 O S.x ^ s ≤ valDef_34 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, MatrixLinearNs718 (k := ℚ) u D → MatrixLinearNs718.CoreArithmeticNs1746 O u i →
    O.valuation (g * matrix_linear_eq_lem_128 D (S.Z ι) * u i) ^ s < max 1 (valDef_34 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, valDef_34 O (ι j ∘ X) ^ a
def MatrixLinearStruct114 : Prop := (∀ (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k], IsMatrixLinearExistsPred196 k) → IsMatrixLinearExistsPred148
def IsMatrixLinearEqPred1170 : Prop := IsMvpolyPolyMatrixEventuallyPred → IsMatrixLinearExistsPred148 → S.MatrixDetSumStruct18

end
end MatrixLinearNs2160.MatrixLinearNs2412
