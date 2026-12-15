module
public import Proofs.CoreArithmetic.EffectiveFormNext
public import Proofs.WittSubspace.MatrixLinearNs768MvpolyPolyInf

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Lang
open AbcStatement NumberField Height MvPolynomial Module

def IsLogHeightFinrankLePred12 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m 0 f),
    IsWittSubspaceLePred70 g P T → IsWittSubspaceLePred178 g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (e g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ e g * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsLogHeightFinrankLePred16 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m 0 f),
    IsWittSubspaceLePred70 g P T → IsWittSubspaceLePred178 g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      Specialises P.x y → Exceptional (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.IsPrimeSpectrumIdealNormIdealLtPred4 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

variable (G : ℕ → ℕ)

def AbelianHeightsNs158 : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), PolynomialRingsNs1488 g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def IsMvpolyPolyLogHeightExistsPred46 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
  IsWittSubspaceLePred70 g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  (∀ i, QuotOfSize g P.x (f i / f 0)) → ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    (∀ i, Bounded2 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def AbelianHeightsNs174 : Prop := ∀ G G', Lift G G' → IsSumLePred28 G → AbelianHeightsNs158 G'
def ArtinGaloisNs442 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → Field.IsMvpolyPolyExistsPred206 G → AbelianHeightsNs158 G →
  IsMvpolyPolyLogHeightExistsPred46 G'
def IsCoreArithmeticEqPred2392 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyLogHeightExistsPred46 G → MatrixLinearNs1126 G (wittSubspaceDef_390 G) → IsLogHeightFinrankLePred12 G' (wittSubspaceDef_390 G')
def IsAbelianHeightsEqPred1110 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyLogHeightExistsPred46 G → MatrixLinearNs768.IsMvpolyPolyLogHeightLePred6 G G → IsLogHeightFinrankLePred16 G' G'
def IsAbelianHeightsEqPred358 : Prop := ∀ e C, IsLogHeightFinrankLePred12 e C → IsSumLePred70

theorem abelian_heights_prop_lem_536 (size : IsWittSubspaceEqPred966) (height : AbelianHeightsNs30) (point : Field.ArtinGaloisNs3112) (root : AbelianHeightsNs174)
    (sections : ArtinGaloisNs442) {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) : CoreArithmeticNs3494 (jump (jump^[3] G)) IsMvpolyPolyLogHeightExistsPred46 := by
  have la : CoreArithmeticNs3494 (jump^[3] G) PolynomialRingsNs10.CoreArithmeticNs134 := fun _ h' => size _ _ ⟨h, h'⟩
  have h₃ := h.abs_le_lem_2052 3
  generalize jump^[3] G = H at la h₃
  replace la : CoreArithmeticNs3494 H^[99 ^ 0] PolynomialRingsNs10.CoreArithmeticNs134 := la
  have he := h₃.core_arithmetic_eq_lem_22326 0 fun _ h' => height _ _ h'
  have core_arithmetic_eq_lem_16174 := h₃.core_arithmetic_eq_lem_22326 0 fun _ h' => point _ _ h' (la.at h₃ 0)
  have convexMeasureDef_652 := h₃.core_arithmetic_eq_lem_22326 1 fun _ h' => root _ _ h' (he.at h₃ 1)
  exact (h₃.core_arithmetic_eq_lem_22326 2 fun _ h' => sections _ _ h' (la.at h₃ 2) (core_arithmetic_eq_lem_16174.at h₃ 2) (convexMeasureDef_652.at h₃ 2)).next h₃

end Arithmetic2.V.EffectiveForm.Lang
