import Proofs.LinearRecurrence.TensorLiouvilleNs180LinearRecurrenceNs94
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2324

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Polynomial PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 Eqv ConvexMeasureSitesNs val_iff_lem_160)
open CoreArithmeticNs1450 (CoreArithmeticNs3170 CoreArithmeticNs3798)
open ArtinGaloisNs1064 (LinearRecurrenceNatNs8)
open Top (CoreArithmeticNs2402)
open CoreArithmeticNs1734 (LinearRecurrenceNs158 LinearRecurrenceNs20)

variable (D : PolynomialRingsNs280)
def CoreArithmeticNs82 (𝔱 : MatrixLinearNs1520 D.n) (δ₀ : CoreArithmeticNs1920 D.n ℚ) : Prop := LinearRecurrenceNs20 D 𝔱 δ₀ ∧ (∀ a, δ₀ *ᵥ a = a → a ∈ 𝔱) ∧ (minpoly ℚ δ₀).Separable ∧
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
variable {D}
def IsPolyCoeffNatDegNeZeroPred8 : Prop := ∀ (D : PolynomialRingsNs280) 𝔱 x, LinearRecurrenceNs158 D 𝔱 x → ∃ δ₀, CoreArithmeticNs82 D 𝔱 δ₀ ∧ (∀ δ, LinearRecurrenceNs20 D 𝔱 δ → ∃ P : ℚ[X], δ = aeval δ₀ P) ∧
  ∃ P : ℂ[X], D.artinGaloisDef_152 x = aeval (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀) P
def IsDetSeparableNormNeZeroPred2 : Prop := ∀ (D : PolynomialRingsNs280), ∀ x ∈ D.X, ∀ δ, (∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) → δ.det ≠ 0 → submoduleMatrixMatrixDef_2 δ *ᵥ x = x →
  D.MatrixLinearNs62 D δ ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ, ‖b‖ = 1) ∧ ∀ P, IsLinearRecurrenceNeZeroPred2 (IsMvpolyPolyCoeffNeZeroPred δ) P → D.MatrixLinearNs62 D (aeval δ P) ∧
    ∀ a, δ *ᵥ a = a → aeval δ P *ᵥ a = a
def IsMvpolyPolyMatrixEventuallyPred : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) k y, C.ArtinGaloisNs846 k y → ∀ M, 0 < M → (∀ σ u u', C.SchemesCurvesNs244 σ y y u → C.SchemesCurvesNs244 σ y y u' →
  MatrixLinearNs774 M (u M) (u' M)) ∧ ∃ E : CoreArithmeticNs2402, FiniteDimensional ℚ E ∧ ∀ σ u, ConvexMeasureConeNs2 E σ → C.SchemesCurvesNs244 σ y y u → MatrixLinearNs774 M (u M) 1
def IsAbelianHeightsLtPred4 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), (∀ k y, C.ArtinGaloisNs846 k y → ∃ N, 0 < N ∧ ∀ p (v : ArtinGaloisNs2550 p), ¬ p ∣ N → One v k → CoreArithmeticNs3170 C v y) ∧
  ∀ x, D.CombinatoricsGraphNs366 x → ∃ k, C.ArtinGaloisNs846 k x ∧ ∀ τ u, τ (C.ζ 3) = C.ζ 3 → C.SchemesCurvesNs244 τ x x u → ConvexMeasureConeNs2 k τ
def IsPolyPrimeProdEqZeroPred : Prop := ∀ (n l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l) (μ : Fin l → ℤ) (F : Type) [Field F] (σ : F →+* F) (G c : CoreArithmeticNs1920 n F)
  (s : ℤ → Finset F), (∀ i, ∀ a ∈ s i, σ a = a ∧ ∀ j, a ∈ s j → j = i) → CoreArithmeticNs1734.CoreArithmeticNs3732 H μ c → CoreArithmeticNs1734.ConvexMeasureCellNs6 σ G G c →
  (∀ i j, H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ → aeval c (∏ a ∈ s (H.wt i ⬝ᵥ μ), (Polynomial.X - Polynomial.C a)) i j = 0) → CoreArithmeticNs1734.CoreArithmeticNs3732 H μ G
section
variable {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : CoreArithmeticNs1734.ConvexMeasureNs1330 D C p)
def MatrixLinearNs2330 (x : IsPolynomialRingsEqPred490 D.n ℝ) (δ₀ : CoreArithmeticNs1920 D.n ℚ) : Prop := CoreArithmeticNs3762.IsArtinGaloisExistsPred334 e.w C x ∧ (∃ d, d.Coprime p ∧ CoreArithmeticNs3762.ArtinGaloisNs3002 D D d δ₀) ∧ CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ₀ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (b - q) < ε) ∧ ∀ b' ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, e.v.ν (b - b') < 1 → wt b = wt b'
def IsValLtPred4 (x : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ x' u, C.SchemesCurvesNs244 e.v.σ x x' u → ∃ α, (∃ j, CoreArithmeticNs3762.ArtinGaloisNs3002 D D (p ^ j) α) ∧ CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α x = x' ∧
  (∀ M, 0 < M → M.Coprime p → Eqv p M α (matrixMatrixDef_106 (u M))) ∧ ∀ d β, Nat.Coprime d p → CoreArithmeticNs3762.ArtinGaloisNs3002 D D d β → CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β x' = x →
    ∀ (z : IsPolynomialRingsEqPred490 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 → ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 x) *ᵥ z = (k : ℂ) • z → CoreArithmeticNs3762.coeff_deg_sum_mem_lem (β * α) *ᵥ z = a • z →
      e.v.ν a = e.v.ν p ^ k
end
def IsMatrixDetExistsPred64 : Prop := CoreArithmeticNs1734.IsPrimePrimeExistsPred fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def IsArtinGaloisEqPred1782 : Prop := CoreArithmeticNs1734.IsPrimePrimeExistsPred fun e _ => ∀ x δ₀, MatrixLinearNs2330 e x δ₀ → IsValLtPred4 e x
def IsArtinGaloisEqPred606 : Prop := CoreArithmeticNs1734.IsCoreArithmeticExistsPred112 → CoreArithmeticNs1734.IsNcardAbsExistsPred22 → IsMatrixDetExistsPred64
def IsArtinGaloisEqPred2098 : Prop := F.CanonicalHeights → F.ArtinGaloisNs674 → MatrixLinearNs806.MatrixLinearNs14 → IsDetSeparableNormNeZeroPred2 → IsPolyPrimeProdEqZeroPred → CoreArithmeticNs1734.IsCoreArithmeticExistsPred112 → CoreArithmeticNs1734.IsNcardAbsExistsPred22 → CoreArithmeticNs1734.IsPolynomialRingsEqPred130 → CoreArithmeticNs1734.IsMatrixExistsPred180 → CoreArithmeticNs1734.IsFinrankExistsPred178 → CoreArithmeticNs1734.CoreArithmeticNs1694 → IsMatrixDetExistsPred64 → IsArtinGaloisEqPred1782
def IsContNormAbsExistsPred (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ k : CoreArithmeticNs2402, FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, LinearRecurrenceNs158 D 𝔱 x → CoreArithmeticNs82 D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : ArtinGaloisNs2550 q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀)) → (S.C D).SchemesCurvesNs244 w.σ x x u → ∃ ψ, LinearRecurrenceNs20 D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (matrixMatrixDef_106 (u M))) ∧ ∀ (z : IsPolynomialRingsEqPred490 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 x) *ᵥ z = (k : ℂ) • z → CoreArithmeticNs3762.coeff_deg_sum_mem_lem ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def IsPolynomialRingsEqPred596 : Prop := IsMatrixLinearEqPred1402 → IsPolyCoeffNatDegNeZeroPred8 → IsDetSeparableNormNeZeroPred2 → IsAbelianHeightsLtPred4 → IsArtinGaloisEqPred1782 → ∀ S, CoreArithmeticNs1734.IsPrimeExistsPred6 S → IsContNormAbsExistsPred S
def IsArtinGaloisEqPred1008 : Prop := MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.PolynomialRingsNs736 → IsMatrixLinearEqPred1402 → IsPolyCoeffNatDegNeZeroPred8 → IsDetSeparableNormNeZeroPred2 → IsMvpolyPolyMatrixEventuallyPred → IsAbelianHeightsLtPred4 → IsSeparableNormAbsExistsPred → ∀ S, IsContNormAbsExistsPred S → CoreArithmeticNs1734.MeasurableAbsStruct S
def IsCoreArithmeticEqPred538 : Prop := MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.PolynomialRingsNs736 → IsPolyCoeffNatDegNeZeroPred8 → IsDetSeparableNormNeZeroPred2 → IsMvpolyPolyMatrixEventuallyPred → IsAbelianHeightsLtPred4 → IsMatrixLinearEqZeroPred14 → IsArtinGaloisExistsPred578 → ∀ S, IsContNormAbsExistsPred S → CoreArithmeticNs1734.IsMatrixLinearEqPred140 S
def IsPrimeEqPred68 : Prop := IsDetSeparableNormNeZeroPred2 → IsDetPrimeSeparableExistsPred2 → IsMatrixLinearExistsPred116 → CoreArithmeticNs1734.IsPolyDiffExistsPred

variable (C : D.LinearRecurrenceNs6) (l : ℕ) [Fact l.Prime]
def ArtinGaloisNs2828 (y : IsPolynomialRingsEqPred490 D.n ℝ) (σ : LinearRecurrenceNs94) (a : CoreArithmeticNs1920 D.n ℤ_[l]) : Prop := ∃ u, C.SchemesCurvesNs244 σ y y u ∧
  ∀ (j : ℕ) i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i'
variable {l} in
def PolynomialRingsNs2168 {n : ℕ} {F : Type} [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin n × Fin n) F) (a : CoreArithmeticNs1920 n ℤ_[l]) : Prop :=
  MvPolynomial.eval (fun i => algebraMap ℚ_[l] F (a i.1 i.2)) Q = 0
def IsNcardExistsPred10 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, CoreArithmeticNs3798 D r₀ y → (S.C D).ArtinGaloisNs846 k y → ∃ c, 0 < c ∧
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin D.n × Fin D.n) F) (E : CoreArithmeticNs2402) (r : ℕ),
    FiniteDimensional ℚ E → 0 < r → (∀ p (v : ArtinGaloisNs2550 p) a, ¬ p ∣ r → One v E → ArtinGaloisNs2828 (S.C D) l y v.σ a → PolynomialRingsNs2168 Q a) →
    ∀ σ a, ConvexMeasureConeNs2 k σ → ArtinGaloisNs2828 (S.C D) l y σ a → PolynomialRingsNs2168 Q (a ^ c)
def IsArtinGaloisEqPred2184 : Prop := MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.PolynomialRingsNs736 → IsLinearRecurrenceExistsPred54 → IsDetSeparableNormNeZeroPred2 → IsMvpolyPolyMatrixEventuallyPred → IsAbelianHeightsLtPred4 → IsPrimeExistsPred128 → IdealPrimeStruct2 → ∀ S, ArtinGaloisNs1064.IsPrimeExistsPred8 S → IsNcardExistsPred10 S

end PureShimura.TensorLiouvilleNs180
