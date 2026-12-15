import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

structure Frame (W : WeierstrassCurve K) where
  e : Fin 3 → AlgebraicClosure K
  s : AlgebraicClosure K
  root : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0
  inj : Function.Injective e
  sq : s ^ 2 = e 1 - e 0

namespace Frame

variable (fr : Frame W)

def artinGaloisDef_26 : AlgebraicClosure K := fr.e 1 - fr.e 0

def lam : AlgebraicClosure K := (fr.e 2 - fr.e 0) / (fr.e 1 - fr.e 0)

def X (x : AlgebraicClosure K) : AlgebraicClosure K := (x - fr.e 0) / fr.artinGaloisDef_26

def Y (x y : AlgebraicClosure K) : AlgebraicClosure K :=
  (y + (algebraMap K (AlgebraicClosure K) W.a₁ * x + algebraMap K (AlgebraicClosure K) W.a₃) / 2) /
    (fr.artinGaloisDef_26 * fr.s)

open Classical in
def IsConvexMeasureExistsPred2 : ArtinGaloisNs1088 W → (CoreArithmeticNs2748 fr.lam).toAffine.Point
  | .zero => 0
  | .some x y _ =>
    if h : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then .some _ _ h else 0

def reorder (σ : Equiv.Perm (Fin 3)) : Frame W where
  e := fr.e ∘ σ
  s := Classical.choose (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)
  root i := fr.root (σ i)
  inj := fr.inj.comp σ.injective
  sq := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)

def artinGaloisDef_204 : Frame W := fr.reorder (Equiv.swap 0 1)
def artinGaloisDef_514 : Frame W := fr.reorder (Equiv.swap 1 2)

def ArtinGaloisNs2926 (N : ℕ) (T : ArtinGaloisNs1088 W) (n : ℕ) : AddSubgroup (CoreArithmeticNs2748 fr.lam).toAffine.Point :=
  AddSubgroup.zmultiples (fr.IsConvexMeasureExistsPred2 ((N / n) • T))

def H : ℝ := affineHeight fr.lam + 1

end Frame

def absDef_186 {towerBound : Type*} [Field towerBound] {V : WeierstrassCurve.Affine towerBound} : V.Point → towerBound
  | .zero => 0
  | .some _ y _ => y

def CoreArithmeticNs2718 (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance CoreArithmeticNs2718.artin_galois_eq_lem_78 {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (CoreArithmeticNs2718 W) := by
  have : FiniteDimensional K (CoreArithmeticNs2718 W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (CoreArithmeticNs2718 W)).injective
          to_finiteDimensional := Module.Finite.trans K (CoreArithmeticNs2718 W) }

theorem Frame.poly_mem_lem_46 (fr : Frame W) (i : Fin 3) : fr.e i ∈ CoreArithmeticNs2718 W :=
  IntermediateField.subset_adjoin _ _ ((mem_rootSet).2
    ⟨Cubic.ne_zero_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial]), fr.root i⟩)

def Frame.artinGaloisDef_810 (fr : Frame W) : CoreArithmeticNs2718 W :=
  ⟨fr.lam, div_mem (sub_mem (fr.poly_mem_lem_46 2) (fr.poly_mem_lem_46 0)) (sub_mem (fr.poly_mem_lem_46 1) (fr.poly_mem_lem_46 0))⟩

def artinGaloisDef_174 {E : Type*} [Field E] [CharZero E] (x : E) : IntermediateField ℚ E := IntermediateField.adjoin ℚ {x}

def SchemesCurvesNs922 (fr : Frame W) (T : ArtinGaloisNs1088 W) : IntermediateField ℚ (AlgebraicClosure K) :=
  IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K (AlgebraicClosure K)) ∪ Set.range fr.e ∪
    {fr.s, fr.artinGaloisDef_204.s, fr.artinGaloisDef_514.s, wittSubspaceDef_1026 (fr.IsConvexMeasureExistsPred2 T), absDef_186 (fr.IsConvexMeasureExistsPred2 T), wittSubspaceDef_1026 (fr.artinGaloisDef_204.IsConvexMeasureExistsPred2 T), absDef_186 (fr.artinGaloisDef_204.IsConvexMeasureExistsPred2 T),
      wittSubspaceDef_1026 (fr.artinGaloisDef_514.IsConvexMeasureExistsPred2 T), absDef_186 (fr.artinGaloisDef_514.IsConvexMeasureExistsPred2 T)})) (AlgebraicClosure K)

end Frames

section WittSubspaceNs360

def TensorLiouvilleNs68 {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (x y : E) : Prop :=
  Core.primeSpectrumPrimeSpectrumDef_4 w 2 = 1 ∧ Core.primeSpectrumPrimeSpectrumDef_4 w x = 1 ∧ Core.primeSpectrumPrimeSpectrumDef_4 w (1 - x) = 1 ∧ Core.primeSpectrumPrimeSpectrumDef_4 w (y - x) < 1

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def ArtinGaloisFramesNs (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def ArtinGaloisFramesNs.left (ι τ : F →+* L) : F →+* ArtinGaloisFramesNs ι τ :=
  ι.codRestrict (ArtinGaloisFramesNs ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ ArtinGaloisFramesNs ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def ArtinGaloisFramesNs.right (ι τ : F →+* L) : F →+* ArtinGaloisFramesNs ι τ :=
  τ.codRestrict (ArtinGaloisFramesNs ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ ArtinGaloisFramesNs ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end WittSubspaceNs360

section MatrixLinearNs2264

def MatrixLinearNs708 {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) (T : ArtinGaloisNs1088 W) : Prop :=
  0 < N ∧ addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, galois_mem_lem_4 W σ T ∈ AddSubgroup.zmultiples T

def ArtinGaloisStruct520 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic], Nonempty (Frame W)

def CoeffStruct18 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : ArtinGaloisNs1088 W),
    MatrixLinearNs708 W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ i : ℕ,
      (CoreArithmeticNs3878 fr.lam (fr.ArtinGaloisNs2926 N T n)).coeff i ∈ CoreArithmeticNs2718 W

def LogStruct10 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : ArtinGaloisNs1088 W),
    MatrixLinearNs708 W N T → ∀ fr : Frame W,
      finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 ≤
        Real.log (2 * N) + 24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * fr.H + 20 * Real.log (2 * N))

def PolynomialRingsNs1186 : Prop := CoeffStruct18 ∧ LogStruct10

def MatrixLinearNs1124 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ι : F →+* L),
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (artinGaloisDef_174 lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (ArtinGaloisFramesNs ι τ)),
          (p : 𝓞 (ArtinGaloisFramesNs ι τ)) ∈ w.asIdeal ∧ TensorLiouvilleNs68 w (ArtinGaloisFramesNs.left ι τ lam) (ArtinGaloisFramesNs.right ι τ lam) ∧
          ∀ a : F, Core.primeSpectrumPrimeSpectrumDef_4 w (ArtinGaloisFramesNs.left ι τ a) ≤ 1 →
            Core.primeSpectrumPrimeSpectrumDef_4 w (ArtinGaloisFramesNs.right ι τ a - ArtinGaloisFramesNs.left ι τ a) < 1)) ∧
    Real.log |(discr (artinGaloisDef_174 lam) : ℝ)| ≤
      (Module.finrank ℚ (artinGaloisDef_174 lam) : ℝ) ^ 2 *
        ∑ p ∈ (discr (artinGaloisDef_174 lam)).natAbs.primeFactors, Real.log p

def FinrankLogStruct4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : ArtinGaloisNs1088 W),
    MatrixLinearNs708 W N T → ∀ (fr : Frame W) (absSumDef_12 : ℕ), 1024 ≤ absSumDef_12 →
      affineHeight fr.lam ≤ (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) ^ 9 ∨
        discrFinrankLogDef (artinGaloisDef_174 fr.artinGaloisDef_810) ≤ (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) *
          (2 * (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) + Real.log (6 * N) +
            (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) * finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 +
            (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) ^ 3 *
              ((10 * fr.H + 50 * Real.log (6 * N)) / absSumDef_12 + (Core.abelianHeightsDef_240 absSumDef_12 : ℝ)))

def PolynomialRingsNs2176 : Prop := ArtinGaloisStruct520 → LogStruct10 → FinrankLogStruct4 → IsFinrankLogLePred4

def MatrixLinearNs1284 : Prop := IsFinrankLogLePred4 → IsFinrankLePred68

end MatrixLinearNs2264

end

end AbelianHeightsNs446.F

