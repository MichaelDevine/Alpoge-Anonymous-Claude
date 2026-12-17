import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F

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

def aux_sym_165 : AlgebraicClosure K := fr.e 1 - fr.e 0

def lam : AlgebraicClosure K := (fr.e 2 - fr.e 0) / (fr.e 1 - fr.e 0)

def X (x : AlgebraicClosure K) : AlgebraicClosure K := (x - fr.e 0) / fr.aux_sym_165

def Y (x y : AlgebraicClosure K) : AlgebraicClosure K :=
  (y + (algebraMap K (AlgebraicClosure K) W.a₁ * x + algebraMap K (AlgebraicClosure K) W.a₃) / 2) /
    (fr.aux_sym_165 * fr.s)

open Classical in
def aux_sym_283 : aux_sym_3628 W → (aux_sym_7379 fr.lam).toAffine.Point
  | .zero => 0
  | .some x y _ =>
    if h : (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then .some _ _ h else 0

def reorder (σ : Equiv.Perm (Fin 3)) : Frame W where
  e := fr.e ∘ σ
  s := Classical.choose (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)
  root i := fr.root (σ i)
  inj := fr.inj.comp σ.injective
  sq := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)

def auxDef_1484 : Frame W := fr.reorder (Equiv.swap 0 1)
def auxDef_4195 : Frame W := fr.reorder (Equiv.swap 1 2)

def aux_sym_10149 (N : ℕ) (T : aux_sym_3628 W) (n : ℕ) : AddSubgroup (aux_sym_7379 fr.lam).toAffine.Point :=
  AddSubgroup.zmultiples (fr.aux_sym_283 ((N / n) • T))

def H : ℝ := aux_decl_372 fr.lam + 1

end Frame

def aux_sym_3429 {aux_sym_1797 : Type*} [Field aux_sym_1797] {V : WeierstrassCurve.Affine aux_sym_1797} : V.Point → aux_sym_1797
  | .zero => 0
  | .some _ y _ => y

def aux_sym_7328 (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance aux_sym_7328.number_field_lem {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (aux_sym_7328 W) := by
  have : FiniteDimensional K (aux_sym_7328 W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (aux_sym_7328 W)).injective
          to_finiteDimensional := Module.Finite.trans K (aux_sym_7328 W) }

theorem Frame.aux_sym_10782 (fr : Frame W) (i : Fin 3) : fr.e i ∈ aux_sym_7328 W :=
  IntermediateField.subset_adjoin _ _ ((mem_rootSet).2
    ⟨Cubic.ne_zero_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial]), fr.root i⟩)

def Frame.aux_sym_5451 (fr : Frame W) : aux_sym_7328 W :=
  ⟨fr.lam, div_mem (sub_mem (fr.aux_sym_10782 2) (fr.aux_sym_10782 0)) (sub_mem (fr.aux_sym_10782 1) (fr.aux_sym_10782 0))⟩

def auxDef_1251 {E : Type*} [Field E] [CharZero E] (x : E) : IntermediateField ℚ E := IntermediateField.adjoin ℚ {x}

def aux_sym_10258 (fr : Frame W) (T : aux_sym_3628 W) : IntermediateField ℚ (AlgebraicClosure K) :=
  IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K (AlgebraicClosure K)) ∪ Set.range fr.e ∪
    {fr.s, fr.auxDef_1484.s, fr.auxDef_4195.s, aux_sym_10735 (fr.aux_sym_283 T), aux_sym_3429 (fr.aux_sym_283 T), aux_sym_10735 (fr.auxDef_1484.aux_sym_283 T), aux_sym_3429 (fr.auxDef_1484.aux_sym_283 T),
      aux_sym_10735 (fr.auxDef_4195.aux_sym_283 T), aux_sym_3429 (fr.auxDef_4195.aux_sym_283 T)})) (AlgebraicClosure K)

end Frames

section AuxNs2209

def AuxNs1940 {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (x y : E) : Prop :=
  Core.numberFieldDef_19 w 2 = 1 ∧ Core.numberFieldDef_19 w x = 1 ∧ Core.numberFieldDef_19 w (1 - x) = 1 ∧ Core.numberFieldDef_19 w (y - x) < 1

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def AuxStruct24 (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def AuxStruct24.left (ι τ : F →+* L) : F →+* AuxStruct24 ι τ :=
  ι.codRestrict (AuxStruct24 ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ AuxStruct24 ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def AuxStruct24.right (ι τ : F →+* L) : F →+* AuxStruct24 ι τ :=
  τ.codRestrict (AuxStruct24 ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ AuxStruct24 ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end AuxNs2209

section AuxNs5464

def AuxNs1802 {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) (T : aux_sym_3628 W) : Prop :=
  0 < N ∧ addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, aux_sym_7594 W σ T ∈ AddSubgroup.zmultiples T

def weierstrassNumberFieldDef_16 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic], Nonempty (Frame W)

def weierstrassNumberFieldCoeffDef : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : aux_sym_3628 W),
    AuxNs1802 W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ i : ℕ,
      (aux_sym_10647 fr.lam (fr.aux_sym_10149 N T n)).coeff i ∈ aux_sym_7328 W

def weierstrassNumberFieldLogDef : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : aux_sym_3628 W),
    AuxNs1802 W N T → ∀ fr : Frame W,
      numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451 ≤
        Real.log (2 * N) + 24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * fr.H + 20 * Real.log (2 * N))

def aux_sym_5369 : Prop := weierstrassNumberFieldCoeffDef ∧ weierstrassNumberFieldLogDef

def aux_sym_4354 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ι : F →+* L),
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (auxDef_1251 lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (AuxStruct24 ι τ)),
          (p : 𝓞 (AuxStruct24 ι τ)) ∈ w.asIdeal ∧ AuxNs1940 w (AuxStruct24.left ι τ lam) (AuxStruct24.right ι τ lam) ∧
          ∀ a : F, Core.numberFieldDef_19 w (AuxStruct24.left ι τ a) ≤ 1 →
            Core.numberFieldDef_19 w (AuxStruct24.right ι τ a - AuxStruct24.left ι τ a) < 1)) ∧
    Real.log |(discr (auxDef_1251 lam) : ℝ)| ≤
      (Module.finrank ℚ (auxDef_1251 lam) : ℝ) ^ 2 *
        ∑ p ∈ (discr (auxDef_1251 lam)).natAbs.primeFactors, Real.log p

def weierstrassNumberFieldFinrankDef_11 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : aux_sym_3628 W),
    AuxNs1802 W N T → ∀ (fr : Frame W) (aux_sym_5781 : ℕ), 1024 ≤ aux_sym_5781 →
      aux_decl_372 fr.lam ≤ (Core.aux_sym_2850 aux_sym_5781 : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.aux_sym_2850 aux_sym_5781 : ℝ) ^ 9 ∨
        numberFieldFinrankLogDef_31 (auxDef_1251 fr.aux_sym_5451) ≤ (Module.finrank ℚ (aux_sym_7328 W) : ℝ) *
          (2 * (Core.aux_sym_2850 aux_sym_5781 : ℝ) + Real.log (6 * N) +
            (Module.finrank ℚ (aux_sym_7328 W) : ℝ) * numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451 +
            (Module.finrank ℚ (aux_sym_7328 W) : ℝ) ^ 3 *
              ((10 * fr.H + 50 * Real.log (6 * N)) / aux_sym_5781 + (Core.aux_sym_2850 aux_sym_5781 : ℝ)))

def aux_sym_10335 : Prop := weierstrassNumberFieldDef_16 → weierstrassNumberFieldLogDef → weierstrassNumberFieldFinrankDef_11 → weierstrassNumberFieldFinrankDef_32

def aux_sym_4995 : Prop := weierstrassNumberFieldFinrankDef_32 → weierstrassNumberFieldFinrankDef_67

end AuxNs5464

end

end aux_sym_8266.F

