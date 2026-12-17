import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField
import Proofs.NumberField.NumberFieldPlaceFinrank19

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem aux_eq_lem_5834 {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) : G.aux_sym_3975 (aux_sym_2737 l C) = V.auxDef_13820 l C := by
  funext i
  fin_cases i <;> rfl

def weierstrassNumberFieldFinrankDef_18 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    Module.finrank ℚ (aux_sym_7328 W) ≤ 6 * Module.finrank ℚ K

def weierstrassNumberFieldPolyDef : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : aux_sym_3628 W),
    AuxNs1802 W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ g : Polynomial (AlgebraicClosure K),
      (∀ i, g.coeff i ∈ aux_sym_7328 W) → (∑ᶠ S ∈ auxDef_8330 fr.lam (fr.aux_sym_10149 N T n), g.eval (aux_sym_10735 S)) ∈ aux_sym_7328 W

def galoisNumberFieldRingHomDef_2 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (lam : E) (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ι : E →+* L) (p : ℕ), p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (auxDef_1251 lam) →
      (∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
          (Core.numberFieldDef_19 v (ι lam) ≠ 1 ∨ Core.numberFieldDef_19 v (1 - ι lam) ≠ 1)) ∨
      (∃ s : L ≃+* L, s (ι lam) ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal ∧
          AuxNs1940 w (ι lam) (s (ι lam)) ∧ ∀ a : L, Core.numberFieldDef_19 w a ≤ 1 → Core.numberFieldDef_19 w (s a - a) < 1)

def ringHomDef_29 : Prop :=
  ∀ (aux_sym_1797 h_step_41886 : Type) [Field aux_sym_1797] [Field h_step_41886] [CharZero aux_sym_1797] [CharZero h_step_41886] [DecidableEq aux_sym_1797]
    [DecidableEq h_step_41886] (φ : aux_sym_1797 →+* h_step_41886) (l : aux_sym_1797)
    (m : (aux_sym_7379 l).toAffine.Point →+ (aux_sym_7379 (φ l)).toAffine.Point),
    (∀ (x y : aux_sym_1797) (h : (aux_sym_7379 l).toAffine.Nonsingular x y),
        ∃ h' : (aux_sym_7379 (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C],
      aux_sym_61 (φ l) (C.map m) = aux_sym_61 l C ∧ (∀ i, aux_sym_2737 (φ l) (C.map m) i = φ (aux_sym_2737 l C i)) ∧
        aux_sym_10647 (φ l) (C.map m) = (aux_sym_10647 l C).map φ ∧ V.aux_sym_9676 (φ l) (C.map m) = φ (V.aux_sym_9676 l C)

def ringHomDef_98 : Prop :=
  ∀ (aux_sym_1797 h_step_41886 : Type) [Field aux_sym_1797] [Field h_step_41886] [CharZero aux_sym_1797] [CharZero h_step_41886] [DecidableEq aux_sym_1797]
    [DecidableEq h_step_41886] (φ : aux_sym_1797 →+* h_step_41886) (l : aux_sym_1797)
    (m : (aux_sym_7379 l).toAffine.Point →+ (aux_sym_7379 (φ l)).toAffine.Point),
    (∀ (x y : aux_sym_1797) (h : (aux_sym_7379 l).toAffine.Nonsingular x y),
        ∃ h' : (aux_sym_7379 (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C],
      (aux_sym_61 (φ l) (C.map m) = aux_sym_61 l C ∧ (∀ i, aux_sym_2737 (φ l) (C.map m) i = φ (aux_sym_2737 l C i)) ∧
        aux_sym_10647 (φ l) (C.map m) = (aux_sym_10647 l C).map φ ∧ V.aux_sym_9676 (φ l) (C.map m) = φ (V.aux_sym_9676 l C)) ∧
      aux_sym_10903 (φ l) (C.map m) = φ (aux_sym_10903 l C) ∧ aux_decl_162 (φ l) (C.map m) = φ (aux_decl_162 l C) ∧
        aux_decl_177 (φ l) (C.map m) = φ (aux_decl_177 l C) ∧ g (φ l) (C.map m) = (g l C).map φ

open Classical in
def weierstrassGaloisNumberFieldDef : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : aux_sym_3628 W),
    AuxNs1802 W N T → ∀ fr : Frame W,
      NumberField (aux_sym_10258 fr T) ∧ IsGalois ℚ (aux_sym_10258 fr T) ∧ (∀ x ∈ aux_sym_7328 W, x ∈ aux_sym_10258 fr T) ∧
      ∀ fr' ∈ ({fr, fr.auxDef_1484, fr.auxDef_4195} : Set (Frame W)),
        ∃ (hl : fr'.lam ∈ aux_sym_10258 fr T) (aux_sym_2321 : (aux_sym_7379 (⟨fr'.lam, hl⟩ : aux_sym_10258 fr T)).toAffine.Point),
          addOrderOf aux_sym_2321 = N ∧ ((aux_sym_10735 aux_sym_2321 : aux_sym_10258 fr T) : AlgebraicClosure K) = aux_sym_10735 (fr'.aux_sym_283 T) ∧
            ((aux_sym_3429 aux_sym_2321 : aux_sym_10258 fr T) : AlgebraicClosure K) = aux_sym_3429 (fr'.aux_sym_283 T)

def auxDef_5500 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : aux_sym_3628 W),
    AuxNs1802 W N T → ∀ fr : Frame W, ∀ fr' ∈ ({fr, fr.auxDef_1484, fr.auxDef_4195} : Set (Frame W)),
      ∀ v : HeightOneSpectrum (𝓞 (aux_sym_7328 W)), Core.numberFieldDef_19 v (2 * (N : aux_sym_7328 W)) = 1 →
        Core.numberFieldDef_19 v fr'.aux_sym_5451 < 1 →
        ∃ α : ℕ, α ∣ N ∧ V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α) ≠ 0 ∧ ∃ hγ : V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α) ∈ aux_sym_7328 W,
          Core.numberFieldDef_19 v (⟨V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α), hγ⟩ : aux_sym_7328 W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            aux_decl_372 (V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α)) ≤ 2 * aux_decl_372 fr'.lam + 20 * Real.log (2 * N)

def auxDef_3733 : Prop :=
  auxDef_5500 → G.numberFieldPlaceLogDef_9 → G.AuxNs5460 → G.numberFieldFinrankIdealDef_23 → G.numberFieldFinrankIdealDef_16 → G.numberFieldPlaceDef_2 → G.numberFieldIdealPrimeDef → G.logDef_9 → weierstrassNumberFieldLogDef

def weierstrassNumberFieldFinrankDef_20 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : aux_sym_3628 W),
    AuxNs1802 W N T → 5 ≤ N → ∀ (fr : Frame W) (aux_sym_5781 : ℕ), 1024 ≤ aux_sym_5781 →
      aux_decl_372 fr.lam ≤ (Core.aux_sym_2850 aux_sym_5781 : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.aux_sym_2850 aux_sym_5781 : ℝ) ^ 9 ∨
        ∀ Ps : Finset ℕ,
          (∀ p ∈ Ps, p.Prime ∧ Core.aux_sym_2850 aux_sym_5781 < p ∧ ¬ p ∣ 6 * N ∧ (p : ℤ) ∣ discr (auxDef_1251 fr.aux_sym_5451) ∧
            ∀ v : HeightOneSpectrum (𝓞 (aux_sym_7328 W)), (p : 𝓞 (aux_sym_7328 W)) ∈ v.asIdeal →
              v.valuation (aux_sym_7328 W) fr.aux_sym_5451 = 1 ∧ v.valuation (aux_sym_7328 W) (1 - fr.aux_sym_5451) = 1) →
          ∑ p ∈ Ps, Real.log p ≤ (Module.finrank ℚ (aux_sym_7328 W) : ℝ) ^ 3 *
            ((10 * fr.H + 50 * Real.log (6 * N)) / aux_sym_5781 + (Core.aux_sym_2850 aux_sym_5781 : ℝ))

def aux_sym_934 : Prop := weierstrassNumberFieldFinrankDef_20 → aux_sym_4354 → weierstrassGaloisNumberFieldDef → G.numberFieldFinrankIdealDef_23 → G.numberFieldIdealPrimeDef → weierstrassNumberFieldFinrankDef_11

def weierstrassNumberFieldFinrankDef_7 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → numberFieldFinrankDef_51 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : aux_sym_3628 W),
      AuxNs1802 W N T → aux_sym_2312 A B (Module.finrank ℚ K) ^ aux_sym_5336 < N → ∀ fr : Frame W,
        fr.H ≤ (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) * (Core.aux_sym_2850 (aux_sym_2312 A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

def auxDef_4754 : Prop := weierstrassNumberFieldFinrankDef_18 → G.numberFieldFinrankRingHomDef_30 → G.numberFieldFinrankIdealDef_23 → weierstrassNumberFieldLogDef → weierstrassNumberFieldFinrankDef_11 → weierstrassNumberFieldFinrankDef_7

def auxDef_2504 : Prop := G.aux_sym_5196 → weierstrassNumberFieldFinrankDef_7 → weierstrassNumberFieldFinrankDef_32

end

end aux_sym_8266.F
