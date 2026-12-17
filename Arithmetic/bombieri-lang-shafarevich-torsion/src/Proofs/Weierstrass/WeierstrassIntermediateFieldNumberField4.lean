import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Polynomial.PolyMatrixDet13
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly16
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank5
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3
import Proofs.Weierstrass.WeierstrassNumberFieldPoly4
import Proofs.NumberField.NumberFieldMvpolyPoly17
import Proofs.Weierstrass.WeierstrassPolyMatrix2
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField
import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldEq
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField6
import Proofs.Weierstrass.WeierstrassPolyMatrixIff
import Proofs.Weierstrass.WeierstrassPolyAlgHom4
import Proofs.Polynomial.PolyMatrixSubmodule2
import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep
import Proofs.Weierstrass.WeierstrassMod2
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField2
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe10
import Proofs.General.AuxLemmas41

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G

open WeierstrassCurve.Affine

noncomputable section

def aux_decl_699 (σ : ℂ →+* ℂ) (l : ℂ) :
    (aux_sym_8266.aux_sym_7379 l).toAffine.Point →+ (aux_sym_8266.aux_sym_7379 (σ l)).toAffine.Point :=
  Classical.choose (aux_sym_8266.C.aux_lem_3361 ℂ ℂ σ l)

theorem injective_of_ring_hom_complex_lem (σ : ℂ →+* ℂ) (l : ℂ) : Function.Injective (aux_decl_699 σ l) :=
  (Classical.choose_spec (aux_sym_8266.C.aux_lem_3361 ℂ ℂ σ l)).1

theorem eq_of_ring_hom_complex_lem_103 (σ : ℂ →+* ℂ) (l x y : ℂ) (h : (aux_sym_8266.aux_sym_7379 l).toAffine.Nonsingular x y) :
    ∃ h' : (aux_sym_8266.aux_sym_7379 (σ l)).toAffine.Nonsingular (σ x) (σ y),
      aux_decl_699 σ l (.some x y h) = .some (σ x) (σ y) h' :=
  (Classical.choose_spec (aux_sym_8266.C.aux_lem_3361 ℂ ℂ σ l)).2 x y h

def ringHomComplexDef_13 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (aux_sym_8266.aux_sym_7379 l).toAffine.Point) :
    (aux_sym_8266.aux_sym_7379 l).toAffine.Point :=
  cast (congrArg (fun m : ℂ => (aux_sym_8266.aux_sym_7379 m).toAffine.Point) h) (aux_decl_699 σ l P)

def complexDef_307 (L : PeriodPair) (l z : ℂ) : (aux_sym_8266.aux_sym_7379 l).toAffine.Point :=
  aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L (aux_sym_8266.aux_decl_67 l) (aux_sym_8266.aux_sym_7379 l) z

def complexDef_321 (L L' : PeriodPair) (w : ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def weierstrassRingHomComplexDef_6 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) : Prop :=
  ∀ l' : AlgebraicClosure K, aux_sym_8266.aux_sym_6392.weierstrassDef_63 W l' →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair),
      aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 (ι l')) = aux_sym_8266.f (ι l') →
        ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n

def aux_sym_8729 (A : ℝ) (B d : ℕ) : ℝ :=
  6 * aux_sym_8266.auxDef_1228 ^ 2 * (2 * aux_sym_8266.auxDef_8749 * (aux_sym_8266.aux_sym_2312 A B (6 * d) : ℝ) ^ (aux_sym_8266.aux_sym_5336 + 2)) ^ (2 * aux_sym_8266.auxDef_8749)

def aux_sym_5471 (A : ℝ) (B d : ℕ) (C : ℝ) : ℝ :=
  (8 * (72 * (d : ℝ)) * (aux_sym_8266.aux_sym_2312 A B (72 * d) : ℝ) ^ aux_sym_8266.aux_sym_5336 + C) ^ 4

def auxDef_12234 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (l : ℂ) (L aux_sym_899 : PeriodPair),
    aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l → aux_sym_8266.aux_sym_6392.aux_sym_1134 aux_sym_899 (aux_sym_8266.aux_decl_67 (σ l)) = aux_sym_8266.f (σ l) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice →
    ∀ L' : PeriodPair, complexDef_321 L L' w →
    ∀ w'' : ℂ, complexDef_307 aux_sym_899 (σ l) w'' = aux_decl_699 σ l (complexDef_307 L l w) →
    ∀ L'' : PeriodPair, complexDef_321 aux_sym_899 L'' w'' →
      L''.g₂ = σ L'.g₂ ∧ L''.g₃ = σ L'.g₃

def auxDef_12186 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), complexDef_349 N x y → complexDef_349 N (σ x) (σ y)

def auxDef_6006 : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), IsAlgebraic ℚ l → aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, complexDef_321 L L' w →
      IsAlgebraic ℚ L'.g₂ ∧ IsAlgebraic ℚ L'.g₃

def aux_sym_10825 : Prop := auxDef_12234 ∧ auxDef_12186 ∧ auxDef_6006

def AuxNs222 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F, (l : ℂ) ≠ 0 → (l : ℂ) ≠ 1 →
    ∀ (T : (aux_sym_8266.aux_sym_7379 (l : ℂ)).toAffine.Point) (N : ℕ), 1 ≤ N → addOrderOf T = N →
      (∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          ringHomComplexDef_13 σ (l : ℂ) (hF (l : ℂ) l.2) T ∈ AddSubgroup.zmultiples T) →
        aux_sym_8266.weierstrassAlgHomDef_3 (aux_sym_8266.aux_sym_7379 l) N

def intermediateFieldFinrankComplexDef_6 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x ∈ F,
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ = x ∧
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ l ∈ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 6 * Module.finrank ℚ F

def intermediateFieldRingHomComplexDef_2 : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l : ℂ) (hl : l ∈ F) (L : PeriodPair),
    aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l →
    (∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, complexDef_321 L L' w →
      aux_sym_1422.P.aux_sym_3518 L' ∈ F →
        ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          ringHomComplexDef_13 σ l (hF l hl) (complexDef_307 L l w) ∈ AddSubgroup.zmultiples (complexDef_307 L l w)

def weierstrassAlgHomDef_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l' : AlgebraicClosure K), aux_sym_8266.aux_sym_6392.weierstrassDef_63 W l' →
      (aux_sym_8266.aux_sym_7379 l').c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l').Δ = algebraMap K (AlgebraicClosure K) W.j

def intermediateFieldComplexDef_7 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F,
    ¬ complexDef_637 ((aux_sym_8266.aux_sym_7379 (l : ℂ)).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 (l : ℂ)).Δ) → weierstrassRingHomComplexDef_6 (aux_sym_8266.aux_sym_7379 l)

def weierstrassNumberFieldFinrankDef_79 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), aux_sym_8266.aux_sym_6392.weierstrassDef_63 W l → weierstrassRingHomComplexDef_6 W → aux_sym_8266.weierstrassAlgHomDef_3 W N →
      N ≤ aux_sym_8266.aux_sym_6392.logDef_26 (Module.finrank ℚ K) (aux_sym_8266.aux_decl_372 l) N ^ 90

def weierstrassNumberFieldFinrankDef_55 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      weierstrassRingHomComplexDef_6 W → aux_sym_8266.weierstrassAlgHomDef_3 W N →
        (N : ℝ) ≤ 6 * aux_sym_8266.auxDef_1228 ^ 2 *
          (2 * aux_sym_8266.auxDef_8749 * (aux_sym_8266.aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) ^ (aux_sym_8266.aux_sym_5336 + 2)) ^ (2 * aux_sym_8266.auxDef_8749)

def aux_sym_8878 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      ∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ complexDef_637 x → complexDef_349 N x y →
        (N : ℝ) ≤ aux_sym_8729 A B (Module.finrank ℚ F)

def intermediateFieldFinrankComplexDef_4 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ (τ : ℂ) (a b c : ℤ), τ ∈ AuxNs14 → 0 < a →
    (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 → aux_sym_5590 τ ∈ F →
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 12 * Module.finrank ℚ F ∧ aux_sym_5590 ((a : ℂ) * τ) ∈ F' ∧
          ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ)

def intermediateFieldRingHomComplexDef : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l β : ℂ) (hl : l ∈ F), β ∈ F → β ≠ 0 →
    ∀ L : PeriodPair, aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∀ w : ℂ, (∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice) →
      ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
        ringHomComplexDef_13 σ l (hF l hl) (complexDef_307 L l w) ∈ AddSubgroup.zmultiples (complexDef_307 L l w)

def intermediateFieldFinrankComplexDef_8 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ aux_sym_849 : IntermediateField ℚ ℂ, FiniteDimensional ℚ aux_sym_849 → ∀ (h_step_23458 : ℂ) (b c : ℤ), h_step_23458 ∈ AuxNs14 →
      h_step_23458 ^ 2 + (b : ℂ) * h_step_23458 + (c : ℂ) = 0 → aux_sym_5590 h_step_23458 ∈ aux_sym_849 →
      (∃ r ∈ aux_sym_849, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) →
        ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
          (8 * (6 * (Module.finrank ℚ aux_sym_849 : ℝ)) *
            (aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ aux_sym_849) : ℝ) ^ aux_sym_8266.aux_sym_5336 + C) ^ 4

def aux_sym_2249 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : ℂ, x ∈ F → complexDef_637 x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ aux_sym_5471 A B (Module.finrank ℚ F) C ∧ complexDef_349 N x x

def auxDef_4431 : Prop := aux_sym_8878 → aux_sym_2249 → aux_sym_1422.aux_sym_2277

def auxDef_5561 : Prop :=
  aux_sym_10825 ∧ AuxNs222 ∧ intermediateFieldFinrankComplexDef_6 ∧ intermediateFieldRingHomComplexDef_2 ∧ weierstrassAlgHomDef_4 ∧ intermediateFieldComplexDef_7 ∧ weierstrassNumberFieldFinrankDef_79 ∧ weierstrassNumberFieldFinrankDef_55 ∧ aux_sym_8878 ∧
    intermediateFieldFinrankComplexDef_4 ∧ intermediateFieldRingHomComplexDef ∧ intermediateFieldFinrankComplexDef_8 ∧ aux_sym_2249 ∧ auxDef_4431

def auxDef_3989 : Prop := aux_sym_1422.C.aux_sym_4746 → aux_sym_1422.P.aux_sym_6704 → aux_sym_1422.P.aux_sym_8014 → aux_sym_1422.J.aux_sym_3765 → auxDef_5561

theorem aux_lem_10988 (L : PeriodPair) : complexDef_321 L L 0 := fun z =>
  ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨k, hk⟩ => by simpa using hk⟩

theorem ring_hom_complex_lem_5 (N : ℕ) (x y : ℂ) (h : complexDef_349 N x y) :
    complexDef_349 N ((RingHom.id ℂ) x) ((RingHom.id ℂ) y) := h

theorem eq_zero_of_ring_hom_complex_lem_7 (σ : ℂ →+* ℂ) (l : ℂ) : aux_decl_699 σ l 0 = 0 := map_zero _

theorem aux_le_lem_9165 (A : ℝ) (B d : ℕ) (C : ℝ) : 0 ≤ aux_sym_5471 A B d C := by
  unfold aux_sym_5471
  positivity

end

end aux_sym_1422.G
