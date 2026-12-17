import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHom3
import Proofs.Scheme.SchemeMvpolyIdealEq
import Proofs.Scheme.SchemeIntermediateFieldMvpolyEqZero
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open AlgebraicGeometry NumberField AuxNs4886 AuxNs1944 AuxNs372 aux_sym_1701 MvPolynomial

def auxDef_7796 {K : Type} [Field K] (A : AuxNs6036 K) : Prop := ∃ 𝒩 : AuxNs4412 A (𝓞 K), IsProper 𝒩.hom

def AuxNs1536 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
  (A : AuxNs6036 K), auxDef_7796 A → ∃ (A' : AuxNs6036 L) (ψ : A.auxDef_212 →+* A'.auxDef_212),
    IsCompositumInternal a (algebraMap K _) (algebraMap L _) ψ ∧ auxDef_7796 A'

def AuxNs3683 : Prop := ∀ (K : AuxStruct297) [NumberField K], (∃ A : AuxNs6036 K, A.dim = 0 ∧ auxDef_7796 A) ∧
  ∀ A B : AuxNs6036 K, auxDef_7796 A → auxDef_7796 B →
    ∃ C : AuxNs6036 K, C.dim = A.dim + B.dim ∧ auxDef_7796 C

def AuxNs1102 : Prop := ∀ (W : WeierstrassCurve.Projective aux_sym_4014) [W.IsElliptic] (x : W.Point → Fin 3 → aux_sym_4014),
  (∀ P, P.point = ⟦x P⟧) →
    AuxNs263 (RingHom.id aux_sym_4014) (fun (a : W.Point × W.Point) (j : Fin 2) => x (![a.1, a.2] j)) fun a => x (a.1 - a.2)

def AuxNs3014 : Prop := ∀ (W : WeierstrassCurve.Projective aux_sym_4014) [W.IsElliptic], Prime W.polynomial ∧
  (∀ p : MvPolynomial (Fin 3) aux_sym_4014, (∀ y, W.Equation y → eval y p = 0) → W.polynomial ∣ p) ∧
  (∀ y, y ≠ 0 → W.Equation y → W.Nonsingular y) ∧ Nat.card {P : W.Point // 2 • P = 0} = 4

def aux_decl_850 {K : AuxStruct297} (A : AuxNs4256 K) (c : AuxStruct9 A.X (Fin 3)) (f : MvPolynomial (Fin 3) K) : Prop :=
  ∀ (R : Type) [CommRing R] (e : K →+* R) (y : Fin 3 → R), (∃ j, IsUnit (y j)) →
    ((∃ P : aux_sym_3628 A e, c.aux_sym_6738 P.aux_decl_92 y) ↔ eval₂ e y f = 0)

def AuxNs5699 : Prop := AuxNs1102 → AuxNs3014 → ∀ (K : AuxStruct297) [NumberField K] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic], ∃ (A : AuxNs4256 K) (c : AuxStruct9 A.X (Fin 3)), AuxNs372.dim A = 1 ∧ aux_decl_850 A c W.polynomial

def AuxNs1477 : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (W : WeierstrassCurve.Projective O)
  (k : Fin 3) (φ : MvPolynomial (Fin 3) O →ₐ[O] B), IsUnit W.Δ → Function.Surjective φ →
    RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} → Algebra.Smooth O B

def AuxNs1011 : Prop := AuxNs1477 → ∀ (K : AuxStruct297) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : AuxNs4256 K)
  (c : AuxStruct9 A.X (Fin 3)), IsUnit W.Δ → aux_decl_850 A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    auxDef_7796 (⟨A.X, A.grp, A.proper, A.integral⟩ : AuxNs6036 K)

def AuxNs3745 : Prop := AuxNs1536 → AuxNs3683 → AuxNs1102 → AuxNs3014 → AuxNs5699 → AuxNs1477 →
  AuxNs1011 → intermediateFieldNumberFieldRingHomDef_6

end aux_sym_5167.aux_sym_6953.Dual
