import Proofs.Scheme.SchemeNumberFieldMatrix4
import Proofs.NumberField.NumberFieldMatrixRingHom3

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open AuxNs4304 (AuxNs4899 AuxNs257 auxDef_9168)
open aux_sym_9078.aux_sym_7320 (AuxStruct297)

variable {K : aux_decl_563}
abbrev aux_sym_7835 (A : AuxNs6036 K) : SchemeGaloisNs.AuxNs4256 K := ⟨A.X, A.grp, A.proper, A.integral⟩
def aux_sym_7594 (s : AuxNs181 K) : SchemeGaloisNs.AuxNs181 K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, m⟩⟩
variable {A B : AuxNs6036 K} {g g' : ℕ}
def Real (e : aux_sym_335 →+* ℂ) (Φ : aux_sym_2504 A g) : Prop := ∃ F : AuxNs4899 (aux_sym_7835 A) e g, Φ.L.j = F.complex ∧
  (∀ s, (Φ.L.ρ s).map Subtype.val = F.law (aux_sym_7594 s)) ∧
    ∀ (n : ℕ+) (m : AuxNs257 g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom
def aux_sym_2331 {e : aux_sym_335 →+* ℂ} (F : AuxNs4899 (aux_sym_7835 A) e g) (F' : AuxNs4899 (aux_sym_7835 B) e g')
    (φ : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ SchemeGaloisNs.AuxStruct92 (aux_sym_7835 B)) (a : Matrix (AuxNs257 g') (AuxNs257 g) ℤ) : Prop :=
  ∀ P (x : AuxNs257 g → ℝ), SchemeGaloisNs.aux_sym_3628.map (aux_sym_7835 A) e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
    SchemeGaloisNs.aux_sym_3628.map (aux_sym_7835 B) e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((aux_sym_364 ℝ a *ᵥ x) i : ℂ))

def auxDef_12162 : Prop := aux_sym_384 fun A _ => ∀ e, ∃ Φ : aux_sym_2504 A A.aux_decl_432, Real e Φ
def auxDef_4762 : Prop := ∀ (K : aux_decl_563) [NumberField K], ∃ χ, ∀ (A : AuxNs6036 K) e g (Φ : aux_sym_2504 A g), Real e Φ → aux_sym_7951 χ Φ.L
def aux_sym_556 : Prop := aux_sym_384 fun A B => ∀ e g g' (F : AuxNs4899 (aux_sym_7835 A) e g) (F' : AuxNs4899 (aux_sym_7835 B) e g'),
  (∀ a, aux_sym_364 ℝ a * F.complex = F'.complex * aux_sym_364 ℝ a → ∃ φ, auxDef_9168 φ ∧ aux_sym_2331 F F' φ a) ∧
    ∀ φ, auxDef_9168 φ → ∃ a, aux_sym_364 ℝ a * F.complex = F'.complex * aux_sym_364 ℝ a ∧ aux_sym_2331 F F' φ a
def auxDef_12972 : Prop := aux_sym_384 fun A B => ∀ e g g' (Φ : aux_sym_2504 A g) (Φ' : aux_sym_2504 B g'), Real e Φ → Real e Φ' → aux_sym_5787 Φ.L Φ'.L
def auxDef_9780 : Prop := aux_sym_384 fun A B => ∀ e g g' (Φ : aux_sym_2504 A g) (Φ' : aux_sym_2504 B g'), Real e Φ → Real e Φ' →
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)
def auxDef_8893 : Prop := aux_sym_384 fun A B => ∀ e g g' (Φ : aux_sym_2504 A g) (Φ' : aux_sym_2504 B g') u u', Real e Φ → Real e Φ' → auxDef_12998 u → auxDef_12998 u' →
  Dual (Φ.up u) (Φ'.up u') (Hom Φ.L Φ'.L ⊥)
def finrankDef_71 : Prop := aux_sym_384 fun {K} _ A _ => ∀ e g (Φ : aux_sym_2504 A g) R, Real e Φ → aux_sym_3620.aux_sym_6058 R → g ≤ R → ∃ k : AuxStruct297,
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ aux_sym_3620.E 1 R * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
    ∀ k', k ≤ k' → ∀ r : aux_sym_4831 k' →* AuxNs181 K, AuxNs451 e r → aux_sym_7954 k' (Φ.L.aux_sym_254 r)
def auxDef_6681 : Prop := aux_sym_384 fun {K} _ A _ => ∀ σ, (∃ e : aux_sym_335 →+* ℂ, e.comp (algebraMap K _) = σ) ∧ (∃ Λ, A.ringHomComplexDerivDef σ Λ) ∧
  ∀ e g (Φ : aux_sym_2504 A g) Λ, Real e Φ → A.ringHomComplexDerivDef (e.comp (algebraMap K _)) Λ → ∃ P, AuxNs146 Λ P Φ.L.j

end aux_sym_9716
