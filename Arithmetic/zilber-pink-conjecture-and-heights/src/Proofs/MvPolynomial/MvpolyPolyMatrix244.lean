import Proofs.Matrix.MatrixDetRingHom40
import Proofs.Matrix.MatrixRingHomSubring5
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly162

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix
open Lie (AuxNs120)

def auxDef_8135 : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), AuxNs4262 p R →
  (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) → ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B →
  (p : B) ∈ I → ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (t i) = τ i
def aux_sym_10863 : Prop := ∀ n l (H : aux_sym_7836.AuxNs4060 n l), aux_sym_5566.Std H → ∃ N : ℕ, 0 < N ∧ (∀ g : aux_sym_5046 n ℂ, AuxNs120 H.L g → g ^ N ∈ aux_sym_5566.G H ⊤ ⊤ ∧
  ∀ k ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ aux_sym_5566.G H ⊤ ⊤) ∧
  ∃ cl : aux_sym_5046 n ℂ → Fin N, ∀ g g', AuxNs120 H.L g → AuxNs120 H.L g' → cl g = cl g' → g * g'⁻¹ ∈ aux_sym_5566.G H ⊤ ⊤
def complexDef_259 : Prop := ∀ n (L : MatrixSumStruct n) (α : aux_sym_5046 n ℚ) (N : ℕ), (aux_sym_9261 L ℚ).det ≠ 0 → AuxNs120 L α → 0 < N →
  (∀ i j, ((α - 1) i j / 3).den.Coprime 3) → ∃ s u : aux_sym_5046 n ℂ, AuxNs120 L s ∧ AuxNs120 L u ∧ AuxNs6498.aux_decl_38 α = s ^ N * u ^ N ∧
    ∀ W : Submodule ℂ (aux_sym_3583 n ℂ), (∀ x, ∀ y ∈ W, ad L ℂ x *ᵥ y ∈ W) → (∀ y ∈ W, AuxNs6498.aux_decl_38 α *ᵥ y ∈ W) → ∀ y ∈ W, s *ᵥ y ∈ W ∧ u *ᵥ y ∈ W
def auxDef_10840 : Prop := ∀ n (L : MatrixSumStruct n), (aux_sym_9261 L ℚ).det ≠ 0 → ∃ c : ℕ, 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : aux_sym_3583 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : aux_sym_3583 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
def auxDef_11254 : Prop := auxDef_10235 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : AuxStruct76 _ m' R') (η : R' →+* R) Γ,
  a'.AuxNs149 p H μ Λ → auxDef_3608 H Λ Γ → AuxNs6441 H μ Γ → (∀ i, derivationRingHomSumDef H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) (x : R →+* A) y,
    aux_sym_6279 p I π → AuxNs462 (Ideal.span {π}) (x.comp η) y → ∃ x', AuxNs462 (Ideal.span {π}) x x' ∧ x'.comp η = y
def auxDef_13442 : Prop := ∀ (D : AuxStruct54) 𝔱, Top.auxDef_13952 D → AuxNs6498.aux_sym_6058 D D.y₀ 𝔱 → E.AuxStruct65 D ∧ ∃ (l : ℕ) (H : aux_sym_7836.AuxNs4060 D.n l) (P : aux_sym_5046 D.n ℂ), aux_sym_5566.Std H ∧
  IsUnit P ∧ (∀ i j, IsAlgebraic ℚ (P i j)) ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, aux_sym_5566.AuxStruct67 H x → P *ᵥ x ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 𝔱 : Set (aux_sym_3583 D.n ℝ)))
def submoduleComplexDef_9 : Prop := ∀ (D : AuxStruct54) 𝔱, Top.auxDef_13952 D → AuxNs6498.aux_sym_6058 D D.y₀ 𝔱 → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (e : Loc p), c < p →
  e.v.σ ζ = ζ → (∀ h ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 𝔱 : Set (aux_sym_3583 D.n ℝ))), (∀ (x : aux_sym_3583 D.n ℂ) (l : ℂ), x ≠ 0 →
    ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', AuxNs6498.AuxNs104 e.w 𝔱 3 h δ') → coprimeDef_7 D p
def auxDef_8555 : Prop := aux_sym_5566.auxDef_3761 → aux_sym_5566.auxDef_11238 → aux_sym_10863
def auxDef_8595 : Prop := aux_sym_5566.auxDef_5027 → complexDef_259
def auxDef_6902 : Prop := aux_sym_5566.auxDef_5027 → auxDef_10840
def auxDef_3695 : Prop := aux_sym_5566.auxDef_3761 → aux_sym_5566.auxDef_10264 → aux_sym_1345 → auxDef_9725 → AuxNs2885 → auxDef_11254
def auxDef_1513 : Prop := aux_sym_5566.auxDef_3761 → aux_sym_5566.auxDef_11238 → aux_sym_5566.subringDef_31 → E.auxDef_6171 → aux_sym_2902.auxDef_4475 → auxDef_6781 → auxDef_13442 → submoduleComplexDef_9
end aux_sym_6671.aux_sym_4504
