import Proofs.Complex.PrimeComplex3
import Proofs.Polynomial.PolyMatrixLinearMapEq2
import Proofs.Polynomial.PolyMatrixTrace11
import Proofs.Padic.PadicMatrixSubmodule6
import Proofs.Polynomial.PolyMatrixSubmoduleEq20
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe18

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix aux_sym_3199
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
open E (AuxStruct297)

section
variable {D : AuxStruct54} {g : ℕ} (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ) (τ : aux_sym_3628 g) (i : AuxNs196 g ℚ)
abbrev aux_sym_1863 : Subalgebra ℚ (AuxNs196 g ℚ) := Algebra.adjoin ℚ (insert i (ρ '' U))
abbrev aux_sym_4879 : Subalgebra ℚ (AuxNs196 g ℚ) := Subalgebra.centralizer ℚ (insert i (ρ '' U))
abbrev AuxNs4682 (K : Type) [Field K] [CharZero K] : Submodule K (aux_sym_3583 D.n K) :=
  Submodule.span K ((fun (x : aux_sym_3583 D.n ℚ) j => (x j : K)) '' U)
def aux_sym_4881 (m l : ℕ) [Fact l.Prime] : Set (AuxNs196 g ℚ_[l]) := insert (aux_sym_4055 _ i)
  ((fun x => (m : ℚ_[l]) • aux_sym_6249 ρ _ x) '' {x ∈ AuxNs4682 U ℚ_[l] | ∀ j, x j ∈ PadicInt.subring l})
structure aux_sym_3135 : Prop where
  dA : ∃ b b' : aux_sym_6975 g × aux_sym_6975 g → AuxNs196 g ℚ, aux_sym_574 (aux_sym_1863 U ρ i).toSubmodule b b'
  aux_sym_6050 : ∀ a ∈ aux_sym_4879 U ρ i, (∀ c ∈ aux_sym_4879 U ρ i, (a * c).trace = 0) → a = 0
  aux_sym_519 : ∀ b ∈ aux_sym_4879 U ρ i, aux_sym_4055 ℝ b * aux_sym_822 τ = aux_sym_822 τ * aux_sym_4055 ℝ b ∧ aux_sym_92 b ∈ aux_sym_4879 U ρ i
  aux_sym_7356 : ∀ (m l : ℕ) [Fact l.Prime], 0 < m → Algebra.adjoin ℚ_[l] (aux_sym_4881 U ρ i m l) = aux_sym_5053 ℚ_[l] (aux_sym_1863 U ρ i)
structure AuxStruct77 (m M : ℕ) : Prop where
  un : aux_sym_3254 y U ρ τ i
  pos : 0 < m
  int : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ aux_sym_4881 U ρ i m l, x ∈ padicMatrixSubringDef l
  aux_sym_8494 : ∀ (l : ℕ) [Fact l.Prime], l ∣ M → ∀ ⦃x⦄, x ∈ aux_sym_7932 (aux_sym_4881 U ρ i m l) → x ∈ padicMatrixSubringDef l
structure aux_sym_8668 where
  τ : aux_sym_3628 g
  ρ' : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ
  γ : (AuxNs196 g ℚ)ˣ
  V : ∀ (l : ℕ) [Fact l.Prime], (AuxNs196 g ℚ_[l])ˣ
  w : ∀ (l : ℕ) [Fact l.Prime], (aux_sym_5046 D.n ℚ_[l])ˣ
  re : Real D U ρ' y τ
  en : ∀ b ∈ aux_sym_4879 U ρ i, aux_sym_4055 ℝ (γ.1 * b * γ⁻¹.1) * aux_sym_822 τ = aux_sym_822 τ * aux_sym_4055 ℝ (γ.1 * b * γ⁻¹.1) ∧
    aux_sym_92 (γ.1 * b * γ⁻¹.1) = γ.1 * aux_sym_92 b * γ⁻¹.1
  int : ∀ (l : ℕ) [Fact l.Prime], ((V l).1 ∈ padicMatrixSubringDef l ∧ (V l)⁻¹.1 ∈ padicMatrixSubringDef l) ∧ (w l).1 ∈ padicMatrixSubringDef l ∧ (w l)⁻¹.1 ∈ padicMatrixSubringDef l
  vb : ∀ (l : ℕ) [Fact l.Prime], ∀ b ∈ aux_sym_4879 U ρ i, (V l).1 * aux_sym_4055 _ b = aux_sym_4055 _ (γ.1 * b * γ⁻¹.1) * (V l).1
  aux_sym_10462 : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ AuxNs4682 U ℚ_[l], ((w l).1 *ᵥ x ∈ AuxNs4682 U ℚ_[l] ∧ (w l)⁻¹.1 *ᵥ x ∈ AuxNs4682 U ℚ_[l]) ∧
    (V l).1 * aux_sym_6249 ρ _ x = aux_sym_6249 ρ' _ ((w l).1 *ᵥ x) * (V l).1
def complexDef_86 (r : ℕ) : Prop := ∀ a ∈ aux_sym_9224 (aux_sym_1863 U ρ i), ∀ z ∈ spectrum ℂ (aux_sym_4055 ℂ a), AuxNs4222 r z
variable {y U ρ i} (c₁ c₂ : aux_sym_8668 y U ρ i)
def AuxNs1221 {K : Type} [Field K] [CharZero K] (φ : AuxNs196 g K) : Prop := (∀ x ∈ U, φ * aux_sym_4055 K (c₁.ρ' x) = aux_sym_4055 K (c₂.ρ' x) * φ) ∧
  ∀ b ∈ aux_sym_4879 U ρ i, φ * aux_sym_4055 K (c₁.γ.1 * b * c₁.γ⁻¹.1) = aux_sym_4055 K (c₂.γ.1 * b * c₂.γ⁻¹.1) * φ
def AuxNs61 (T φ : AuxNs196 g ℚ) : Prop := AuxNs1221 c₁ c₂ φ ∧ ∀ ψ, AuxNs1221 c₂ c₁ ψ → (ψ * φ).trace = (ψ * T).trace
def primeDef_168 (l : ℕ) [Fact l.Prime] : Prop := ∃ χ : (AuxNs196 g ℚ_[l])ˣ, AuxNs1221 c₁ c₂ χ.1 ∧ χ.1 ∈ padicMatrixSubringDef l ∧ χ⁻¹.1 ∈ padicMatrixSubringDef l
end
def auxDef_7066 (P : ∀ {D : AuxStruct54} {g : ℕ}, aux_sym_3583 D.n ℝ → aux_sym_5898 D.n → (aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ) → aux_sym_3628 g → AuxNs196 g ℚ → ℕ → Prop) : Prop :=
  ∀ (D : AuxStruct54) g, ∃ c : ℕ, ∀ y U ρ τ i, @P D g y U ρ τ i c

def auxDef_6514 : Prop := ∀ (D : AuxStruct54) g U ρ y (τ : aux_sym_3628 g), Real D U ρ y τ → ∀ x ∈ aux_sym_4713 U,
  (aux_sym_6249 ρ ℝ x)ᵀ * aux_sym_9137 τ = -(aux_sym_9137 τ * aux_sym_6249 ρ ℝ (L.aux_sym_2332 D.L y *ᵥ x)) ∧
    aux_sym_822 τ * aux_sym_6249 ρ ℝ x - aux_sym_6249 ρ ℝ x * aux_sym_822 τ = (2 : ℝ) • aux_sym_6249 ρ ℝ (ad D.L ℝ y *ᵥ x)
def auxDef_8587 : Prop := auxDef_7066 fun y U ρ τ i _ => aux_sym_3254 y U ρ τ i → aux_sym_3135 U ρ τ i
def linearMapDef_16 : Prop := auxDef_7066 fun {D g} y U ρ τ i _ => aux_sym_3254 y U ρ τ i → ∀ ρ' (τ' : aux_sym_3628 g) i', Real D U ρ' y τ' → i' * i' = -1 →
  (∀ x ∈ U, i' * ρ' x = ρ' x * i') → ∃ α : AuxNs196 g ℚ →ₗ[ℚ] AuxNs196 g ℚ, α 1 = 1 ∧ α i = i' ∧ (∀ x ∈ U, α (ρ x) = ρ' x) ∧
    ∀ a ∈ aux_sym_1863 U ρ i, ∀ b ∈ aux_sym_1863 U ρ i, α (a * b) = α a * α b
def auxDef_794 : Prop := auxDef_7066 fun y U ρ τ i _ => aux_sym_3254 y U ρ τ i → ∀ r, auxDef_1495 U ρ r → complexDef_86 U ρ i (2 * r)
def cardDef_149 : Prop := auxDef_7066 fun {_ g} y U ρ τ i m => aux_sym_3254 y U ρ τ i → ∀ M, 0 < M →
  ∃ ρ', ∃ τ' : aux_sym_3628 (4 * Fintype.card (aux_sym_6975 g)), ∃ i', AuxStruct77 y U ρ' τ' i' m M ∧ ∀ r, auxDef_1495 U ρ r → auxDef_1495 U ρ' r
def aux_sym_6467 (S : aux_sym_10109) : Prop := auxDef_7066 fun {D _} y U ρ τ i c => aux_sym_3254 y U ρ τ i → ∀ k, (S.C D).AuxStruct101 k y → ∃ k₁ : AuxStruct297, k ≤ k₁ ∧
  FiniteDimensional ℚ k₁ ∧ Module.finrank ℚ k₁ ≤ c * Module.finrank ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₁, σ a = a) →
    ∃ (d : aux_sym_8668 y U ρ i) (v : _), aux_sym_9078.AuxNs1714 σ τ d.τ v
def auxDef_144 : Prop := auxDef_7066 fun {D _} y U ρ τ i c => ∀ m M N, AuxStruct77 y U ρ τ i m M → D.AuxNs313 U N → ∀ (c₁ c₂ : aux_sym_8668 y U ρ i) (l : ℕ)
  [Fact l.Prime], ¬l ∣ c.factorial * m * N → ∀ T, aux_sym_10136 T → ∃ φ, AuxNs61 c₁ c₂ T φ ∧ aux_sym_4055 ℚ_[l] φ ∈ padicMatrixSubringDef l
def auxDef_388 : Prop := auxDef_7066 fun {_ g} y U ρ τ i c => aux_sym_3254 y U ρ τ i → ∃ f : aux_sym_8668 y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ →
  (∃ φ : (AuxNs196 g ℚ)ˣ, AuxNs1221 c₁ c₂ φ.1) ∧ ∀ φ, AuxNs1221 c₁ c₂ φ → aux_sym_4055 ℝ φ * aux_sym_822 c₁.τ = aux_sym_822 c₂.τ * aux_sym_4055 ℝ φ
def aux_sym_4503 : Prop := auxDef_7066 fun {_ g} y U ρ τ i c => ∀ m M, AuxStruct77 y U ρ τ i m M → ∀ (l : ℕ) [Fact l.Prime], l ∣ M →
  (∃ f : aux_sym_8668 y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ → (∃ φ : (AuxNs196 g ℚ)ˣ, AuxNs1221 c₁ c₂ φ.1) → primeDef_168 c₁ c₂ l) ∧
    ∀ r, complexDef_86 U ρ i r → ∀ (c₁ c₂ : aux_sym_8668 y U ρ i) T φ, primeDef_168 c₁ c₂ l → aux_sym_10136 T → AuxNs61 c₁ c₂ T φ →
      aux_sym_4055 ℚ_[l] (((c.factorial * r : ℕ) : ℚ) • φ) ∈ padicMatrixSubringDef l

end aux_sym_6671.aux_sym_4958
