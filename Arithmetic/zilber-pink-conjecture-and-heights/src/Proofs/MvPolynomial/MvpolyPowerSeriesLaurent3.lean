import Proofs.IntermediateField.IntermediateFieldDerivationMatrix18

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54 MvPolynomial

variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D C p) {M : ℕ} (N : ℕ) (a a' : AuxNs6498.AuxStruct121 e.w C e.s M)
  (κ : aux_sym_5046 D.n (aux_sym_1633 p)) {A : Type} [CommRing A] (j : e.W →+* A)
abbrev AuxNs297 := MvPolynomial (a.R ⊕ a'.R ⊕ Fin e.s.N × Fin e.s.N) e.W
def val (x : a.R →+* A) (x' : a'.R →+* A) (Γ : aux_sym_5046 e.s.N A) (f : AuxNs297 e a a') : A :=
  eval₂ j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2)) f
def AuxNs2322 (α : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V) (Γ : aux_sym_5046 e.s.N e.w.V) : Prop :=
  AuxNs6498.aux_sym_10430 D D (p ^ (2 * N)) α ∧ normDef_41 M (aux_sym_4055 p α) κ ∧ ∃ E E', a.aux_sym_7508 x y E ∧ a'.aux_sym_7508 x' (AuxNs6498.aux_sym_79 α y) E' ∧
    (p : ℂ) ^ (2 * N) • (E' * AuxNs6498.aux_decl_38 α) = Γ.map e.w.V.subtype * E
def AuxNs14 (x : a.R →+* A) (x' : a'.R →+* A) (Γ : aux_sym_5046 e.s.N A) : Prop :=
  ∀ f, (∀ α y ξ aux_sym_444 Γ', AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ' → val e a a' e.ι ξ aux_sym_444 Γ' f = 0) → val e a a' j x x' Γ f = 0
def aux_decl_482 (α : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) : Prop := ∃ d β β' τ h, Nat.Coprime d p ∧ AuxNs6498.aux_sym_10430 D D d β ∧ AuxNs6498.aux_sym_10430 D D d β' ∧
  y = AuxNs6498.aux_sym_79 β D.y₀ ∧ AuxNs6498.AuxNs104 e.w e.𝔱 3 h τ ∧ AuxNs6498.aux_sym_10430 D D (p ^ N) τ ∧ h ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 e.𝔱 : Set (aux_sym_3583 D.n ℝ))) ∧
  (∀ x, (∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) ∧ α * β = β' * (τ * e.δ ^ N)
def AuxNs5395 (x : a.R →+* A) (x' : a'.R →+* A) (Γ : aux_sym_5046 e.s.N A) : Prop := ∀ (i : ℕ) f, (∀ α y ξ aux_sym_444 Γ', aux_decl_482 e N α y →
  AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ' → (p : e.w.V) ^ i ∣ val e a a' e.ι ξ aux_sym_444 Γ' f) → (p : A) ^ i ∣ val e a a' j x x' Γ f
def AuxNs790 (φ : A →+* A) : Prop := AuxNs4262 p A ∧ Lift p φ ∧ φ.comp j = j.comp e.ringHomDef_149 ∧ (Ideal.span {(p : A)}).IsMaximal
def aux_sym_7730 (x : a.R →+* A) : Prop := ∃ ξ y E, a.aux_sym_7508 ξ y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w, e.ι w = ξ c ∧ x c = j w
def AuxNs3051 (φ : A →+* A) (x : a.R →+* A) (G : aux_sym_5046 e.s.N A) : Prop := ∃ φ₀, AuxNs6498.Lift a φ₀ ∧ aux_sym_7528 p e.H (e.aux_sym_78 a φ₀) φ x G
def aux_decl_495 {n : ℕ} (φ : A →+* A) (G : aux_sym_5046 n A) : ℕ → aux_sym_5046 n A
  | 0 => 1
  | N + 1 => (aux_decl_495 φ G N).map φ * G
def AuxNs2478 (Γ₀ : aux_sym_5046 e.s.N A) : Prop := ∀ (F : Type) [Field F] [CharZero F] (f : A →+* F),
  ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring F), Γ₀.map f = (p : F) ^ N • g
def AuxNs3229 {k : Type} [Field k] (ρ : A →+* LaurentSeries k) {R : Type} [CommRing R] (x : R →+* A) : Prop :=
  ∀ f, ρ (x f) ∈ (algebraMap (PowerSeries k) (LaurentSeries k)).range
def auxDef_8836 (Q : ∀ {M : ℕ} (_ : AuxNs6498.AuxStruct121 e.w C e.s M) (O : Type) [CommRing O], (e.W →+* O) → (O →+* O) → Prop) : Prop :=
  ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ (O : Type) [CommRing O] j φ, AuxNs790 e j φ → Q a O j φ
structure aux_decl_714 : Prop where
  aux_sym_8502 : auxDef_8836 e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k) N x G G' Γ₀,
    Function.Surjective ρ → ρ p = 0 → aux_sym_7730 e a j x → AuxNs3229 ρ x → AuxNs3051 e a φ x G → IsUnit (aux_decl_814 e.H e.μ G) →
    aux_sym_1456 p e.H e.μ ⊤ G' → IsUnit (aux_decl_814 e.H e.μ G') → AuxNs2478 e N Γ₀ → AuxNs4985 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ aux_sym_8795 D p 3, ∃ x' g G₂, AuxNs3229 ρ x' ∧ Lie.AuxNs120 e.H.L g ∧
      AuxNs5395 e N a a' κ j x x' (g * (Γ₀.map (φ ^ N : O →+* O) * aux_decl_495 φ G N)) ∧ AuxNs3051 e a' φ x' G₂ ∧
      AuxNs4985 φ (G'.map (φ ^ N : O →+* O)) G₂ g
  aux_sym_3790 : auxDef_8836 e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ aux_sym_8795 D p 3, ∀ κ₂ ∈ aux_sym_8795 D p 3,
    ∀ x₁ x₂ Γ (g : aux_sym_5046 e.s.N O), AuxNs3051 e a φ x G → IsUnit (aux_decl_814 e.H e.μ G) → IsUnit g → AuxNs5395 e N a a₁ κ₁ j x x₁ Γ →
      AuxNs5395 e N a a₂ κ₂ j x x₂ (g * Γ) → AuxNs5395 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
  aux_sym_4727 : auxDef_8836 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ aux_sym_8795 D p 3, ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → AuxNs3051 e a φ' x G → AuxNs3051 e a' φ' x' G' → IsUnit (aux_decl_814 e.H e.μ G) →
    AuxNs4985 φ' G G' Γ → AuxNs6441 e.H e.μ Γ → AuxNs5395 e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → AuxNs5395 e N a a' κ (PowerSeries.C.comp j) x x' Γ
  alg : auxDef_8836 e fun {M} a O _ j _ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ x x' Γ, AuxNs14 e N a a' κ j x x' Γ →
    (∀ i, IsAlgebraic ↥(x.range ⊔ j.range) (x' (a'.t i))) ∧ ∀ i i', IsAlgebraic ↥(x.range ⊔ j.range) (Γ i i')
  aux_sym_9845 : ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M), ∀ N κ ξ aux_sym_444 Γ, AuxNs14 e N a a' κ e.ι ξ aux_sym_444 Γ →
    ∃ α y, AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ
def auxDef_8735 : Prop := primeDef_117 fun e _ => aux_decl_714 e

end aux_sym_6671.aux_sym_4504
