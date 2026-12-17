import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs15
import Proofs.MvPolynomial.MvpolyMatrixDet202

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix MvPolynomial

variable {p : ℕ} (v : aux_sym_360 p) {D : AuxStruct54} (C : D.AuxNs171)
def auxDef_9 (r m M : ℕ) (c : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) : Prop := ∀ i f f', aux_sym_5701 v C M i f → aux_sym_5701 v C M i f' → (U = ⊤ → f' = f) →
  (∃ y ∈ D.aux_sym_179 U c, AuxStruct76 v C i y ∧ v.V.valuation (f y) = 1) → (∃ y ∈ D.aux_sym_179 U c, AuxStruct76 v C i y ∧ v.V.valuation (f' y) = 1) →
  ∃ j α, aux_sym_10430 D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧
    AuxStruct76 v C i (aux_sym_79 α c) ∧ v.V.valuation (f (aux_sym_79 α c) * f' (aux_sym_79 α c)) = 1
structure CoprimeStruct2 (r m : ℕ) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) (δ : aux_sym_5046 D.n ℚ) : Prop extends AuxStruct11 v C r m c 𝔱 δ where
  aux_sym_5807 : ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ finrankDef_2 c 𝔱 U → auxDef_9 v C r m (3 * M) c U
  red : ∀ y y', aux_sym_5458 v C 3 0 y y' ↔ ∃ i, AuxStruct76 v C i y ∧ AuxStruct76 v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1
def aux_sym_8072 : Prop := ∃ (l : Matrix (Fin (aux_sym_3558 D.L D.y₀ - 2)) (Fin (C.r 3)) ℂ) (ε : ℝ), 0 < ε ∧
  ∀ y ∈ D.X, ε ≤ H.complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) y ∨ ε * ‖C.θ 3 y‖ ≤ ‖l *ᵥ C.θ 3 y‖
def auxDef_13937 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → aux_sym_8072 (S.C D)
def Stab (j : ℕ) (𝓗 : Set (aux_sym_5046 D.n ℚ)) : Prop := ∀ β ∈ 𝓗, aux_sym_10430 D D (p ^ j) β ∧ Eqv p 3 β 1 ∧ ∀ (σ : ℂ ≃+* ℂ) β' y y' y'' u u'',
  (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → C.AuxNs1714 σ y y' u → C.AuxNs1714 σ (aux_sym_79 β y) y'' u'' → aux_sym_5838 u u'' β β' → β' ∈ 𝓗
variable [Fact p.Prime] (s : AuxNs38) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l)
structure MatrixIdealLocalizationStruct (δ : aux_sym_5046 D.n ℚ) (𝒜 : ∀ M, Set (AuxStruct121 v C s M))
    (Φ : ∀ {M} (a : AuxStruct121 v C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R) : Prop extends PowerSeriesLaurentMatrixStruct v C s δ 𝒜 Φ where
  aux_sym_3150 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, AuxStruct9 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B)
    (aux_sym_7508 : (B →+* v.V) → aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℚ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
      (∀ x y E, a.aux_sym_7508 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ aux_sym_7508 x' y β) ∧
      (∀ x' y E, a.aux_sym_7508 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', aux_sym_7508 x' y β' ↔ ∃ γ ∈ D.aux_sym_5807 3, β' = aux_sym_3395 γ.1 * β) ∧
      (∀ x' y β, aux_sym_7508 x' y β → ∀ l, (x' (g l) : ℂ) * (D.aux_sym_9256 (aux_decl_38 β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (aux_sym_79 β y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, auxDef_8790 v C y → ∃ a ∈ 𝓕, ∃ x E, a.aux_sym_7508 x y E
  fld_509 : ∀ (e : ℕ) i y, 0 < e → AuxStruct76 v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.aux_sym_7508 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, AuxStruct9 a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  aux_sym_9570 : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.aux_sym_7508 x y E → b.aux_sym_7508 x' y' E' →
    ∃ g ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  aux_sym_3763 : aux_sym_8072 C → ∃ π : Matrix (Fin (s.m + 1)) (Fin (C.r 3)) ℤ, (∀ y ∈ D.X, ∃ k, (¬ auxDef_8790 v C y → k.1 + 3 ≤ s.m) ∧
          ∀ j, v.V.valuation (C.θ 3 y j) ≤ v.V.valuation ((π.map (Int.cast : ℤ → ℂ) *ᵥ C.θ 3 y) k)) ∧
    ∃ a ∈ 𝒜 3, ∃ i f, AuxStruct9 a i f ∧ IsUnit ((π.map (Int.cast : ℤ → a.R) *ᵥ f) 0) ∧
      ∀ k, a.t k * (π.map (Int.cast : ℤ → a.R) *ᵥ f) 0 = (π.map (Int.cast : ℤ → a.R) *ᵥ f) k.succ
def auxDef_5825 (S : aux_sym_10109) : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ aux_sym_5566.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : aux_sym_360 p, (∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, MatrixIdealLocalizationStruct v (S.C D) s H δ 𝒜 Φ))

end aux_sym_6671.AuxNs6498
