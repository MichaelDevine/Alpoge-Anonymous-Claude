import Proofs.IntermediateField.IntermediateFieldDerivationMatrix18

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix MvPowerSeries
open aux_sym_7836 (AuxNs4060)

abbrev aux_sym_10287 (A : Type) [CommRing A] := Derivation ℤ A A
def auxDef_10235 (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : AuxNs4060 n l) (_ : Fin l → ℤ) (_ : aux_sym_5566.AuxStruct24 l) {R : Type} [CommRing R] (_ : AuxStruct76 n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  auxDef_4276 fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : AuxStruct76 _ m R), a.AuxNs149 p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
variable {n l m m' : ℕ} (H : AuxNs4060 n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def derivationRingHomSumDef (a : AuxStruct76 n m R) (a' : AuxStruct76 n m' R') (d : Derivation ℤ A A) (x : R →+* A) (x' : R' →+* A) (Γ : aux_sym_5046 n A) : Prop :=
  Γ.map d + Γ * ad H.L A (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) =
    ad H.L A (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
def ringHomDef_14 (p : ℕ) (φ₀ : A →+* A) (φ : MvPowerSeries (Fin m) A →+* MvPowerSeries (Fin m) A) : Prop :=
  AuxNs4262 p A ∧ Lift p φ₀ ∧ (∀ i, φ (X i) = X i ^ p) ∧ ∀ x, φ (C x) = C (φ₀ x)
def aux_sym_1345 : Prop := auxDef_10235 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', aux_sym_6279 p I π → AuxNs462 (Ideal.span {π}) x x' →
  (∃! Y, aux_sym_6522 H a I x x' Y) ∧ ∀ Y, aux_sym_6522 H a I x x' Y → auxDef_3608 H Λ Y ∧ aux_sym_5566.idealDef_9 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', auxDef_3608 H Λ Y' ∧ Y * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * Y') ∧
    ∀ x'' Y', AuxNs462 (Ideal.span {π}) x' x'' → aux_sym_6522 H a I x' x'' Y' → aux_sym_6522 H a I x x'' (Y' * Y)
def auxDef_9725 : Prop := auxDef_10235 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : AuxStruct76 _ m' R') Λ' (η : R' →+* R) Γ,
  a'.AuxNs149 p H μ Λ' → (∀ i, derivationRingHomSumDef H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', aux_sym_6279 p I π →
    AuxNs462 (Ideal.span {π}) x x' → aux_sym_6522 H a I x x' Y → aux_sym_6522 H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def aux_sym_10213 : Prop := auxDef_10235 fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, AuxNs4262 p A → Lift p φ → (∃! G, aux_sym_7528 p H a φ x G) ∧
  ∀ G, aux_sym_7528 p H a φ x G → aux_sym_1456 p H μ Λ G ∧ (∀ d : Derivation ℤ A A, derivationRingHomSumDef H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, aux_sym_7528 p H a φ x' G' → aux_sym_6522 H a (Ideal.span {(p : A)}) x x' Y → AuxNs4985 φ G G' Y
def AuxNs2885 : Prop := auxDef_10235 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, aux_sym_6279 p I π →
  (∀ Z, AuxNs1402 H μ Λ Z → ∃! x', AuxNs462 (Ideal.span {π}) x x' ∧ ∃ Y, aux_sym_6522 H a I x x' Y ∧ AuxNs6441 H μ (Y * ex H (π • Z))) ∧
  ∀ g : aux_sym_5046 _ A, auxDef_3608 H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, AuxNs1402 H μ Λ Z ∧ AuxNs6441 H μ (g * ex H (π • Z))
def idealRingHomDef_10 : Prop := auxDef_10235 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, ringHomDef_14 p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → aux_sym_7528 p H a φ₀ x₀ G₀ → aux_sym_1456 p H μ Λ G → auxDef_3608 H Λ k₀ →
  AuxNs4985 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × aux_sym_5046 _ _, auxDef_3608 H Λ z.2 ∧ AuxNs6441 H μ z.2 ∧
    (∃ G₁, aux_sym_7528 p H a φ z.1 G₁ ∧ AuxNs4985 φ G₁ G z.2) ∧
    ∃ Y, aux_sym_6522 H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def ringHomDef_120 : Prop := auxDef_10235 fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : AuxStruct76 _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.AuxNs149 p H μ Λ' → ringHomDef_14 p φ₀ φ → aux_sym_7528 p H a φ x G → aux_sym_7528 p H a' φ x' G' →
    AuxNs4985 φ G G' Γ → ∀ d : aux_sym_10287 (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → derivationRingHomSumDef H a a' d x x' Γ
def ringHomDef_10 : Prop := auxDef_4276 fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : aux_sym_5046 _ A), AuxNs4262 p A → Lift p φ₀ →
  Function.Bijective φ₀ → aux_sym_1456 p H μ Λ G₀ → ∃ (m : ℕ) (a : AuxStruct76 _ m (MvPowerSeries (Fin m) A)), a.AuxNs149 p H μ Λ ∧ ringHomDef_14 p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀

def auxDef_3532 (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : AuxStruct242, ∃ c, 0 < c ∧ ∀ p (e : Loc p), e.toAuxStruct242 = s → c < p → Q e c
variable {p : ℕ} (e : Loc p)
def Loc.C (g : aux_sym_5046 e.s.N e.K) : aux_sym_5046 e.s.N ℂ := g.map e.K.subtype
def Loc.AuxNs104 (Λ : aux_sym_5566.AuxStruct24 e.l) (ϱ : aux_sym_5046 e.s.N ℂ) : Prop := ϱ ∈ aux_sym_5566.G e.H Λ ⊤ ∧ (∀ i j, IsAlgebraic ↥(e.K ⊓ RingHom.eqLocusField
  e.v.σ.toRingHom (RingHom.id ℂ)) (ϱ i j)) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ a, e.v.ν (τ a) = e.v.ν a) → ϱ⁻¹ * ϱ.map τ ∈ aux_sym_5566.N e.H Λ ⊤
def Loc.AuxNs742 (ϱ : aux_sym_5046 e.s.N ℂ) (g : aux_sym_5046 e.s.N e.K) : Prop := g.map e.σ = g ∧ ϱ⁻¹ * e.C g * ϱ ∈ aux_sym_5566.T e.H ⊤
def auxDef_6781 : Prop := (∀ p (v : aux_sym_7836.AuxNs5604 p) (s : AuxStruct242), AuxNs2424.aux_sym_7783 v → ∃ e : Loc p, e.v = v ∧ e.toAuxStruct242 = s) ∧ ∀ p (e : Loc p),
  aux_sym_5566.idealDef e.W e.ϖ ∧ AuxNs4262 p e.W ∧ AuxNs4262 p e.w.V ∧ Lift p e.ringHomDef_149 ∧ Function.Bijective e.ringHomDef_149 ∧
    IsAlgClosed (IsLocalRing.ResidueField e.W) ∧ (∀ x : e.w.V, ∃ a, e.v.ν (x - e.ι a).1 < 1) ∧
    ∀ a : e.K, e.σ a = a ↔ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (a - q) < ε
def auxDef_1748 : Prop := auxDef_3532 fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.aux_sym_7894 Λ e.μ b 1 → e.AuxNs104 Λ ϱ → e.AuxNs742 ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.aux_sym_7894 Λ e.μ b h₁ ∧ e.aux_sym_1601 (c * (B + 1)) h₁ ∧
    (∀ j, e.AuxNs742 ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.AuxNs4741 h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ aux_sym_7836.aux_sym_3308 c p ∧ e.AuxNs4741 h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ aux_sym_5566.T e.H ⊤ ∧ ∀ N, ∃ w ∈ aux_sym_5566.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ aux_sym_5566.G e.H Λ ⊤,
      e.AuxNs4741 (e.aux_sym_6220 b N h₁) h → (∃ k ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.aux_sym_9569 e.μ e.ϖ) →
      ∃ Z, AuxNs1402 e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ AuxNs6441 e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)

end aux_sym_6671.aux_sym_4504
