import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisNe

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix MvPowerSeries
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

abbrev MatrixLinearRingNs4 (A : Type) [CommRing A] := Derivation ℤ A A
def IsCoreArithmeticPropPred68 (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : ArtinGaloisNs1828 n l) (_ : Fin l → ℤ) (_ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {R : Type} [CommRing R] (_ : CoreArithmeticNs812 n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  MatrixLinearStruct116 fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 _ m R), a.ConvexMeasureSitesNs2 p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
variable {n l m m' : ℕ} (H : ArtinGaloisNs1828 n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def IsSumEqPred30 (a : CoreArithmeticNs812 n m R) (a' : CoreArithmeticNs812 n m' R') (d : Derivation ℤ A A) (x : R →+* A) (x' : R' →+* A) (Γ : CoreArithmeticNs1920 n A) : Prop :=
  Γ.map d + Γ * ad H.L A (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) =
    ad H.L A (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
def IsCoreArithmeticEqPred306 (p : ℕ) (φ₀ : A →+* A) (φ : MvPowerSeries (Fin m) A →+* MvPowerSeries (Fin m) A) : Prop :=
  MatrixLinearNs1720 p A ∧ Lift p φ₀ ∧ (∀ i, φ (X i) = X i ^ p) ∧ ∀ x, φ (C x) = C (φ₀ x)
def IsPolynomialRingsEqPred130 : Prop := IsCoreArithmeticPropPred68 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', MatrixLinearNs1610 p I π → TensorLiouvilleNs16 (Ideal.span {π}) x x' →
  (∃! Y, SchemesCurvesNs588 H a I x x' Y) ∧ ∀ Y, SchemesCurvesNs588 H a I x x' Y → IsArtinGaloisNeZeroPred6 H Λ Y ∧ MatrixLinearNs1452.IsIdealMemPred4 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', IsArtinGaloisNeZeroPred6 H Λ Y' ∧ Y * coeffDef_30 p H μ A = coeffDef_30 p H μ A * Y') ∧
    ∀ x'' Y', TensorLiouvilleNs16 (Ideal.span {π}) x' x'' → SchemesCurvesNs588 H a I x' x'' Y' → SchemesCurvesNs588 H a I x x'' (Y' * Y)
def IsMatrixExistsPred180 : Prop := IsCoreArithmeticPropPred68 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : CoreArithmeticNs812 _ m' R') Λ' (η : R' →+* R) Γ,
  a'.ConvexMeasureSitesNs2 p H μ Λ' → (∀ i, IsSumEqPred30 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', MatrixLinearNs1610 p I π →
    TensorLiouvilleNs16 (Ideal.span {π}) x x' → SchemesCurvesNs588 H a I x x' Y → SchemesCurvesNs588 H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def IsFinrankExistsPred178 : Prop := IsCoreArithmeticPropPred68 fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, MatrixLinearNs1720 p A → Lift p φ → (∃! G, CoreArithmeticNs2796 p H a φ x G) ∧
  ∀ G, CoreArithmeticNs2796 p H a φ x G → coreArithmeticDef_382 p H μ Λ G ∧ (∀ d : Derivation ℤ A A, IsSumEqPred30 H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, CoreArithmeticNs2796 p H a φ x' G' → SchemesCurvesNs588 H a (Ideal.span {(p : A)}) x x' Y → ConvexMeasureCellNs6 φ G G' Y
def CoreArithmeticNs1694 : Prop := IsCoreArithmeticPropPred68 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, MatrixLinearNs1610 p I π →
  (∀ Z, AbelianHeightsNs112 H μ Λ Z → ∃! x', TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ ∃ Y, SchemesCurvesNs588 H a I x x' Y ∧ CoreArithmeticNs3732 H μ (Y * ex H (π • Z))) ∧
  ∀ g : CoreArithmeticNs1920 _ A, IsArtinGaloisNeZeroPred6 H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, AbelianHeightsNs112 H μ Λ Z ∧ CoreArithmeticNs3732 H μ (g * ex H (π • Z))
def IsIdealExistsPred44 : Prop := IsCoreArithmeticPropPred68 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, IsCoreArithmeticEqPred306 p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → CoreArithmeticNs2796 p H a φ₀ x₀ G₀ → coreArithmeticDef_382 p H μ Λ G → IsArtinGaloisNeZeroPred6 H Λ k₀ →
  ConvexMeasureCellNs6 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × CoreArithmeticNs1920 _ _, IsArtinGaloisNeZeroPred6 H Λ z.2 ∧ CoreArithmeticNs3732 H μ z.2 ∧
    (∃ G₁, CoreArithmeticNs2796 p H a φ z.1 G₁ ∧ ConvexMeasureCellNs6 φ G₁ G z.2) ∧
    ∃ Y, SchemesCurvesNs588 H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def IsCoreArithmeticEqZeroPred38 : Prop := IsCoreArithmeticPropPred68 fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : CoreArithmeticNs812 _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.ConvexMeasureSitesNs2 p H μ Λ' → IsCoreArithmeticEqPred306 p φ₀ φ → CoreArithmeticNs2796 p H a φ x G → CoreArithmeticNs2796 p H a' φ x' G' →
    ConvexMeasureCellNs6 φ G G' Γ → ∀ d : MatrixLinearRingNs4 (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → IsSumEqPred30 H a a' d x x' Γ
def IsBijExistsPred : Prop := MatrixLinearStruct116 fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : CoreArithmeticNs1920 _ A), MatrixLinearNs1720 p A → Lift p φ₀ →
  Function.Bijective φ₀ → coreArithmeticDef_382 p H μ Λ G₀ → ∃ (m : ℕ) (a : CoreArithmeticNs812 _ m (MvPowerSeries (Fin m) A)), a.ConvexMeasureSitesNs2 p H μ Λ ∧ IsCoreArithmeticEqPred306 p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀

def IsMatrixLinearPropPred30 (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : PolynomialRingsNs1658, ∃ c, 0 < c ∧ ∀ p (e : Loc p), e.toPolynomialRingsNs1658 = s → c < p → Q e c
variable {p : ℕ} (e : Loc p)
def Loc.C (g : CoreArithmeticNs1920 e.s.N e.K) : CoreArithmeticNs1920 e.s.N ℂ := g.map e.K.subtype
def Loc.WittSubspaceNs24 (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l) (ϱ : CoreArithmeticNs1920 e.s.N ℂ) : Prop := ϱ ∈ MatrixLinearNs1452.G e.H Λ ⊤ ∧ (∀ i j, IsAlgebraic ↥(e.K ⊓ RingHom.eqLocusField
  e.v.σ.toRingHom (RingHom.id ℂ)) (ϱ i j)) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ a, e.v.ν (τ a) = e.v.ν a) → ϱ⁻¹ * ϱ.map τ ∈ MatrixLinearNs1452.N e.H Λ ⊤
def Loc.LinearRecurrenceNs20 (ϱ : CoreArithmeticNs1920 e.s.N ℂ) (g : CoreArithmeticNs1920 e.s.N e.K) : Prop := g.map e.σ = g ∧ ϱ⁻¹ * e.C g * ϱ ∈ MatrixLinearNs1452.T e.H ⊤
def IsNcardAbsExistsPred22 : Prop := (∀ p (v : PolynomialRingsNs1684.ArtinGaloisNs2550 p) (s : PolynomialRingsNs1658), ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → ∃ e : Loc p, e.v = v ∧ e.toPolynomialRingsNs1658 = s) ∧ ∀ p (e : Loc p),
  MatrixLinearNs1452.IsIdealExistsPred e.W e.ϖ ∧ MatrixLinearNs1720 p e.W ∧ MatrixLinearNs1720 p e.w.V ∧ Lift p e.artinGaloisDef_1360 ∧ Function.Bijective e.artinGaloisDef_1360 ∧
    IsAlgClosed (IsLocalRing.ResidueField e.W) ∧ (∀ x : e.w.V, ∃ a, e.v.ν (x - e.ι a).1 < 1) ∧
    ∀ a : e.K, e.σ a = a ↔ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (a - q) < ε
def IsAbelianHeightsLtPred4 : Prop := IsMatrixLinearPropPred30 fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.artinGaloisDef_1172 Λ e.μ b 1 → e.WittSubspaceNs24 Λ ϱ → e.LinearRecurrenceNs20 ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.artinGaloisDef_1172 Λ e.μ b h₁ ∧ e.MatrixLinearNs466 (c * (B + 1)) h₁ ∧
    (∀ j, e.LinearRecurrenceNs20 ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.CoreArithmeticNs2776 h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ PolynomialRingsNs1684.val_iff_lem_160 c p ∧ e.CoreArithmeticNs2776 h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ MatrixLinearNs1452.T e.H ⊤ ∧ ∀ N, ∃ w ∈ MatrixLinearNs1452.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ MatrixLinearNs1452.G e.H Λ ⊤,
      e.CoreArithmeticNs2776 (e.mvpolyPolyMvpolyDef_246 b N h₁) h → (∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.tensorPower e.μ e.ϖ) →
      ∃ Z, AbelianHeightsNs112 e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ CoreArithmeticNs3732 e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)

end PureShimura.CoreArithmeticNs1734
