import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearRing
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix MvPowerSeries
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
def CoreArithmeticNs494 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.Y.CoreArithmeticNs2664) (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : ArtinGaloisNs1828 n l) (_ : Fin l → ℤ) (_ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {R : Type} [CommRing R] (_ : CoreArithmeticNs812 n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  CoreArithmeticNs2020 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 _ m R), a.ConvexMeasureSitesNs2 p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
theorem CoreArithmeticNs494.up {h_step_hyp_25842 h_step_hyp_11836 h_step_hyp_20562 : ℕ} {Sₜ h_step_hyp_39674 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q} (h_step_hyp_44006 : CoreArithmeticNs494 (h_step_hyp_11836 := h_step_hyp_25842) (Sₜ := h_step_hyp_39674) Q) [h_eq_hyp_5898 : PureShimuraBounds.Y.AbelianHeightsNs314 Sₜ h_step_hyp_39674 h_step_hyp_20562]
    [PureShimuraBounds.Y.Le (Nat.add h_step_hyp_25842 h_step_hyp_20562) h_step_hyp_11836] : CoreArithmeticNs494 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) Q := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2020.up h_step_hyp_44006
variable {n l m m' : ℕ} (H : ArtinGaloisNs1828 n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def IsIdealExistsPred38 : Prop := CoreArithmeticNs494 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', MatrixLinearNs1610 p I π → TensorLiouvilleNs16 (Ideal.span {π}) x x' →
  (∃! Y, SchemesCurvesNs588 H a I x x' Y) ∧ ∀ Y, SchemesCurvesNs588 H a I x x' Y → IsArtinGaloisNeZeroPred6 H Λ Y ∧ MatrixLinearNs1452.IsIdealMemPred4 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', IsArtinGaloisNeZeroPred6 H Λ Y' ∧ Y * coeffDef_30 p H μ A = coeffDef_30 p H μ A * Y') ∧
    ∀ x'' Y', TensorLiouvilleNs16 (Ideal.span {π}) x' x'' → SchemesCurvesNs588 H a I x' x'' Y' → SchemesCurvesNs588 H a I x x'' (Y' * Y)
def IsIdealEqPred : Prop := CoreArithmeticNs494 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : CoreArithmeticNs812 _ m' R') Λ' (η : R' →+* R) Γ,
  a'.ConvexMeasureSitesNs2 p H μ Λ' → (∀ i, IsSumEqPred30 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', MatrixLinearNs1610 p I π →
    TensorLiouvilleNs16 (Ideal.span {π}) x x' → SchemesCurvesNs588 H a I x x' Y → SchemesCurvesNs588 H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def IsIdealExistsPred2 : Prop := CoreArithmeticNs494 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, MatrixLinearNs1720 p A → Lift p φ → (∃! G, CoreArithmeticNs2796 p H a φ x G) ∧
  ∀ G, CoreArithmeticNs2796 p H a φ x G → coreArithmeticDef_382 p H μ Λ G ∧ (∀ d : Derivation ℤ A A, IsSumEqPred30 H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, CoreArithmeticNs2796 p H a φ x' G' → SchemesCurvesNs588 H a (Ideal.span {(p : A)}) x x' Y → ConvexMeasureCellNs6 φ G G' Y
def IsIdealExistsPred10 : Prop := CoreArithmeticNs494 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, MatrixLinearNs1610 p I π →
  (∀ Z, AbelianHeightsNs112 H μ Λ Z → ∃! x', TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ ∃ Y, SchemesCurvesNs588 H a I x x' Y ∧ CoreArithmeticNs3732 H μ (Y * ex H (π • Z))) ∧
  ∀ g : CoreArithmeticNs1920 _ A, IsArtinGaloisNeZeroPred6 H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, AbelianHeightsNs112 H μ Λ Z ∧ CoreArithmeticNs3732 H μ (g * ex H (π • Z))
def IsIdealExistsPred24 : Prop := CoreArithmeticNs494 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, IsCoreArithmeticEqPred306 p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → CoreArithmeticNs2796 p H a φ₀ x₀ G₀ → coreArithmeticDef_382 p H μ Λ G → IsArtinGaloisNeZeroPred6 H Λ k₀ →
  ConvexMeasureCellNs6 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × CoreArithmeticNs1920 _ _, IsArtinGaloisNeZeroPred6 H Λ z.2 ∧ CoreArithmeticNs3732 H μ z.2 ∧
    (∃ G₁, CoreArithmeticNs2796 p H a φ z.1 G₁ ∧ ConvexMeasureCellNs6 φ G₁ G z.2) ∧
    ∃ Y, SchemesCurvesNs588 H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def IsCoreArithmeticEqZeroPred48 : Prop := CoreArithmeticNs494 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : CoreArithmeticNs812 _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.ConvexMeasureSitesNs2 p H μ Λ' → IsCoreArithmeticEqPred306 p φ₀ φ → CoreArithmeticNs2796 p H a φ x G → CoreArithmeticNs2796 p H a' φ x' G' →
    ConvexMeasureCellNs6 φ G G' Γ → ∀ d : MatrixLinearRingNs4 (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → IsSumEqPred30 H a a' d x x' Γ
def IsBijExistsPred6 : Prop := CoreArithmeticNs2020 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : CoreArithmeticNs1920 _ A), MatrixLinearNs1720 p A → Lift p φ₀ →
  Function.Bijective φ₀ → coreArithmeticDef_382 p H μ Λ G₀ → ∃ (m : ℕ) (a : CoreArithmeticNs812 _ m (MvPowerSeries (Fin m) A)), a.ConvexMeasureSitesNs2 p H μ Λ ∧ IsCoreArithmeticEqPred306 p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀
def CoreArithmeticNs3716 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.Y.CoreArithmeticNs2664) (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : PolynomialRingsNs1658, PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 s).core_arithmetic_eq_lem_264 (Sₜ)) h_step_hyp_11836 PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ p (e : Loc p), e.toPolynomialRingsNs1658 = s → c < p → Q e c
theorem CoreArithmeticNs3716.up {h_step_hyp_25842 h_step_hyp_11836 h_step_hyp_20562 : ℕ} {Sₜ h_step_hyp_39674 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q} (h_step_hyp_44006 : CoreArithmeticNs3716 (h_step_hyp_11836 := h_step_hyp_25842) (Sₜ := h_step_hyp_39674) Q) [h_eq_hyp_5898 : PureShimuraBounds.Y.AbelianHeightsNs314 Sₜ h_step_hyp_39674 h_step_hyp_20562]
    [PureShimuraBounds.Y.Le (Nat.add h_step_hyp_25842 h_step_hyp_20562) h_step_hyp_11836] : CoreArithmeticNs3716 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) Q := @fun x0 => (@h_step_hyp_44006 x0).lift h_eq_hyp_5898
variable {p : ℕ} (e : Loc p)
def IsCoreArithmeticExistsPred476 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.artinGaloisDef_1172 Λ e.μ b 1 → e.WittSubspaceNs24 Λ ϱ → e.LinearRecurrenceNs20 ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.artinGaloisDef_1172 Λ e.μ b h₁ ∧ e.MatrixLinearNs466 (c * (B + 1)) h₁ ∧
    (∀ j, e.LinearRecurrenceNs20 ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.CoreArithmeticNs2776 h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ PolynomialRingsNs1684.val_iff_lem_160 c p ∧ e.CoreArithmeticNs2776 h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ MatrixLinearNs1452.T e.H ⊤ ∧ ∀ N, ∃ w ∈ MatrixLinearNs1452.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ MatrixLinearNs1452.G e.H Λ ⊤,
      e.CoreArithmeticNs2776 (e.mvpolyPolyMvpolyDef_246 b N h₁) h → (∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.tensorPower e.μ e.ϖ) →
      ∃ Z, AbelianHeightsNs112 e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ CoreArithmeticNs3732 e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)
end PureShimura.CoreArithmeticNs1734
