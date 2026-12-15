import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceNat
import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs10

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial V.SchemeSetting SearchHeights Encodable

structure PolynomialRingsNs54 : Prop where
  code : IsMvpolyPolyDerivIffPred
  val_fld_4446 : MvpolyPolyStruct146
  enum : LinearRecurrenceNs44
  IsCoreArithmeticMemPred22 : CombinatoricsGraphNs810
  val_fld_5320 : ComputableStruct8
  term : ComputableComputableStruct
  empty : ComputableStruct2
  bounded : V.EffectiveForm.CombinatoricsGraphNs518

def CombinatoricsGraphNs772 {ι k k' : Type} [CommRing k] [CommRing k'] (x : ι → k) (x' : ι → k') : Prop :=
  ∀ p : MvPolynomial ι ℤ, aeval x p = 0 ↔ aeval x' p = 0

def PolynomialRingsNs194 {V : Type} (b : ℕ) (R : (V → ℂ) → Prop) : Prop := ∃ (E : List SearchProcedure) (v : ℕ → Option V), encode E ≤ b ∧
  ∀ y, R y ↔ IsLinearRecurrenceExistsPred2 E fun i => (v i).elim 0 y

structure ComplexAnalyticNs64 : Type 2 where
  P : Type
  [size : PolynomialRingsNs10 P]
  X : P → Type 1
  V : P → Type
  rep : ∀ π, X π → (V π → ℂ) → Prop
  ex : ∀ π x, ∃ y, rep π x y

attribute [instance] ComplexAnalyticNs64.size

structure Hom (Γ' Γ : ComplexAnalyticNs64) : Type 1 where
  par : Γ'.P → Γ.P
  core_arithmetic_prop_of_prime_lem_8 : ArtinGaloisNs2378 par
  pt : ∀ {π}, Γ'.X π → Γ.X (par π)
  var : ∀ π, Γ.V (par π) → Γ'.V π
  rep : ∀ π x y, Γ'.rep π x y → Γ.rep (par π) (pt x) (y ∘ var π)

namespace ComplexAnalyticNs64

abbrev ArtinGaloisStruct12 (P : Type) [PolynomialRingsNs10 P] : ComplexAnalyticNs64 := ⟨P, fun _ => PUnit, fun _ => Empty, fun _ _ _ => True, fun _ _ => ⟨0, trivial⟩⟩

variable (Γ : ComplexAnalyticNs64)

abbrev IsArtinGaloisLtPred2 (J : Γ.P → Type) : ComplexAnalyticNs64 :=
  ⟨Σ π, J π, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev polynomial_rings_eq_of_mvpoly_poly_lem_4 : ComplexAnalyticNs64 := ⟨Γ.P × ℕ, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev abelian_heights_le_lem_14 (W : Γ.P → Type) : ComplexAnalyticNs64 := ⟨Γ.P, fun π => Γ.X π × (W π → ℂ), fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ x.2 = y ∘ .inr, fun π x =>
    let ⟨y, h⟩ := Γ.ex π x.1; ⟨Sum.elim y x.2, h, rfl⟩⟩

abbrev ext (Y : ∀ π, Γ.X π → Type 1) (W : Γ.P → Type) (r : ∀ π x, Y π x → (W π → ℂ) → Prop)
    (h : ∀ π x a, ∃ y, r π x a y) : ComplexAnalyticNs64 := ⟨Γ.P, fun π => Σ x, Y π x, fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ r π x.1 x.2 (y ∘ .inr), fun π x =>
    let ⟨y, hy⟩ := Γ.ex π x.1; let ⟨y', hy'⟩ := h π x.1 x.2; ⟨Sum.elim y y', hy, hy'⟩⟩

end ComplexAnalyticNs64

namespace Hom
variable {Γ Γ' Γ'' : ComplexAnalyticNs64}

def core_arithmetic_eq_lem_114 (Γ : ComplexAnalyticNs64) : Hom Γ Γ := ⟨fun π => π, .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def trans (ρ' : Hom Γ'' Γ') (ρ : Hom Γ' Γ) : Hom Γ'' Γ := ⟨fun π => ρ.par (ρ'.par π), ρ.core_arithmetic_prop_of_prime_lem_8.comp ρ'.core_arithmetic_prop_of_prime_lem_8,
  fun x => ρ.pt (ρ'.pt x), fun π v => ρ'.var π (ρ.var _ v), fun π x y h => ρ.rep _ _ _ (ρ'.rep π x y h)⟩

def polynomialRingsDef_38 (Γ : ComplexAnalyticNs64) (J : Γ.P → Type) : Hom (Γ.IsArtinGaloisLtPred2 J) Γ :=
  ⟨fun p => p.1, .matrixDetDef .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def linear_recurrence_eq_lem_8 (Γ : ComplexAnalyticNs64) : Hom Γ.polynomial_rings_eq_of_mvpoly_poly_lem_4 Γ := ⟨fun p => p.1, .computable_eq_lem_10 .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def polynomialRingsDef_836 (Γ : ComplexAnalyticNs64) (W : Γ.P → Type) : Hom (Γ.abelian_heights_le_lem_14 W) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def IsPolynomialRingsEqPred1662 (Γ : ComplexAnalyticNs64) (Y W r h) : Hom (Γ.ext Y W r h) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def toCoreArithmeticNs30 (ρ : Hom Γ' Γ) {J : Γ.P → Type} (j : ∀ π, J (ρ.par π)) : Hom Γ' (Γ.IsArtinGaloisLtPred2 J) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.core_arithmetic_prop_of_prime_lem_8.polynomial_rings_eq_lem_5544 j, ρ.pt, ρ.var, ρ.rep⟩

def computable_eq_lem_8 (ρ : Hom Γ' Γ) {n : Γ'.P → ℕ} (h : ArtinGaloisNs2378 n) : Hom Γ' Γ.polynomial_rings_eq_of_mvpoly_poly_lem_4 :=
  ⟨fun π => (ρ.par π, n π), ρ.core_arithmetic_prop_of_prime_lem_8.mvpoly_poly_eq_lem_28 h, ρ.pt, ρ.var, ρ.rep⟩

def IsArtinGaloisLtPred2 (ρ : Hom Γ' Γ) (J : Γ.P → Type) : Hom (Γ'.IsArtinGaloisLtPred2 fun π => J (ρ.par π)) (Γ.IsArtinGaloisLtPred2 J) :=
  ((polynomialRingsDef_38 Γ' _).trans ρ).toCoreArithmeticNs30 fun p => p.2

def polynomial_rings_eq_of_mvpoly_poly_lem_4 (ρ : Hom Γ' Γ) : Hom Γ'.polynomial_rings_eq_of_mvpoly_poly_lem_4 Γ.polynomial_rings_eq_of_mvpoly_poly_lem_4 := ((linear_recurrence_eq_lem_8 Γ').trans ρ).computable_eq_lem_8 (n := fun p => p.2) (.snd .id')

def abelian_heights_le_lem_14 (ρ : Hom Γ' Γ) (W : Γ.P → Type) : Hom (Γ'.abelian_heights_le_lem_14 fun π => W (ρ.par π)) (Γ.abelian_heights_le_lem_14 W) :=
  ⟨ρ.par, ρ.core_arithmetic_prop_of_prime_lem_8, fun x => (ρ.pt x.1, x.2), fun π => Sum.map (ρ.var π) id, fun π x _ h => ⟨ρ.rep π x.1 _ h.1, h.2⟩⟩

end Hom

variable (Γ : ComplexAnalyticNs64)

def PolynomialRingsNs30 (R : ∀ π, Γ.X π → Prop) : Prop := ∃ c : Γ.P → ℕ, ArtinGaloisNs2378 c ∧ ∀ π, ∃ R' : (Γ.V π → ℂ) → Prop, PolynomialRingsNs194 (c π) R' ∧
  ∀ x y, Γ.rep π x y → (R π x ↔ R' y)

def PolynomialRingsNs1346 (φ : ∀ π, Γ.X π → ℂ) : Prop := PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 fun _ => Unit) fun π x => x.2 () = φ π x.1

def PolynomialRingsNs1110 (W : Γ.P → Type) (φ : ∀ π, Γ.X π → W π → ℂ) : Prop := PolynomialRingsNs1346 (Γ.IsArtinGaloisLtPred2 W) fun p x => φ p.1 x p.2

variable {Γ} {Γ' : ComplexAnalyticNs64}

theorem PolynomialRingsNs194.core_arithmetic_eq_lem_22754 {V V' : Type} {b : ℕ} {R : (V → ℂ) → Prop} (h : PolynomialRingsNs194 b R) (e : V → V') :
    PolynomialRingsNs194 b fun y : V' → ℂ => R (y ∘ e) := by
  obtain ⟨E, v, le, h⟩ := h
  refine ⟨E, fun i => (v i).map e, le, fun y => (h _).trans ?_⟩
  congr! 2 with i
  beta_reduce
  cases v i <;> rfl

theorem PolynomialRingsNs30.pull {R} (h : PolynomialRingsNs30 Γ R) (ρ : Hom Γ' Γ) : PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) := by
  obtain ⟨c, t, h⟩ := h
  refine ⟨fun π => c (ρ.par π), t.comp ρ.core_arithmetic_prop_of_prime_lem_8, fun π => ?_⟩
  obtain ⟨R', d, h⟩ := h (ρ.par π)
  exact ⟨_, d.core_arithmetic_eq_lem_22754 (ρ.var π), fun x y r => h _ _ (ρ.rep π x y r)⟩

theorem PolynomialRingsNs30.congr {R S} (h : PolynomialRingsNs30 Γ R) (e : ∀ π x, S π x ↔ R π x) : PolynomialRingsNs30 Γ S := by
  rwa [show S = R from funext fun π => funext fun x => propext (e π x)]

theorem PolynomialRingsNs1346.pull {φ} (h : PolynomialRingsNs1346 Γ φ) (ρ : Hom Γ' Γ) : PolynomialRingsNs1346 Γ' fun π x => φ (ρ.par π) (ρ.pt x) :=
  PolynomialRingsNs30.pull h (ρ.abelian_heights_le_lem_14 _)

theorem PolynomialRingsNs1346.congr {φ ψ} (h : PolynomialRingsNs1346 Γ φ) (e : ∀ π x, ψ π x = φ π x) : PolynomialRingsNs1346 Γ ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem PolynomialRingsNs1110.pull {W φ} (h : PolynomialRingsNs1110 Γ W φ) (ρ : Hom Γ' Γ) :
    PolynomialRingsNs1110 Γ' (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := PolynomialRingsNs1346.pull h (ρ.IsArtinGaloisLtPred2 W)

theorem PolynomialRingsNs1110.core_arithmetic_exists_lem_24 {W φ} (h : PolynomialRingsNs1110 Γ W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    PolynomialRingsNs1346 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π) := PolynomialRingsNs1346.pull h (ρ.toCoreArithmeticNs30 j)

theorem PolynomialRingsNs1110.intro {W : Γ.P → Type} {φ : ∀ π, Γ.X π → W π → ℂ} (h : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), PolynomialRingsNs1346 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : PolynomialRingsNs1110 Γ W φ :=
  h _ (.polynomialRingsDef_38 Γ W) fun p => p.2

def IsPolynomialRingsEqPred78 {P : Type} [PolynomialRingsNs10 P] (V : P → Type) (R : ∀ π, (V π → ℂ) → Prop) : Prop :=
  PolynomialRingsNs30 ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 V) fun π x => R π x.2

end Arithmetic2.EffectiveForm
