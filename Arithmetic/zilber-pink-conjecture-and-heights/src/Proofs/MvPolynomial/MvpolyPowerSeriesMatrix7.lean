import Proofs.MvPolynomial.MvpolyPolyPowerSeries22
import Proofs.Matrix.MatrixDetRingHom40
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2111
open Matrix MvPolynomial
open aux_sym_7836 (AuxNs5604)

def auxDef_7066 (Q : ∀ {p : ℕ} [Fact p.Prime], aux_sym_10408 p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : aux_sym_10408 p), Q u
def ringHomSubringComplexDef_2 {O : Subring ℂ} (s : O →+* ℂ) : Prop := ∀ a : O, IsAlgebraic ℚ a.1 → s a = a
variable {p : ℕ} [Fact p.Prime]
def aux_sym_4191 (u : aux_sym_10408 p) (w : AuxNs6498.aux_sym_360 p) : Prop := ∀ x, x ∈ w.V ↔ u.v.ν x ≤ 1
def AuxNs199 (u u' : aux_sym_10408 p) (τ : aux_sym_5908) : Prop := (∀ a, u'.v.ν (τ a) = u.v.ν a) ∧ ∀ a, τ a ∈ u'.K ↔ a ∈ u.K
def auxDef_14146 : Prop := (∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_4504.Loc p), ∃ u : aux_sym_10408 p, u.v = e.v ∧ u.K = e.K) ∧
  (auxDef_7066 fun {p _} u => (∀ τ : aux_sym_5908, ∃ u', AuxNs199 u' u τ) ∧ ∃ w, aux_sym_4191 u w ∧ IsAdicComplete (Ideal.span {(p : w.V)}) w.V) ∧
  (∀ s : ℂ →+* ℂ, ∃ τ : aux_sym_5908, ∀ a, IsAlgebraic ℚ a → τ a = s a) ∧ ∀ V : ValuationSubring ℂ, (∀ q : ℚ, (q : ℂ) ∈ V) →
    ∃ s : V.toSubring →+* ℂ, ringHomSubringComplexDef_2 s ∧ ∀ a, s a = 0 ↔ V.valuation a.1 < 1
def powerSeriesRingHomSubringDef : Prop := auxDef_7066 fun u => ∃ (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (V : ValuationSubring ℂ) (l : O ≤ V.toSubring)
  (s : V.toSubring →+* ℂ), AuxNs4853 u e O ∧ ringHomSubringComplexDef_2 s ∧ (∀ f (a : V.toSubring), a.1 = e f → s a = (PowerSeries.constantCoeff f : u.W).1) ∧
    ∀ a, a ∈ V ↔ ∃ b c : O, s (Subring.inclusion l c) ≠ 0 ∧ a * c = b
def mvpolyComplexAevalDef_5 : Prop := auxDef_7066 fun {p _} u => ∀ e (u' u'' : aux_sym_10408 p) s' s'' (κ : Type) [Fintype κ] (a b : κ → ℂ), AuxNs789 u e u' s' → AuxNs789 u e u'' s'' →
  (∀ i, u'.v.ν (a i) ≤ 1 ∧ u''.v.ν (b i) ≤ 1) → (∀ h : MvPolynomial κ ℤ, u'.v.ν (aeval a h) < 1 ↔ u''.v.ν (aeval b h) < 1) →
  ∃ τ, AuxNs199 u' u'' τ ∧ ∀ i, u''.v.ν (τ (a i) - b i) < 1
def mvpolyPowerSeriesIdealDef : Prop := auxDef_7066 fun {p _} u => ∀ w, aux_sym_4191 u w → ∀ m (R : Type) [CommRing R] (t : Fin m → R), aux_sym_4504.AuxNs4262 p R →
  IsDomain (R ⧸ Ideal.span {(p : R)}) → (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (X i) = Ideal.Quotient.mk _ (t i)) →
  (∀ x : R →+* IsLocalRing.ResidueField w.V, ∃ x' : R →+* w.V, (∀ f, (x' f).1 ∈ u.K) ∧ (IsLocalRing.residue w.V).comp x' = x) ∧
  ∀ x : R →+* u.W, ∃ F : R →+* PowerSeries u.W, PowerSeries.constantCoeff.comp F = x ∧
    ∀ f, (p : PowerSeries u.W) ∣ F f → (p : R) ∣ f

variable {D : AuxStruct54} (C : D.AuxNs171)
def ringHomDef_52 (D : AuxStruct54) {F : Type} [Field F] [CharZero F] (g : aux_sym_5046 D.n F) : Prop := ∀ Q, AuxNs262 D Q → ∀ (A : Type) [CommRing A] [Algebra ℚ A]
  (f : F →+* A) (x : aux_sym_3583 D.n A), aeval (g.map f *ᵥ x) Q = aeval x Q
def AuxNs243 (F : Subfield ℂ) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ C.ζ 3 ∈ F ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ F
def auxDef_5874 (Q : ∀ {D : AuxStruct54}, D.AuxNs171 → ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (p : ℕ) [Fact p.Prime], Q C p
def auxDef_380 : Prop := auxDef_5874 fun {D} C p _ => (∀ σ y y' w, C.AuxNs1714 σ y y' w → ∃! a : aux_sym_5046 D.n ℤ_[p], aux_sym_7954 C σ y y' a) ∧
  (∀ σ y y' (a : aux_sym_5046 D.n ℤ_[p]), aux_sym_7954 C σ y y' a → Lie.AuxNs120 D.L a) ∧ ∀ F y, AuxNs243 C F y → ∃ ρ : aux_sym_5908 → aux_sym_5046 D.n ℤ_[p],
    (∀ σ, (∀ z ∈ F, σ z = z) → aux_sym_7954 C σ y y (ρ σ)) ∧ aux_sym_8586 {σ | ∀ z ∈ F, σ z = z} (fun b => ∀ a ∈ b, IsAlgebraic F a) ρ
def auxDef_13513 : Prop := auxDef_5874 fun {D} C p _ => (∀ γ ∈ D.aux_sym_5807 3, ringHomDef_52 D (AuxNs6498.aux_sym_3395 γ.1)) ∧ ∀ 𝔱 c, D.aux_sym_7570 𝔱 c →
  (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) → (∀ δ, D.AuxNs199 D δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → ringHomDef_52 D δ) ∧
    ∀ σ w y y' (a : aux_sym_5046 D.n ℤ_[p]), C.AuxNs1714 σ c c w → aux_sym_7954 C σ y y' a → ringHomDef_52 D (aux_decl_331 a)
def auxDef_8289 : Prop := auxDef_5874 fun {D} C p _ => ∀ (V : ValuationSubring ℂ) (s : V.toSubring →+* ℂ) y y' i (r : Fin (C.r 3) → V.toSubring),
  ringHomSubringComplexDef_2 s → (∀ q : ℚ, (q : ℂ) ∈ V) → y ∈ D.X → y' ∈ D.X → (∀ j, C.θ 3 y j = r j * C.θ 3 y i ∧ C.θ 3 y' j = s (r j) * C.θ 3 y' i) →
  ∃ g : aux_sym_5046 D.n ℤ_[p], (∀ j, ∃ γ ∈ D.aux_sym_5807 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])) ∧ ∀ (σ σ' : aux_sym_5908) a a',
    (∀ z, σ z ∈ V ↔ z ∈ V) → (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → aux_sym_7954 C σ y y a → aux_sym_7954 C σ' y' y' a' → a' * g = g * a
def normDef_2 : Prop := auxDef_5874 fun {D} C p _ => ∀ (v : AuxNs5604 p) y i (η : ℝ), y ∈ D.X → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' ∈ D.X,
  (∀ j, v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → ∃ γ ∈ D.aux_sym_5807 3, ∀ (σ : aux_sym_5908) (a a' : aux_sym_5046 D.n ℤ_[p]),
    (∀ z, v.ν (σ z) = v.ν z) → aux_sym_7954 C σ y y a → aux_sym_7954 C σ (aux_sym_47 γ y') (aux_sym_47 γ y') a' → ∀ k k', ‖(a' - a) k k'‖ < η
variable (S : aux_sym_10408 p → (aux_sym_5908 → aux_sym_5046 D.n ℤ_[p]) → aux_sym_5046 D.n ℂ)
def Val (u : aux_sym_10408 p) (y : aux_sym_3583 D.n ℝ) (θ : aux_sym_3583 D.n ℂ) : Prop := AuxNs243 C u.K y ∧ ∃ ρ, (∀ σ ∈ u.G ∅, aux_sym_7954 C σ y y (ρ σ)) ∧ u.aux_sym_96 ∅ ρ ∧
  S u ρ = ad D.L ℂ θ
def auxDef_5913 : Prop := auxDef_5874 fun {D} C p _ => ∀ S, AuxNs3605 S → (∀ (u : aux_sym_10408 p) y, AuxNs243 C u.K y → ∃! θ, Val C S u y θ) ∧ ∀ Q, AuxNs262 D Q →
  (∀ (u u' : aux_sym_10408 p) τ y y' θ θ' (a : aux_sym_5046 D.n ℤ_[p]), AuxNs199 u u' τ → aux_sym_7954 C τ y y' a → ringHomDef_52 D (aux_decl_331 a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)) ∧
  (∀ (u : aux_sym_10408 p) j α y θ θ', AuxNs6498.aux_sym_10430 D D (p ^ j) α → ringHomDef_52 D α → Val C S u y θ → Val C S u (AuxNs6498.aux_sym_79 α y) θ' → aeval θ' Q = aeval θ Q) ∧
  ∀ (u : aux_sym_10408 p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
def auxDef_12881 : Prop := auxDef_5492 → aux_sym_2902.aux_sym_67 → auxDef_380 → auxDef_13513 → normDef_2 → auxDef_5913

variable {C} in
def Sub (u : aux_sym_10408 p) (g : aux_sym_4504.AuxStruct292 D C) : Prop := (∀ a ∈ g.K₁, a ∈ u.j.range) ∧ ∀ i j, g.P₀ i j ∈ u.j.range
def ringHomPrimeDef_6 (Q : ∀ {D : AuxStruct54} (C : D.AuxNs171) {p : ℕ} [Fact p.Prime] (_ : aux_sym_10408 p) (w : AuxNs6498.aux_sym_360 p) {s : AuxNs6498.AuxNs38}
    (_ : ∀ M, Set (AuxNs6498.AuxStruct121 w C s M)) (_ : ∀ {M} (a : AuxNs6498.AuxStruct121 w C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R), Prop) : Prop :=
  ∀ (D : AuxStruct54) (C : D.AuxNs171) (g : aux_sym_4504.AuxStruct292 D C), ∃ c, ∀ (p : ℕ) [Fact p.Prime] (u : aux_sym_10408 p) w δ 𝒜 Φ, c < p → aux_sym_4191 u w → Sub u g →
    AuxNs6498.CoprimeStruct2 w C g.r 3 D.y₀ g.𝔱 δ → AuxNs6498.IntermediateFieldMatrixDetStruct w C g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ → Q C u w 𝒜 Φ
def aux_sym_715 (w : AuxNs6498.aux_sym_360 p) (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : aux_sym_3583 D.n ℝ) : Prop := AuxNs6498.aux_sym_3254 w C (h.map (Int.castRingHom _)) y
def auxDef_9569 : Prop := ringHomPrimeDef_6 fun C p _ _ w _ 𝒜 _ => ∀ a ∈ 𝒜 3, ∀ i f, AuxNs6498.AuxStruct9 a i f → ∀ k h, h.IsHomogeneous k →
  ((p : a.R) ∣ aeval f h ↔ ¬ ∃ y, aux_sym_715 C w h y)
def auxDef_2751 : Prop := ringHomPrimeDef_6 fun {D} _ _ _ _ _ _ 𝒜 Φ => ∃ a ∈ 𝒜 3, ∃ φ x E, AuxNs6498.Lift a φ ∧ AuxNs6498.AuxNs6441 (Φ a φ) ∧ a.aux_sym_7508 x D.y₀ E
def aux_sym_9917 (w : AuxNs6498.aux_sym_360 p) (y : aux_sym_3583 D.n ℝ) : Prop := AuxNs6498.auxDef_8790 w C y ∧ ∀ k h, h.IsHomogeneous k → (∃ y', aux_sym_715 C w h y') → aux_sym_715 C w h y
def auxDef_11640 : Prop := ringHomPrimeDef_6 fun {D} C _ _ u w _ _ _ => ∀ S, AuxNs3605 S → ∀ Q y y' θ θ', AuxNs262 D Q → aux_sym_9917 C w y → AuxNs6498.aux_sym_5458 w C 3 0 y y' →
  Val C S u y θ → Val C S u y' θ' → aeval θ' Q = aeval θ Q ∧ aeval θ Q ∈ u.j.range
def auxDef_6923 : Prop := aux_sym_2902.aux_sym_67 → primeComplexDef_7 → mvpolyPowerSeriesIdealDef → auxDef_380 → auxDef_13513 → auxDef_5913 → auxDef_9569 → auxDef_2751 → auxDef_11640
def auxDef_13288 : Prop := aux_sym_4504.primeDef_117 fun {D C p _} e _ => ∃ ε : ℤˣ, ∀ (u : aux_sym_10408 p), u.v = e.v → u.K = e.K → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : aux_sym_5046 D.n ℤ_[p]),
  complexDef_562 σ z → aux_sym_7954 C σ D.y₀ D.y₀ a → (aux_decl_331 a).map u.j =
    1 + (u.j z.1.1 ^ ε.1 - 1) • D.aux_sym_68 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀
def primeComplexDef_11 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∃ (g : aux_sym_4504.AuxStruct292 D (S.C D)) (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime], c < p →
  (∀ v : AuxNs5604 p, AuxNs2424.aux_sym_7783 v → v.σ ζ = ζ → ∃ e : aux_sym_4504.aux_sym_6649 D (S.C D) p, e.v = v ∧ e.toAuxStruct292 = g) ∧ ∀ (u : aux_sym_10408 p) w, aux_sym_4191 u w → ζ ∈ u.j.range →
    Sub u g ∧ ∃ δ 𝒜 Φ, AuxNs6498.CoprimeStruct2 w (S.C D) g.r 3 D.y₀ g.𝔱 δ ∧ AuxNs6498.IntermediateFieldMatrixDetStruct w (S.C D) g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ
def auxDef_7877 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (u : aux_sym_10408 p) w aux_sym_4141 Q y y' θ θ',
  c < p → AuxNs2424.aux_sym_7783 u.v → ζ ∈ u.j.range → aux_sym_4191 u w → AuxNs3605 aux_sym_4141 → AuxNs262 D Q → AuxNs6498.auxDef_8790 w (S.C D) y → AuxNs6498.auxDef_8790 w (S.C D) y' →
    Val (S.C D) aux_sym_4141 u y θ → Val (S.C D) aux_sym_4141 u y' θ' → aeval θ' Q = aeval θ Q
def auxDef_2835 : Prop := aux_sym_2902.aux_sym_67 → primeComplexDef_7 → auxDef_14146 → powerSeriesRingHomSubringDef → mvpolyComplexAevalDef_5 → mvpolyPowerSeriesIdealDef → auxDef_380 → auxDef_13513 → auxDef_8289 → auxDef_5913 → auxDef_9569 → auxDef_11640 → ∀ S, primeComplexDef_11 S → auxDef_7877 S
def auxDef_9309 : Prop := AuxNs5964.auxDef_13856 → AuxNs5964.auxDef_1748 → primeDef_57 → auxDef_14146 → auxDef_380 → auxDef_5913 → auxDef_13288 → ∀ S, primeComplexDef_11 S → auxDef_7877 S → mvpolyAevalDef_98 S

end aux_sym_6671.AuxNs2111
