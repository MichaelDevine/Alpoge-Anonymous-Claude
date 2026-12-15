import Proofs.MatrixLinear.CoreArithmeticNs1734MatrixLinearNs100
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2324

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix MvPowerSeries
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

abbrev MatrixLinearNs1250 (m : ℕ) (A : Type) := MvPowerSeries (Fin m) A
def IsCoreArithmeticDvdPred (p : ℕ) (A : Type) [CommRing A] : Prop := ∀ a : A, (p : A) ∣ a ^ p → (p : A) ∣ a
def IsSaturated {A B : Type} [CommRing A] [CommRing B] (p : ℕ) (β : A →+* B) : Prop := ∀ a, (p : B) ∣ β a → (p : A) ∣ a
section
variable (p : ℕ) {n l m : ℕ} (H : ArtinGaloisNs1828 n l) (μ : Fin l → ℤ) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {A R : Type} [CommRing A] [CommRing R]
def CoreArithmeticNs3786 (N : ℕ) (Γ : CoreArithmeticNs1920 n A) : Prop := (∀ x, (p : A) ^ N • (Γ * ad H.L A x) = ad H.L A (Γ *ᵥ x) * Γ) ∧
  (∃ Γ', Γ * Γ' = (p : A) ^ (2 * N) • 1) ∧ ∀ i j, Γ i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def abelianHeightsDef_598 (φ : A →+* A) (G Γ₀ : CoreArithmeticNs1920 n A) (N : ℕ) : CoreArithmeticNs1920 n A := Γ₀.map (φ ^ N : A →+* A) * IsAbsPropPred12 φ G N
structure Pair (φ : A →+* A) (N : ℕ) (G G' γ : CoreArithmeticNs1920 n A) : Prop where
  wn : coreArithmeticDef_382 p H μ Λ G ∧ coreArithmeticDef_382 p H μ Λ G'
  up : CoreArithmeticNs3786 p H Λ N γ
  polynomialRingsDef_124 : ConvexMeasureCellNs6 φ G G' γ
def ArtinGaloisNs2220 (φ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A) (G₀ G₀' γ : CoreArithmeticNs1920 n A) (G G' Γ : CoreArithmeticNs1920 n (MatrixLinearNs1250 m A)) : Prop := ∃ g₀ α α' β β', G₀ = coeffDef_30 p H μ A * g₀ ∧
  (∀ k ∈ ({α, α', β, β'} : Set _), IsArtinGaloisNeZeroPred6 H Λ k ∧ k.map constantCoeff = 1) ∧ α' * γ.map C = γ.map C * α ∧
  β' * (γ.map C * coeffDef_30 p H μ _) = γ.map C * coeffDef_30 p H μ _ * β ∧ G = coeffDef_30 p H μ _ * ((β.map φ)⁻¹ * g₀.map C * α) ∧
  G' * β' = G₀'.map C * α' ∧ Γ = β' * γ.map C
def PolynomialRingsLemmasNs (d : ℕ) (G : CoreArithmeticNs1920 n (MatrixLinearNs1250 1 A)) : Prop := ∀ i j (s : Fin 1 →₀ ℕ), d < s 0 → coeff s (G i j) = 0
def ConvexMeasureNs1988 (a : CoreArithmeticNs812 n m R) (φ : A →+* A) (G : CoreArithmeticNs1920 n A) (x : R →+* A) (k : CoreArithmeticNs1920 n A) : Prop :=
  IsArtinGaloisNeZeroPred6 H Λ k ∧ CoreArithmeticNs3732 H μ k ∧ ∃ G₁, CoreArithmeticNs2796 p H a φ x G₁ ∧ ConvexMeasureCellNs6 φ G₁ G k
def CoreArithmeticNs812.CoreArithmeticNs3798 (a : CoreArithmeticNs812 n m R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (a.t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (a.t i) = τ i
end
structure PolynomialRingsNs1660 {p : ℕ} (e : Loc p) where
  O : Type
  [ring : CommRing O]
  ι : MatrixLinearNs1250 1 e.W →+* O
  φ₁ : MatrixLinearNs1250 1 e.W →+* MatrixLinearNs1250 1 e.W
  φ : O →+* O
  τ : Oˣ
  ρ : O →+* LaurentSeries (IsLocalRing.ResidueField e.W)
  A : ℕ → Subring O
  tensorPower : IsCoreArithmeticEqPred306 p e.artinGaloisDef_1360 φ₁ ∧ φ.comp ι = ι.comp φ₁ ∧ τ.1 = ι (X 0)
  core_arithmetic_dvd_lem_44 : MatrixLinearNs1720 p O ∧ Lift p φ ∧ (Ideal.span {(p : O)}).IsMaximal ∧ IsSaturated p ι
  res : Function.Surjective ρ ∧ ρ p = 0 ∧ ρ τ = HahnSeries.single 1 1 ∧
    ∀ y, (∃ f, HahnSeries.ofPowerSeries ℤ _ f = ρ y) ↔ ∃ s, (p : O) ∣ y - ι s
  mem : ∀ d, ∃ θ : MatrixLinearNs1250 1 (MatrixLinearNs1250 1 e.W) →+* O, θ.comp C = ι ∧ θ (X 0) = p * τ⁻¹.1 ^ d ∧ A d = θ.range
  sg : ∃ s : O →+* O, s.comp ι = ι.comp (MvPowerSeries.map e.artinGaloisDef_1360) ∧ s.comp φ = φ.comp s
attribute [instance] PolynomialRingsNs1660.ring
def PolynomialRingsNs1660.PolynomialRingsNs1928 {p : ℕ} {e : Loc p} (r : PolynomialRingsNs1660 e) (d : ℕ) (t : e.w.V) (ev : r.A d →+* e.w.V) : Prop := e.v.ν t.1 < 1 ∧
  (p : ℝ)⁻¹ < e.v.ν t.1 ^ d ∧ (∀ c h, ev ⟨r.ι (C c), h⟩ = e.ι c) ∧ ∀ h, ev ⟨r.τ.1, h⟩ = t
def IsMatrixPrimePropPred2 (Q : ∀ {p : ℕ} (e : Loc p), PolynomialRingsNs1660 e → ℕ → Prop) : Prop := IsMatrixLinearPropPred30 fun e c => ∀ r, Q e r c

def IsIdealPrimeExistsPred12 : Prop := ∀ (p m : ℕ) (A : Type) [CommRing A] (φ₀ : A →+* A), p.Prime → MatrixLinearNs1720 p A → Lift p φ₀ →
  (∃! φ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A, IsCoreArithmeticEqPred306 p φ₀ φ) ∧ (∀ φ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A, IsCoreArithmeticEqPred306 p φ₀ φ → Lift p φ) ∧ MatrixLinearNs1720 p (MatrixLinearNs1250 m A) ∧
  (IsCoreArithmeticDvdPred p A → IsCoreArithmeticDvdPred p (MatrixLinearNs1250 m A)) ∧ (∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → ∀ (j : A →+* B) (τ : Fin m → B),
    (∀ i, τ i ∈ I) → ∃! f : MatrixLinearNs1250 m A →+* B, f.comp C = j ∧ ∀ i, f (X i) = τ i) ∧
  IsAdicComplete (Ideal.span (Set.range (X : _ → MatrixLinearNs1250 m A))) (MatrixLinearNs1250 m A) ∧ IsAdicComplete (Ideal.span (insert (p : MatrixLinearNs1250 m A) (Set.range X))) (MatrixLinearNs1250 m A) ∧
  MatrixLinearNs1720 p (PowerSeries A) ∧ ∃ φ : PowerSeries A →+* PowerSeries A, Lift p φ ∧ φ .X = .X ^ p ∧ ∀ c, φ (.C c) = .C (φ₀ c)
def IsMatrixLinearEqPred1916 : Prop := ∀ (p : ℕ) (A : Type) [CommRing A] (φ : A →+* A) (h : A), p.Prime → IsRegular (p : A) → Lift p φ →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B), MatrixLinearNs1720 p B ∧ Lift p ψ ∧ ψ.comp i = i.comp φ ∧ IsUnit (i h) ∧
    (∀ b, ∃ a k, (p : B) ∣ i h ^ k * b - i a) ∧ (∀ a, (p : B) ∣ i a → ∃ k, (p : A) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (f : A →+* T), IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! g : B →+* T, g.comp i = f
def IsCoreArithmeticEqPred118 : Prop := IsMatrixLinearPropPred30 fun e _ => Nonempty (PolynomialRingsNs1660 e)
def IsIdealMonoExistsPred2 : Prop := IsMatrixPrimePropPred2 fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ MatrixLinearNs1610 p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.PolynomialRingsNs1928 d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.PolynomialRingsNs1928 d t ev → ev y = 0) → y = 0
def IsCoeffExistsPred12 : Prop := IsMatrixPrimePropPred2 fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : MatrixLinearNs1250 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def IsMatrixExistsPred210 : Prop := IsMatrixPrimePropPred2 fun {p} _ r _ => ∀ n (c : CoreArithmeticNs1920 n r.O) (B B' : CoreArithmeticNs1920 n (MatrixLinearNs1250 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : CoreArithmeticNs1920 n (MatrixLinearNs1250 1 _), c = c₀.map r.ι
def MeasurableExpNormStruct : Prop := IsMatrixPrimePropPred2 fun {p} e r _ => ∃ (φ₂ : MatrixLinearNs1250 2 e.W →+* _) (matrixDef_332 : Fin 2 → MatrixLinearNs1250 2 e.W →+* MatrixLinearNs1250 1 e.W) (pr : Fin 2 → MatrixLinearNs1250 1 e.W →+* MatrixLinearNs1250 2 e.W)
  (β : MatrixLinearNs1250 2 e.W →+* PowerSeries r.O), IsCoreArithmeticEqPred306 p e.artinGaloisDef_1360 φ₂ ∧ IsSaturated p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (matrixDef_332 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (matrixDef_332 i) = (matrixDef_332 i).comp φ₂ ∧ constantCoeff.comp (matrixDef_332 i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (matrixDef_332 i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff

def IsCoreArithmeticIffPred100 : Prop := MatrixLinearStruct116 fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : CoreArithmeticNs1920 n A), MatrixLinearNs1720 p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (abelianHeightsDef_598 φ G γ N) ∧
    (∀ k, IsArtinGaloisNeZeroPred6 H Λ k → CoreArithmeticNs3732 H μ γ → (CoreArithmeticNs3732 H μ (k * γ) ↔ CoreArithmeticNs3732 H μ k)) ∧
    ∀ m (ψ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A) G₁ val_fld_2232 Γ, IsCoreArithmeticEqPred306 p φ ψ → ArtinGaloisNs2220 p H μ Λ ψ G G' γ G₁ val_fld_2232 Γ → Pair p H μ Λ ψ N G₁ val_fld_2232 Γ ∧
      G₁.map constantCoeff = G ∧ val_fld_2232.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def IsIdealMemPred14 : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring A) → ∀ g : CoreArithmeticNs1920 _ A,
  IsArtinGaloisNeZeroPred6 H Λ g → MatrixLinearNs1452.IsIdealMemPred4 (IsLocalRing.maximalIdeal A) g 1 → g ∈ MatrixLinearNs1452.G H Λ ⊤
def IsCoreArithmeticExistsPred464 : Prop := MatrixLinearStruct116 fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : CoreArithmeticNs1920 n B), MatrixLinearNs1720 p B → Lift p φ →
  IsCoreArithmeticDvdPred p B → Pair p H μ Λ φ N G G' Γ → IsUnit (artin_galois_exists_of_poly_lem H μ G) → IsUnit (artin_galois_exists_of_poly_lem H μ G') →
  ∃ Z, AbelianHeightsNs112 H μ Λ Z ∧ CoreArithmeticNs3732 H μ (ex H ((p : B) • Z) * abelianHeightsDef_598 φ G Γ N)
variable {p : ℕ} (e : Loc p)
def Loc.CoreArithmeticNs2910 (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l) (b h : CoreArithmeticNs1920 e.s.N e.K) (G : CoreArithmeticNs1920 e.s.N e.W) : Prop := h ∈ MatrixLinearNs1452.G e.H Λ ⊤ ∧ coreArithmeticDef_382 p e.H e.μ Λ G ∧
  b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
def IsCoreArithmeticExistsPred56 (r : PolynomialRingsNs1660 e) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l) (N : ℕ) (b h h' : CoreArithmeticNs1920 e.s.N e.K) (G G' Γ : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)) : Prop := ∃ G₀ G₀' γ,
  e.CoreArithmeticNs2910 Λ b h G₀ ∧ e.CoreArithmeticNs2910 Λ b h' G₀' ∧ h' * γ.map e.W.subtype = (p : e.K) ^ N • h ∧ Pair p e.H e.μ Λ e.artinGaloisDef_1360 N G₀ G₀' γ ∧
  ArtinGaloisNs2220 p e.H e.μ Λ r.φ₁ G₀ G₀' γ G G' Γ ∧ ¬ (p : MatrixLinearNs1250 1 e.W) ∣ artin_galois_exists_of_poly_lem e.H e.μ G ∧ ¬ (p : MatrixLinearNs1250 1 e.W) ∣ artin_galois_exists_of_poly_lem e.H e.μ G'
variable {e} in
def PolynomialRingsNs1660.ArtinGaloisNs2818 (r : PolynomialRingsNs1660 e) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l) (j : ℕ) (Γ : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)) : Prop := ∃ Z, AbelianHeightsNs112 e.H e.μ Λ Z ∧
  CoreArithmeticNs3732 e.H e.μ (ex e.H ((p : r.O) • Z) * Γ.map r.ι) ∧ ∀ i, r.τ.1 ^ j * Z i ∈ r.A j
def IsMvpolyPolyHasDerivEventuallyPred2 : Prop := IsMatrixPrimePropPred2 fun {p} e r c => ∀ Λ b, (∀ h, e.artinGaloisDef_1172 Λ e.μ b h → ∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, ∃ G, e.CoreArithmeticNs2910 Λ b (h * k) G) ∧
  (∀ h G, e.CoreArithmeticNs2910 Λ b h G → b ∈ MatrixLinearNs1452.G e.H Λ ⊤ → e.artinGaloisDef_1172 Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.artinGaloisDef_1172 Λ e.μ b h → e.CoreArithmeticNs2910 Λ b h G₀ → e.CoreArithmeticNs2910 Λ b h' G₀' → e.MatrixLinearNs466 N (h⁻¹ * h') →
    ∃ G G' Γ, IsCoreArithmeticExistsPred56 e r Λ N b h h' G G' Γ ∧ PolynomialRingsLemmasNs (c * p) G ∧ PolynomialRingsLemmasNs c Γ
def IsCoreArithmeticExistsPred418 : Prop := ∀ c₀ : ℕ, IsMatrixPrimePropPred2 fun {p} e r c => ∀ Λ N b h h' G G' Γ, IsCoreArithmeticExistsPred56 e r Λ N b h h' G G' Γ →
  ∃ j, r.ArtinGaloisNs2818 Λ j (abelianHeightsDef_598 r.φ₁ G Γ N) ∧ (PolynomialRingsLemmasNs (c₀ * p) G → PolynomialRingsLemmasNs c₀ Γ → j ≤ c * p ^ N)
def IsIdealExistsPred54 : Prop := IsMatrixPrimePropPred2 fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 _ m R) x G₂ (G : CoreArithmeticNs1920 _ (MatrixLinearNs1250 1 e.W)) g, a.ConvexMeasureSitesNs2 p e.H e.μ ⊤ →
  a.CoreArithmeticNs3798 p → MatrixLinearNs1276 r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.MatrixLinearNs34 e.H.L g →
  coreArithmeticDef_382 p e.H e.μ ⊤ G → CoreArithmeticNs2796 p e.H a r.φ x G₂ → ConvexMeasureCellNs6 r.φ (G.map r.ι) G₂ g → ∃ f k, ConvexMeasureNs1988 p e.H e.μ ⊤ a r.φ₁ G f k ∧
    SchemesCurvesNs588 e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)

end PureShimura.CoreArithmeticNs1734
