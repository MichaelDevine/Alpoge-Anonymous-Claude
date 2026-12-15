import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearNs1250

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix MvPowerSeries CoreArithmeticNs1734
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open Ideal (span)

section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
abbrev polynomial_rings_eq_lem_4420 (A : Type) [CommRing A] : Ideal A := span {(p : A)}
def SchemesCurvesNs418 (η : R →+* S) : Prop := ∃ f : R ⧸ polynomial_rings_eq_lem_4420 p R →+* S ⧸ polynomial_rings_eq_lem_4420 p S, f.Etale ∧ f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp η
def SchemesCurvesNs410 (W : Type) [CommRing W] : Prop := p.Prime ∧ MatrixLinearNs1720 p W ∧ (polynomial_rings_eq_lem_4420 p W).IsMaximal ∧
  ∀ f : Polynomial W, f.Monic → 0 < f.degree → ∃ a, (p : W) ∣ f.eval a
def SchemesCurvesNs752 (φ : R →+* R) (φ' : S →+* S) (i : R →+* S) : Prop :=
  MatrixLinearNs1720 p S ∧ (polynomial_rings_eq_lem_4420 p S).IsMaximal ∧ Lift p φ' ∧ φ'.comp i = i.comp φ ∧ SchemesCurvesNs418 p i
structure SchemesCurvesNs794 (W : Type) [CommRing W] (m : ℕ) where
  S : Type
  [ring : CommRing S]
  j : W →+* S
  t : Fin m → S
  pad : MatrixLinearNs1720 p S
  measurableDef_2 : SchemesCurvesNs418 p (MvPolynomial.eval₂Hom j t)
attribute [instance] SchemesCurvesNs794.ring
variable {p} {m : ℕ} (U V : SchemesCurvesNs794 p W m)
def MatrixLinearNs2814 (π : U.S →+* V.S) : Prop := π.comp U.j = V.j ∧ ∀ i, π (U.t i) = V.t i
def SchemesCurvesNs794.CoreArithmeticStepNs2 : Set (U.S →+* W) := {z | z.comp U.j = RingHom.id W}
def SchemesCurvesNs794.CoreArithmeticNs3878 (𝒪 : Set (U.S →+* W)) : Prop := ∀ f, (∀ z ∈ U.CoreArithmeticStepNs2, z ∈ 𝒪 → (p : W) ∣ z f) → (p : U.S) ∣ f
abbrev SchemesCurvesNs794.AbelianHeightsNs490 : Prop := (polynomial_rings_eq_lem_4420 p U.S).IsPrime
def SchemesCurvesNs794.WittSubspaceNs304 (z : U.S →+* W) (θ : U.S →+* MatrixLinearNs1250 m W) : Prop :=
  θ.comp U.j = C ∧ constantCoeff.comp θ = z ∧ ∀ i, θ (U.t i) = C (z (U.t i)) + X i
variable {U V}
def PolynomialRingsNs922 (π : U.S →+* V.S) (z : U.S →+* W) (s : Set V.S) : Prop := ∃ (B Q : Type) (_ : CommRing B) (_ : CommRing Q) (θ : U.S →+* B)
  (r : B →+* MatrixLinearNs1250 m W) (β : B →+* Q) (F : V.S →+* Q), U.WittSubspaceNs304 z (r.comp θ) ∧ IsSaturated p β ∧ IsRegular (p : Q) ∧ F.comp π = β.comp θ ∧
    ∀ u ∈ s, F u ∈ β.range
end
def SchemesCurvesStruct138 (Q : ∀ (p : ℕ) {W : Type} [CommRing W] {m : ℕ}, SchemesCurvesNs794 p W m → Prop) : Prop :=
  ∀ p (W : Type) [CommRing W] m (U : SchemesCurvesNs794 p W m), SchemesCurvesNs410 p W → Q p U
def IsPrimeEqPred6 (Q : ∀ (_ : ℕ) {R S : Type} [CommRing R] [CommRing S], (R →+* S) → ∀ (A : Type) [CommRing A], Prop) : Prop :=
  ∀ (p : ℕ) (R S A : Type) [CommRing R] [CommRing S] [CommRing A] (η : R →+* S), p.Prime → MatrixLinearNs1720 p S → SchemesCurvesNs418 p η → Q p η A

def IsIdealExistsPred70 : Prop := IsPrimeEqPred6 fun p R S _ _ η B _ => ∀ I : Ideal B, IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (y : S →+* B ⧸ I),
  y.comp η = (Ideal.Quotient.mk I).comp x → ∃! y' : S →+* B, (Ideal.Quotient.mk I).comp y' = y ∧ y'.comp η = x
def IsArtinGaloisExistsPred496 : Prop := ∀ (p : ℕ) (A T : Type) [CommRing A] [CommRing T] (f : A ⧸ polynomial_rings_eq_lem_4420 p A →+* T), IsRegular (p : A) → f.Etale →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (q : B →+* T), MatrixLinearNs1720 p B ∧ Function.Surjective q ∧ RingHom.ker q = polynomial_rings_eq_lem_4420 p B ∧
    q.comp i = f.comp (Ideal.Quotient.mk _)
def IsMatrixPrimeNormExistsPred4 : Prop := IsPrimeEqPred6 fun p R S _ _ η A _ => ∀ x : R →+* A, IsRegular (p : A) → ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
  (y : S →+* B), MatrixLinearNs1720 p B ∧ SchemesCurvesNs418 p i ∧ y.comp η = i.comp x ∧ ∀ (T : Type) [CommRing T] (u : A →+* T) (v : S →+* T),
    IsAdicComplete (polynomial_rings_eq_lem_4420 p T) T → v.comp η = u.comp x → ∃! w : B →+* T, w.comp i = u ∧ w.comp y = v
def SumStruct6 : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S), f.Etale → ∃ (n : ℕ) (a b : Fin n → S), ∑ l, a l * b l = 1 ∧
  ∀ (T : Type) [CommRing T] (x y : S →+* T), x.comp f = y.comp f → ∀ s, (∑ l, x (a l) * y (b l)) * (x s - y s) = 0
def IsAbsSumLePred38 : Prop := SchemesCurvesStruct138 fun p W _ m U => IsNoetherianRing U.S ∧ (polynomial_rings_eq_lem_4420 p U.S).IsRadical ∧
  (∀ 𝔪 : Ideal U.S, 𝔪.IsMaximal → ∃ z ∈ U.CoreArithmeticStepNs2, 𝔪 = (polynomial_rings_eq_lem_4420 p W).comap z) ∧ U.CoreArithmeticNs3878 Set.univ ∧
  (∀ h, ∃ (V : SchemesCurvesNs794 p W m) (π : U.S →+* V.S), MatrixLinearNs2814 U V π ∧ IsUnit (π h) ∧ (∀ b, ∃ a k, (p : V.S) ∣ π h ^ k * b - π a) ∧
    (∀ a, (p : V.S) ∣ π a → ∃ k, (p : U.S) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (polynomial_rings_eq_lem_4420 p T) T → IsUnit (u h) → ∃! w : V.S →+* T, w.comp π = u) ∧
  ∃ (n : ℕ) (ε : Fin n → U.S), CompleteOrthogonalIdempotents ε ∧ ∀ i, (span {(p : U.S), 1 - ε i}).IsPrime
def IsDetNeZeroPred8 : Prop := SchemesCurvesStruct138 fun p _ _ _ U => ∀ z ∈ U.CoreArithmeticStepNs2, (∃! θ, U.WittSubspaceNs304 z θ) ∧ ∀ θ, U.WittSubspaceNs304 z θ → ∀ r h,
  θ r ∈ span {(p : MatrixLinearNs1250 _ _), θ h} → ∃ s, IsUnit (z s) ∧ s * r ∈ span {(p : U.S), h}
def IsMvpolyPolyDetExistsPred6 : Prop := SchemesCurvesStruct138 fun p _ _ m U => (∀ V π, MatrixLinearNs2814 U V π → SchemesCurvesNs418 p π) ∧ ∃ d : Fin m → MatrixLinearRingNs4 U.S,
  (∀ i, (∀ w, d i (U.j w) = 0) ∧ ∀ l, d i (U.t l) = if i = l then 1 else 0) ∧
  (∀ (T : Type) [CommRing T] (u : U.S →+* T) (δ : MatrixLinearRingNs4 T), IsHausdorff (polynomial_rings_eq_lem_4420 p T) T → ∀ f, δ (u f) = ∑ i, u (d i f) * δ (u (U.t i))) ∧
  ∀ τ : Fin m → U.S, IsUnit (of fun i l => d i (τ l)).det → SchemesCurvesNs418 p (MvPolynomial.eval₂Hom U.j τ)
def IsIdealPrimeAbsExistsPred2 : Prop := SchemesCurvesStruct138 fun p W _ _ U => (∀ 𝒪, U.CoreArithmeticNs3878 𝒪 → ∀ (i : ℕ) f, (∀ z ∈ U.CoreArithmeticStepNs2, z ∈ 𝒪 → (p : W) ^ i ∣ z f) → (p : U.S) ^ i ∣ f) ∧
  ∀ V π, MatrixLinearNs2814 U V π → (∀ 𝒪, U.CoreArithmeticNs3878 𝒪 → V.CoreArithmeticNs3878 {z | z.comp π ∈ 𝒪}) ∧ (∀ 𝒪, V.AbelianHeightsNs490 → U.CoreArithmeticNs3878 ((·.comp π) '' 𝒪) → V.CoreArithmeticNs3878 𝒪) ∧
    (U.AbelianHeightsNs490 → Nontrivial V.S → IsSaturated p π ∧ ∃ h, ¬ (p : U.S) ∣ h ∧ ∀ z ∈ U.CoreArithmeticStepNs2, IsUnit (z h) → ∃ z' : V.S →+* W, z'.comp π = z) ∧
    ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ Q'.comap π = P
def MvpolyPolyStruct196 : Prop := SchemesCurvesStruct138 fun p W _ m U => U.AbelianHeightsNs490 → ∀ P : Polynomial U.S, P ≠ 0 → ∃ (h : U.S) (V : SchemesCurvesNs794 p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ MatrixLinearNs2814 U V π ∧ ∀ z ∈ U.CoreArithmeticStepNs2, IsUnit (z h) → ∀ θ u, U.WittSubspaceNs304 z θ → P.eval₂ θ u = 0 →
    ∃ θ' : V.S →+* MatrixLinearNs1250 m W, θ'.comp π = θ ∧ θ' y = u
def IsTotDegExistsPred4 : Prop := SchemesCurvesStruct138 fun p W _ _ U => ∀ V π u, MatrixLinearNs2814 U V π → U.AbelianHeightsNs490 → Nontrivial V.S →
  ((∀ z ∈ V.CoreArithmeticStepNs2, ∀ z' : V.S →+* W, z.comp π = z'.comp π → (p : W) ∣ z u - z' u) → ∀ z ∈ U.CoreArithmeticStepNs2, PolynomialRingsNs922 π z {u} →
    ∃ s r, IsUnit (z s) ∧ (p : V.S) ∣ π s * u - π r) ∧
  ((∀ z ∈ V.CoreArithmeticStepNs2, ∀ z' : V.S →+* W, z.comp π = z'.comp π → z u = z' u) → (∀ z ∈ U.CoreArithmeticStepNs2, PolynomialRingsNs922 π z {u}) → u ∈ π.range)
def IsAbsEventuallyPred4 : Prop := SchemesCurvesStruct138 fun p W _ m U => ∀ (κ O : Type) [CommRing O] (y : U.S →+* O) (w : κ → O) (𝒪 : Set ((Fin m → W) × (κ → W))) (i : ℕ),
  (polynomial_rings_eq_lem_4420 p O).IsMaximal → (∀ f : MvPolynomial (Fin m ⊕ κ) W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ MvPolynomial.eval (Sum.elim o.1 o.2) f) →
    (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y ∘ U.t) w)) → ∀ F : MvPolynomial κ U.S,
      (∀ o ∈ 𝒪, ∀ z ∈ U.CoreArithmeticStepNs2, z ∘ U.t = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) → (p : O) ^ i ∣ F.eval₂ y w
def IsPolyValExistsPred2 : Prop := (IsPrimeEqPred6 fun p R S _ _ η O _ => ∀ φ (x : R →+* O) (Q : Ideal S), SchemesCurvesNs752 p φ φ (RingHom.id O) → Q.IsPrime →
    Q.comap η = (polynomial_rings_eq_lem_4420 p O).comap x → ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T) (y : S →+* T), SchemesCurvesNs752 p φ ψ i ∧
      y.comp η = i.comp x ∧ Q = (polynomial_rings_eq_lem_4420 p T).comap y) ∧
  ∀ (p : ℕ) (O S : Type) [CommRing O] [CommRing S] φ ψ (i : O →+* S) u, p.Prime → SchemesCurvesNs752 p φ φ (RingHom.id O) → SchemesCurvesNs752 p φ ψ i →
    (∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T), SchemesCurvesNs752 p ψ χ γ → SchemesCurvesNs752 p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u) → u ∈ i.range
abbrev mvpolyPolyIdealDef_138 (k : Type) [Field k] := algebraMap (PowerSeries k) (LaurentSeries k)
def SeparableStruct : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (LaurentSeries k) K]
  [FiniteDimensional (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K], ∃ ρ : K ≃+* LaurentSeries k,
    (∀ c, ρ (algebraMap _ K (mvpolyPolyIdealDef_138 k (.C c))) = mvpolyPolyIdealDef_138 k (.C c)) ∧
    ∀ u, ρ u ∈ (mvpolyPolyIdealDef_138 k).range ↔ ((algebraMap _ K).comp (mvpolyPolyIdealDef_138 k)).IsIntegralElem u
def IsSchemesCurvesExistsPred32 : Prop := IsMatrixPrimePropPred2 fun {p} e r _ => ∀ m (U V : SchemesCurvesNs794 p e.W m) π, MatrixLinearNs2814 U V π → U.AbelianHeightsNs490 → Nontrivial V.S → ∀ z ∈ U.CoreArithmeticStepNs2,
  ∃ (f : U.S →+* MatrixLinearNs1250 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f

section
variable (p : ℕ) {n l m : ℕ} (H : ArtinGaloisNs1828 n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
def IsSchemesCurvesMemPred4 (g : CoreArithmeticNs1920 n A) : Prop := MatrixLinearNs34 H.L g ∧ ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring F)
abbrev LinearRecurrenceNatNs8 (k : ℕ) : CoreArithmeticNs1920 n A → CoreArithmeticNs1920 n A → Prop := MatrixLinearNs1452.IsIdealMemPred4 (span {(p : A) ^ k})
def PolynomialRingsNs1530 : Set (CoreArithmeticNs1920 n W) := {g | g ∈ MatrixLinearNs1452.G H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) ⊤ ∧ g.map σ = g}
def cont_eq_lem_108 (N : ℕ) (ν : Fin l → ℤ) (A : Type) [CommRing A] : CoreArithmeticNs1920 n A := diagonal fun i => (p : A) ^ (2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat
def AbelianHeightsNs22 (N : ℕ) : Set (CoreArithmeticNs1920 n W) := {x | ∃ ν, ∃ g ∈ PolynomialRingsNs1530 H μ σ, (∀ i, |H.wt i ⬝ᵥ ν| ≤ N) ∧ x = cont_eq_lem_108 p H μ N ν W * g}
def MatrixLinearNs1762 (π : CoreArithmeticNs1920 n A) (i : Fin n) : Prop := π * π = π ∧ (∀ y, Commute π (ad H.L A y)) ∧ π *ᵥ Pi.single i 1 = Pi.single i 1
def IsMvpolyPolyTotDegEqZeroPred2 (π : CoreArithmeticNs1920 n A) (i : Fin n) (ν : Fin l → ℤ) : Prop := H.wt i ⬝ᵥ ν = 0 ∧ ∀ j, π *ᵥ Pi.single j 1 = 0 → H.wt j ⬝ᵥ ν = 0
def ConvexMeasureNs1308 (k : ℕ) (G : CoreArithmeticNs1920 n A) : Prop := ∃ u, IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u ∧ LinearRecurrenceNatNs8 p k u 1 ∧ G = coeffDef_30 p H μ A * u
structure PolynomialRingsNs1006 (k : ℕ) (a : CoreArithmeticNs812 n m R) (U : SchemesCurvesNs794 p W m) where
  x : R →+* U.S
  c : CoreArithmeticNs812 n m U.S
  e : CoreArithmeticNs1920 n U.S
  coreArithmeticDef_1672 : ∀ i, x (a.t i) = U.t i ∧ c.t i = U.t i
  ok : c.ConvexMeasureSitesNs2 p H μ ⊤ ∧ c.φ.comp U.j = U.j.comp σ ∧ ConvexMeasureNs1308 p H μ k c.G
  fr : IsSchemesCurvesMemPred4 H e ∧ CoreArithmeticNs3732 H μ e ∧ (∀ d, IsSumEqPred30 H a c d x (RingHom.id _) e) ∧ ∃ G, CoreArithmeticNs2796 p H a c.φ x G ∧ ConvexMeasureCellNs6 c.φ G c.G e
variable {p H μ σ} {k : ℕ} {a : CoreArithmeticNs812 n m R} {U J : SchemesCurvesNs794 p W m}
structure IsMatrixInjIffPred (I : PolynomialRingsNs1006 p H μ σ k a J) (π : U.S →+* J.S) (x : R →+* U.S) : Prop where
  hm : MatrixLinearNs2814 U J π ∧ I.x = π.comp x ∧ π.Finite ∧ IsSaturated p π
  un : ∀ (A : Type) [CommRing A] φ (y : U.S →+* A) G G' ε, MatrixLinearNs1720 p A → Lift p φ → CoreArithmeticNs2796 p H a φ (y.comp x) G → IsSchemesCurvesMemPred4 H ε → CoreArithmeticNs3732 H μ ε →
    ConvexMeasureNs1308 p H μ k G' → ConvexMeasureCellNs6 φ G G' ε → ∃! z : J.S →+* A, z.comp π = y ∧ LinearRecurrenceNatNs8 p k (I.e.map z) ε
  tr : ∀ (A : Type) [CommRing A] (z z' : J.S →+* A), MatrixLinearNs1720 p A → (polynomial_rings_eq_lem_4420 p A).IsPrime → z.comp π = z'.comp π →
    ∃ g ∈ PolynomialRingsNs1530 H μ σ, LinearRecurrenceNatNs8 p k (I.e.map z') (g.map (z.comp J.j) * I.e.map z)
def PolynomialRingsNs1006.MatrixLinearNs760 (I : PolynomialRingsNs1006 p H μ σ k a U) (I' : PolynomialRingsNs1006 p H μ σ k a J) (π : U.S →+* J.S) : Prop := MatrixLinearNs2814 U J π ∧ I'.x = π.comp I.x ∧
  I'.e = I.e.map π ∧ I'.c.φ.comp π = π.comp I.c.φ ∧ I'.c.G = I.c.G.map π ∧ ∀ i, I'.c.A i = π ∘ I.c.A i
end
def IsSchemesCurvesPropPred62 (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : ArtinGaloisNs1828 n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → CoreArithmeticNs812 n m R →
    SchemesCurvesNs794 p W m → Prop) : Prop := IsCoreArithmeticPropPred68 fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : SchemesCurvesNs794 p W m), SchemesCurvesNs410 p W → Lift p σ → Q p H μ σ a U
def IsSchemesCurvesMemPred28 : Prop := MatrixLinearStruct116 fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : CoreArithmeticNs1920 _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  MatrixLinearNs34 H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring F) → IsSchemesCurvesMemPred4 H g
def IsPolynomialRingsEqPred730 : Prop := MatrixLinearStruct116 fun p _ _ H _ Λ _ => ∀ (A : Type) [CommRing A] (g : CoreArithmeticNs1920 _ A) (k : ℕ), MatrixLinearNs1720 p A → 0 < k →
  IsArtinGaloisNeZeroPred6 H Λ (g.map (Ideal.Quotient.mk (span {(p : A) ^ k}))) → ∃ g', IsArtinGaloisNeZeroPred6 H Λ g' ∧ LinearRecurrenceNatNs8 p k g' g
def IsSchemesCurvesIffPred44 : Prop := IsSchemesCurvesPropPred62 fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (artin_galois_exists_of_poly_lem H μ (a.G.map x)) →
    ∃ I : PolynomialRingsNs1006 p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : PolynomialRingsNs1006 p H μ σ k a U), (∀ V π, MatrixLinearNs2814 U V π → ∃ I', I.MatrixLinearNs760 I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, MatrixLinearNs1720 p A → Lift p φ → CoreArithmeticNs2796 p H a φ (z.comp I.x) G → (CoreArithmeticNs3732 H μ G ↔ z.comp I.c.φ = φ.comp z)
def IsPolynomialRingsEqPred1440 : Prop := MatrixLinearStruct116 fun p n _ H μ _ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) (u : CoreArithmeticNs1920 n A) (k : ℕ), MatrixLinearNs1720 p A → Lift p φ →
  IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u → IsSchemesCurvesMemPred4 H u → ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : CoreArithmeticNs1920 n B), MatrixLinearNs1720 p B ∧ SchemesCurvesNs418 p i ∧
    i.Finite ∧ (∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap i = P) ∧ Lift p ψ ∧
    ψ.comp i = i.comp φ ∧ IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) h ∧ LinearRecurrenceNatNs8 p k (h.map ψ * u.map i) h ∧ ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε,
      MatrixLinearNs1720 p T → Lift p χ → χ.comp y = y.comp φ → IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) ε → LinearRecurrenceNatNs8 p k (ε.map χ * u.map y) ε →
        ∃! z : B →+* T, z.comp i = y ∧ LinearRecurrenceNatNs8 p k (h.map z) ε
def IsSchemesCurvesExistsPred92 : Prop := IsSchemesCurvesPropPred62 fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : PolynomialRingsNs1006 p H μ σ 0 a U) k,
  (∀ u : CoreArithmeticNs1920 n U.S, I₀.c.G = coeffDef_30 p H μ U.S * u → IsSchemesCurvesMemPred4 H u) →
  ∃ (J : SchemesCurvesNs794 p W m) (I : PolynomialRingsNs1006 p H μ σ k a J) (π : U.S →+* J.S), IsMatrixInjIffPred I π I₀.x
def IsSchemesCurvesExistsPred76 : Prop := IsSchemesCurvesPropPred62 fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : PolynomialRingsNs1006 p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, MatrixLinearNs1720 p A →
  Lift p φ → CoreArithmeticNs2796 p H I.c φ z G → (∃ Z u, AbelianHeightsNs112 H μ ⊤ Z ∧ IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u ∧ LinearRecurrenceNatNs8 p k u 1 ∧ G = coeffDef_30 p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ AbelianHeightsNs22 p H μ σ N, ∃ G', coreArithmeticDef_382 p H μ ⊤ G' ∧ ConvexMeasureCellNs6 φ G G' (x.map (z.comp U.j))
def IsSchemesCurvesEqPred224 : Prop := IsCoreArithmeticPropPred68 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : CoreArithmeticNs812 _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.ConvexMeasureSitesNs2 p H μ Λ' → (∀ i, IsSumEqPred30 H a a' (a.d i) (RingHom.id R) η Γ) → CoreArithmeticNs2796 p H a' a.φ η G' → ConvexMeasureCellNs6 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    MatrixLinearNs1720 p A → Lift p φ → CoreArithmeticNs2796 p H a φ z G₁ → CoreArithmeticNs2796 p H a' φ (z.comp η) G₂ → ConvexMeasureCellNs6 φ G₁ G₂ (Γ.map z)
def IsMvpolyPolyMemPred14 : Prop := IsCoreArithmeticPropPred68 fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : CoreArithmeticNs812 n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → CoreArithmeticNs1920 n (MvPowerSeries ι A)) Γ', MatrixLinearNs1720 p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, CoreArithmeticNs3732 H μ (Γ s) ∧ ∀ d : MatrixLinearRingNs4 (MvPowerSeries ι A), (∀ c, d (C c) = 0) → IsSumEqPred30 H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def ContClosedLogStruct : Prop := IsMatrixLinearPropPred30 fun {p} e _ => ∀ N, (∀ Γ : CoreArithmeticNs1920 e.s.N e.W, CoreArithmeticNs3786 p e.H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) N Γ → LinearRecurrenceNatNs8 p (2 * N + 1) (Γ.map e.artinGaloisDef_1360) Γ →
    ∃ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, ∃ g, MatrixLinearNs34 e.H.L g ∧ Γ * coeffDef_30 p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (CoreArithmeticNs1920 e.s.N e.W), ↑s ⊆ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N ∧ ∀ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, ∃! x', x' ∈ s ∧
    ∃ g : CoreArithmeticNs1920 e.s.N e.W, IsUnit g ∧ x = g * x'
def IsArtinGaloisExistsPred476 : Prop := IsMatrixLinearPropPred30 fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, SchemesCurvesNs752 p φ φ (RingHom.id O) →
  AbelianHeightsNs112 e.H e.μ ⊤ Z → IsArtinGaloisNeZeroPred6 e.H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) u → LinearRecurrenceNatNs8 p (4 * N + 1) u 1 → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (coeffDef_30 p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, ∃ g, MatrixLinearNs34 e.H.L g ∧
    abelianHeightsDef_598 φ (coeffDef_30 p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def CoreArithmeticNs2332 : Prop := IsMatrixPrimePropPred2 fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : CoreArithmeticNs812 _ m R) (a' : CoreArithmeticNs812 _ m R') (U V : SchemesCurvesNs794 p e.W m) N
  (I : PolynomialRingsNs1006 p e.H e.μ e.artinGaloisDef_1360 (4 * N + 1) a U) (I' : PolynomialRingsNs1006 p e.H e.μ e.artinGaloisDef_1360 (4 * N + 1) a V) π, ∀ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* MatrixLinearNs1250 1 e.W) (F : V.S →+* r.O), a.ConvexMeasureSitesNs2 p e.H e.μ ⊤ → a'.ConvexMeasureSitesNs2 p e.H e.μ ⊤ → I.MatrixLinearNs760 I' π →
    MatrixLinearNs34 e.H.L g → CoreArithmeticNs3732 e.H e.μ g → (∀ d, IsSumEqPred30 e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → CoreArithmeticNs2796 p e.H a' I'.c.φ y G' →
    ConvexMeasureCellNs6 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → MatrixLinearNs1276 r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      PolynomialRingsNs922 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
def IsSchemesCurvesExistsPred24 : Prop := IsMatrixLinearPropPred30 fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (CoreArithmeticNs1920 e.s.N e.W)), ↑S ⊆ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360 →
  (∀ g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, LinearRecurrenceNatNs8 p k g 1 ∨ g ∈ MatrixLinearNs1452.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    MatrixLinearNs1762 e.H π i ∧ (∀ ν (u : e.Wˣ), IsMvpolyPolyTotDegEqZeroPred2 e.H π i ν → e.artinGaloisDef_1360 u = u → LinearRecurrenceNatNs8 p 1 (h * e.H.tensorPower ν u) (e.H.tensorPower ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360
def IsSchemesCurvesExistsPred124 : Prop := MatrixLinearStruct116 fun p _ _ H μ Λ _ => ∀ (W : Type) [CommRing W] (σ : W →+* W) m (c : CoreArithmeticNs812 _ m (MatrixLinearNs1250 m W)), MatrixLinearNs1720 p W → c.ConvexMeasureSitesNs2 p H μ Λ →
  (∀ i, c.t i = X i ∧ constantCoeff (c.φ (X i)) = 0 ∧ ∀ w, c.d i (C w) = 0) → c.φ.comp C = C.comp σ → c.G = coeffDef_30 p H μ _ →
  (∀ i, AbelianHeightsNs112 H μ Λ (c.A i)) ∧ ∀ b, ∃! q, constantCoeff q = 1 ∧ c.φ q = q ^ p ∧ ∀ i, c.d i q = q * c.A i b

end PureShimura.ArtinGaloisNs1838
