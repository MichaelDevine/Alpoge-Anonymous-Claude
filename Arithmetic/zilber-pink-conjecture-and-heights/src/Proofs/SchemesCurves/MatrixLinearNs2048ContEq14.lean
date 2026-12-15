import Proofs.ArtinGalois.ArtinGaloisNs1350AlgebraicNumbers
import Proofs.SchemesCurves.CoreArithmeticNs3762MatrixLinearNs510
import Proofs.ComplexAnalytic.MatrixLinearNs826AnalyticTendstoNorm

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048
open Matrix MvPolynomial Filter Topology
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is AlgebraicNumbers)
open CoreArithmeticNs3762 (WittSubspaceNs8 Frame IsMatrixEqPred52 CoreArithmeticNs3732 coeff_deg_sum_mem_lem)

section
variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {N N' n : ℕ}
def cont_eq_lem_14 (c : Fin N → CoreArithmeticNs1920 N A) (x : IsPolynomialRingsEqPred490 N A) : CoreArithmeticNs1920 N A := ∑ i, x i • c i
def Lie (c : Fin N → CoreArithmeticNs1920 N A) : Prop := (∀ i j k, c i k j = -c j k i) ∧ ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k
def artin_galois_le_lem_2234 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) : MvPolynomial (Fin N') B :=
  eval₂ (C.comp φ) (g.map C *ᵥ X) Q
variable (A N n) in
structure MatrixLinearNs1610 where
  t : Fin n → A
  d : Fin n → Derivation ℤ A A
  c : Fin N → CoreArithmeticNs1920 N A
  h : IsPolynomialRingsEqPred490 N A
  Γ : Fin n → CoreArithmeticNs1920 N A
  l : Matrix (Fin n) (Fin N) A
  τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A
namespace MatrixLinearNs1610
variable (P : MatrixLinearNs1610 A N n) (φ : A →+* B)
def ad (x : IsPolynomialRingsEqPred490 N B) : CoreArithmeticNs1920 N B := cont_eq_lem_14 (fun i => (P.c i).map φ) x
def mvpoly_poly_ideal_eq_zero_lem_10 (w : List (Fin n)) (b : Fin n) : IsPolynomialRingsEqPred490 N A := w.foldr (fun i r => P.d i ∘ r + r ᵥ* P.Γ i) (P.l b)
def convex_measure_le_lem_46 (d : Derivation ℤ B B) : CoreArithmeticNs1920 N B := ∑ j, d (φ (P.t j)) • (P.Γ j).map φ
def LinearRecurrenceNatNs8 (d : Derivation ℤ B B) : Prop := ∀ a, d (φ a) = ∑ j, d (φ (P.t j)) * φ (P.d j a)
structure ConvexMeasureSitesNs2 : Prop where
  dt : ∀ i j, P.d i (P.t j) = (if i = j then 1 else 0) ∧ ∀ a, P.d i (P.d j a) = P.d j (P.d i a)
  lie : Lie P.c
  matrixLinearDef_1292 : cont_eq_lem_14 P.c P.h ^ 3 = cont_eq_lem_14 P.c P.h ∧ P.l * cont_eq_lem_14 P.c P.h = -P.l
  deriv_sum_eq_of_coeff_lem : ∀ i j, P.Γ i * P.c j - P.c j * P.Γ i = (P.c j).map (P.d i) + cont_eq_lem_14 P.c ((P.Γ i)ᵀ j)
  polynomial_rings_eq_of_inj_lem_26 : ∀ i j, (P.Γ j).map (P.d i) - (P.Γ i).map (P.d j) = P.Γ i * P.Γ j - P.Γ j * P.Γ i
  sumDef_80 : ∀ i b, P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b ⬝ᵥ P.h = if i = b then -1 else 0
  gen : Submodule.span A {r | ∃ w b, r = P.mvpoly_poly_ideal_eq_zero_lem_10 w b} = ⊤
structure ArtinGaloisNs82 (P' : MatrixLinearNs1610 A' N n) (φ' : A' →+* B) (D : Fin n → Derivation ℤ B B) (c : CoreArithmeticNs1920 N B) : Prop where
  ext : ∀ i, (∀ a, D i (φ a) = φ (P.d i a)) ∧ P'.LinearRecurrenceNatNs8 φ' (D i)
  lie : IsUnit c ∧ ∀ x, c * P.ad φ x = P'.ad φ' (c *ᵥ x) * c
  convexMeasureDef_370 : P'.ad φ' (φ' ∘ P'.h) *ᵥ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h
  flat : ∀ i, c.map (D i) + c * (P.Γ i).map φ = P'.convex_measure_le_lem_46 φ' (D i) * c
  jac : P'.l.map φ' * c = (of fun b i => D i (φ' (P'.t b))) * P.l.map φ
def CoreArithmeticNs3786 (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (P' : MatrixLinearNs1610 B N n) : Prop := P'.h = φ ∘ P.h ∧ P'.l = P.l.map φ ∧
  (∀ i, P'.c i = (P.c i).map φ) ∧ (∀ Q ∈ 𝒬, P'.τ Q = MvPolynomial.map φ (P.τ Q)) ∧
    ∀ i, P'.t i = φ (P.t i) ∧ P'.Γ i = (P.Γ i).map φ ∧ ∀ a, P'.d i (φ a) = φ (P.d i a)
end MatrixLinearNs1610
def convexMeasureDef_422 (s : WittSubspaceNs8) (B : Type) [CommRing B] : CoreArithmeticNs1920 s.N B := diagonal fun a => ((s.w a : ℕ) : B) - 1
variable {s : WittSubspaceNs8} (P : MatrixLinearNs1610 A s.N n) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (φ : A →+* B) (g : CoreArithmeticNs1920 s.N B)
def ArtinGaloisNs1534 : Prop := IsUnit g ∧ (∀ x, g * P.ad φ x = ad s.L B (g *ᵥ x) * g) ∧ g * P.ad φ (φ ∘ P.h) = convexMeasureDef_422 s B * g
def MatrixLinearNs62 : Prop := ArtinGaloisNs1534 P φ g ∧ ∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q)
def ArtinGaloisNs2926 (d : Derivation ℤ B B) (a : IsPolynomialRingsEqPred490 s.N B) : Prop := P.LinearRecurrenceNatNs8 φ d ∧ g.map d + g * P.convex_measure_le_lem_46 φ d = ad s.L B a * g
def IsPrimeExistsPred230 : Prop := ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
  (x : A →+* k), (∀ a, x a ^ p ^ e = x a) → ∃ (R : Type) (_ : CommRing R) (ι : A →+* R) (g : CoreArithmeticNs1920 s.N R) (y : R →+* k),
    ι.Etale ∧ MatrixLinearNs62 P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
end
def CoreArithmeticNs1252 (s : WittSubspaceNs8) (B : Type) [CommRing B] : Prop := IsUnit (2 : B) ∧ IsUnit (matrix_linear_mem_lem_2370 s.L B).det
def IsMatrixLinearEqPred658 (Q : ∀ (s : WittSubspaceNs8) {A B : Type} [CommRing A] [CommRing B], MatrixLinearNs1610 A s.N s.m → (A →+* B) → Prop) : Prop :=
  ∀ (s : WittSubspaceNs8) (A B : Type) [CommRing A] [CommRing B] (P : MatrixLinearNs1610 A s.N s.m) (φ : A →+* B), P.ConvexMeasureSitesNs2 → CoreArithmeticNs1252 s B → Q s P φ
def IsIdealExistsPred28 : Prop := IsMatrixLinearEqPred658 fun s {_ B} _ _ P φ => ∀ (I : Ideal B) (g : CoreArithmeticNs1920 s.N B), I * I = ⊥ →
  ArtinGaloisNs1534 P ((Ideal.Quotient.mk I).comp φ) (g.map (Ideal.Quotient.mk I)) → ∃ g', ArtinGaloisNs1534 P φ g' ∧ ∀ i j, (g' - g) i j ∈ I
def IsConvexMeasureExistsPred152 : Prop := IsMatrixLinearEqPred658 fun s {_ B} _ _ P φ => ∀ g, ArtinGaloisNs1534 P φ g → (∀ d, P.LinearRecurrenceNatNs8 φ d → ∃! a, ArtinGaloisNs2926 P φ g d a) ∧
  (∀ d d' a a', ArtinGaloisNs2926 P φ g d a → ArtinGaloisNs2926 P φ g d' a' → (∀ b, d (d' b) = d' (d b)) → d ∘ a' - d' ∘ a = ad s.L B a *ᵥ a') ∧
  ∀ (d : Fin s.m → Derivation ℤ B B) (a : Fin s.m → IsPolynomialRingsEqPred490 s.N B), (∀ i, ArtinGaloisNs2926 P φ g (d i) (a i)) →
    IsUnit (of fun i j => d i (φ (P.t j))).det → IsUnit (of fun i j => a i (s.low j).1).det
def IsSumEqPred52 : Prop := ∀ (s : WittSubspaceNs8) (A A' B R : Type) [CommRing A] [CommRing A'] [CommRing B] [CommRing R] (P : MatrixLinearNs1610 A s.N s.m)
  (P' : MatrixLinearNs1610 A' s.N s.m) φ φ' D (c : CoreArithmeticNs1920 s.N B) (β : B →+* R) g g', CoreArithmeticNs1252 s R → P.ArtinGaloisNs82 φ P' φ' D c → ArtinGaloisNs1534 P (β.comp φ) g →
    ArtinGaloisNs1534 P' (β.comp φ') g' → CoreArithmeticNs3732 (g' * c.map β * g⁻¹) ∧ IsMatrixEqPred52 s 1 (g' * c.map β * g⁻¹) ∧ ∀ d a a', ArtinGaloisNs2926 P (β.comp φ) g d a →
      ArtinGaloisNs2926 P' (β.comp φ') g' d a' → (∀ b, d (β b) = ∑ j, d (β (φ (P.t j))) * β (D j b)) →
        (g' * c.map β * g⁻¹).map d + g' * c.map β * g⁻¹ * ad s.L R a = ad s.L R a' * (g' * c.map β * g⁻¹)
def CoreArithmeticNs1416 : Prop := ∀ (N n : ℕ) (A A' B : Type) [CommRing A] [CommRing A'] [CommRing B] (P : MatrixLinearNs1610 A N n) (P' : MatrixLinearNs1610 A' N n) φ φ' D
  (c : CoreArithmeticNs1920 N B) (J : CoreArithmeticNs1920 n B), P.ConvexMeasureSitesNs2 → P'.ConvexMeasureSitesNs2 → P.ArtinGaloisNs82 φ P' φ' D c → (of fun b i => D i (φ' (P'.t b))) * J = 1 →
    (∀ c', P.ArtinGaloisNs82 φ P' φ' D c' → c' = c) ∧ ∀ S : Subring B, φ.range ≤ S → φ'.range ≤ S → (∀ i, ∀ a ∈ S, D i a ∈ S) →
      (∀ i j, J i j ∈ S) → ∀ i j, c i j ∈ S ∧ c⁻¹ i j ∈ S
def IsMatrixLinearEqPred740 : Prop := ∀ (N n : ℕ) (B : Type) [CommRing B] (P' : MatrixLinearNs1610 B N n) 𝒬, P'.ConvexMeasureSitesNs2 → ∃ S : Finset B, ∀ (A : Type) [CommRing A]
  (φ : A →+* B), Function.Injective φ → (∀ a ∈ S, a ∈ φ.range) → (∀ i a, P'.d i (φ a) ∈ φ.range) → ∃ P : MatrixLinearNs1610 A N n, P.ConvexMeasureSitesNs2 ∧ P.CoreArithmeticNs3786 φ 𝒬 P'
def MatrixLinearNs92 {N l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := (∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k],
    MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring k) → ∀ g : CoreArithmeticNs1920 N k, (g ∈ MatrixLinearNs1452.G H ⊤ ⊤ ↔ Lie.MatrixLinearNs34 H.L g ∧
      ∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) ∧ ∀ μ, g ∈ MatrixLinearNs1452.G H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) ⊤ ↔
        g ∈ MatrixLinearNs1452.G H ⊤ ⊤ ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ) ∧
  (∃ S : Finset (CoreArithmeticNs1920 N ℚ), ∀ g, Lie.MatrixLinearNs34 H.L g → ∃ δ ∈ S, ∃ k ∈ MatrixLinearNs1452.G H ⊤ ⊤, g = k * coeff_deg_sum_mem_lem δ) ∧
  ∀ Z, ad H.L ℂ Z ^ 3 = 0 → Lie.matrixDef_140 H.L Z ∈ MatrixLinearNs1452.G H ⊤ ⊤
def IsMvpolyPolyExistsPred322 : Prop := ∀ N l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l), MatrixLinearNs1452.Std H → ∃ 𝒬, MatrixLinearNs92 H 𝒬
structure PolynomialRingsNs1658 (s : WittSubspaceNs8) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop where
  submodule_eq_lem_354 : s.L = H.L ∧ MatrixLinearNs1452.Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ
  inv : MatrixLinearNs92 H 𝒬
def ArtinGaloisStruct382 (Q : ∀ (s : WittSubspaceNs8) {A : Type} [CommRing A], MatrixLinearNs1610 A s.N s.m → Finset (MvPolynomial (Fin s.N) ℤ) → Prop) : Prop :=
  ∀ (s : WittSubspaceNs8) l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) μ 𝒬 (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : MatrixLinearNs1610 A s.N s.m), PolynomialRingsNs1658 s H μ 𝒬 → P.ConvexMeasureSitesNs2 → (∀ ε : A →+* ℂ, ∃ g, MatrixLinearNs62 P 𝒬 ε g) → Q s P 𝒬
def IsComplexAnalyticExistsPred74 : Prop := ∀ (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R], Algebra.Smooth A R → IsReduced R
def IsFinrankNcardAbsLePred8 : Prop := ArtinGaloisStruct382 fun s {A} _ P 𝒬 => ∃ (N₀ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : CoreArithmeticNs1920 s.N R), 0 < N₀ ∧ ι.Smooth ∧
  MatrixLinearNs62 P 𝒬 ι g₀ ∧ ∀ (k : Type) [Field k] (x : A →+* k), (N₀ : k) ≠ 0 → (IsAlgClosed k → ∃ g, MatrixLinearNs62 P 𝒬 x g) ∧
    ∀ g, MatrixLinearNs62 P 𝒬 x g → ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g
def PrimeStruct94 : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] (ι : A →+* R) (y : R →+* k) (p e : ℕ) [CharP k p], p.Prime →
  0 < e → ι.Smooth → (∀ r, y r ^ p ^ e = y r) → ∃ (R' : Type) (_ : CommRing R') (ψ : R →+* R') (y' : R' →+* k),
    (ψ.comp ι).Etale ∧ y'.comp ψ = y ∧ ∀ r, y' r ^ p ^ e = y' r
def IsMatrixCardExistsPred2 : Prop := ArtinGaloisStruct382 fun _ {_} _ P 𝒬 => IsPrimeExistsPred230 P 𝒬
def IsSchemesCurvesEqPred146 : Prop := MatrixLinearNs1452.IsIdealIffPred6 → IsFinrankNcardAbsLePred8 → PrimeStruct94 → IsMatrixCardExistsPred2
def IsDetExistsPred34 : Prop := ∀ N (c : Fin N → CoreArithmeticNs1920 N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 → cont_eq_lem_14 c h ^ 3 = cont_eq_lem_14 c h →
  (∀ z, cont_eq_lem_14 c z * cont_eq_lem_14 c h = 0 → z = 0) → ∃ (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (μ : Fin l → ℤ) (g : CoreArithmeticNs1920 N ℂ), MatrixLinearNs1452.Std H ∧ IsUnit g ∧
    (∀ x, g * cont_eq_lem_14 c x = ad H.L ℂ (g *ᵥ x) * g) ∧ g * cont_eq_lem_14 c h = (diagonal fun i => ((-(H.wt i ⬝ᵥ μ) : ℤ) : ℂ)) * g
def IsMvpolyPolyDerivIffPred2 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E] [StarModule ℂ E] (n : ℕ)
  (ρ Q : E → Fin n → ℂ) v, AnalyticAt ℂ ρ v → Differentiable ℂ Q → (∀ᶠ u in 𝓝 v, ρ u ⬝ᵥ Q (star u) = 0) → ∀ u, ρ v ⬝ᵥ Q u = 0

section
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644)
def Val (A : Subgroup T.G) (x : T.X) (a : T.F) (c : ℂ) : Prop := ∃ j, ∃ f ∈ T.polynomial_rings_exists_lem A, ∃ g ∈ T.polynomial_rings_exists_lem A, T.PolynomialRingsNs64 j f ∧ T.PolynomialRingsNs64 j g ∧
  T.ev x g ≠ 0 ∧ T.φ a * T.ι g = T.ι f ∧ c * T.ev x g = T.ev x f
def PolynomialRingsNs1260 (g : T.G) (π : T.F →+* T.F) : Prop := ∀ a, T.φ (π a) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ a)
def WittSubspaceNs1056 (x : T.X) : Prop := ∀ a c, Val ⊥ x a c → IsAlgebraic ℚ c
structure MatrixLinearNs1998 (n : ℕ) where
  I : Fin (T.n + 1) → m.κ
  hn : n = T.n
  t : Fin n → T.F
  d : Fin n → Derivation ℤ T.F T.F
  ht : ∀ b, T.φ (t b) = T.ι (m.z (I (b.cast hn).succ)) / T.ι (m.z (I 0)) ∧ ∀ i, d i (t b) = if i = b then 1 else 0
structure SchemesCurvesNs4 (n : ℕ) extends MatrixLinearNs1998 m n where
  e : ℕ
  u : T.R
  cs : Finset AlgebraicNumbers
  A : Subring T.F
  hu : T.PolynomialRingsNs64 e u ∧ ∃ c ∈ m.χ, ∃ u', u = m.z (I 0) * m.J I * m.prod_eq_lem_2 c * u' ∧
    {u', m.J I} ⊆ (Subring.closure (algebraMap AlgebraicNumbers T.R '' cs ∪ Set.range m.z) : Set T.R)
  hA : A.map T.φ = .closure (insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap AlgebraicNumbers T.R q)) '' cs ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0))))
  st : ∀ i, ∀ a ∈ A, d i a ∈ A
variable {m} {n : ℕ}
def MatrixLinearNs1998.ArtinGaloisNs846 (c : MatrixLinearNs1998 m n) (x : T.X) : Prop := T.ev x (m.z (c.I 0) * m.J c.I) ≠ 0
def MatrixLinearNs1998.ConvexMeasureNs74 (c : MatrixLinearNs1998 m n) {A : Subring T.F} {N : ℕ} (P : MatrixLinearNs1610 A N n) : Prop := ∀ b, P.t b = c.t b ∧ ∀ a, P.d b a = c.d b a
def SchemesCurvesNs4.ArtinGaloisNs1958 (a : SchemesCurvesNs4 m n) (x : T.X) (ε : a.A →+* ℂ) : Prop := T.ev x a.u ≠ 0 ∧ ∀ f : a.A, Val m.Γ x f (ε f)
end
def IsFinrankLogAbsExistsPred : Prop := ∀ T : CombinatoricsGraphNs618, (∀ A x, ∃ (L : Subring T.F) (ε : L →+* ℂ), (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧
    ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L) ∧ (∀ g : T.G, ∃ π, PolynomialRingsNs1260 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) ∧ ∀ (m : T.MatrixLinearNs1644) n,
  (n = T.n → ∀ x, ∃ c : MatrixLinearNs1998 m n, c.ArtinGaloisNs846 x) ∧ ∀ c : MatrixLinearNs1998 m n, (∀ (d : Derivation ℤ T.F T.F) a, d a = ∑ j, d (c.t j) * c.d j a) ∧
    ∀ x, c.ArtinGaloisNs846 x → ∀ i a z, Val m.Γ x a z → ∃ z', Val m.Γ x (c.d i a) z'
def IsSchemesCurvesExistsPred140 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) n (c : MatrixLinearNs1998 m n) x (S : Finset T.F), c.ArtinGaloisNs846 x → (∀ a ∈ S, ∃ z, Val m.Γ x a z) →
  ∃ a : SchemesCurvesNs4 m n, a.toMatrixLinearNs1998 = c ∧ T.ev x a.u ≠ 0 ∧ ∀ f ∈ S, f ∈ a.A
def IsPolynomialRingsExistsPred100 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) n, (∀ a : SchemesCurvesNs4 m n, Algebra.FiniteType ℤ a.A ∧ (∀ x, T.ev x a.u ≠ 0 → ∃ ε, a.ArtinGaloisNs1958 x ε) ∧
    (a.u ≠ 0 → ∀ ε : a.A →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.ArtinGaloisNs1958 x (σ.toRingHom.comp ε))) ∧
  ∀ u : T.X → T.R, (∀ x, u x ∈ T.polynomial_rings_exists_lem m.Γ ∧ T.ev x (u x) ≠ 0) → ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.polynomial_rings_exists_lem m.Γ) ∧ m.prod_eq_lem_2 c ^ k = ∑ j, b j * u (x j)

section
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) {s : WittSubspaceNs8} {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l)
  (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ)
structure CoreArithmeticNs228 extends SchemesCurvesNs4 m s.m where
  P : MatrixLinearNs1610 A s.N s.m
  ok : P.ConvexMeasureSitesNs2 ∧ toMatrixLinearNs1998.ConvexMeasureNs74 P ∧ IsPrimeExistsPred230 P 𝒬
  E : IsPolynomialRingsEqPred490 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  fr : ∀ x ε, toSchemesCurvesNs4.ArtinGaloisNs1958 x ε → (∃ g, MatrixLinearNs62 P 𝒬 ε g) ∧ (∀ g, ArtinGaloisNs1534 P ε g → Frame s (o.pr x) (g * E (o.pr x)) ∧
      (MatrixLinearNs62 P 𝒬 ε g → ∃ k ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), g * E (o.pr x) = k * E₀)) ∧
    (∀ γ ∈ m.Γ, E (o.pr (γ • x)) * coeff_deg_sum_mem_lem (o.mat γ) = E (o.pr x)) ∧
    (WittSubspaceNs1056 x → ∀ a, MatrixLinearNs806.CoreArithmeticNs3214 D (o.pr x) a → ∀ i, IsAlgebraic ℚ ((E (o.pr x) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) i))
  abs_ne_zero_of_mvpoly_poly_lem_22 : ∀ x w, T.ev x u ≠ 0 → D.ArtinGaloisNs2220 w → w 0 = o.pr x → ∃ ε : ℂ → A →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), toSchemesCurvesNs4.ArtinGaloisNs1958 (o.sec (w z)) (ε z) ∧
    (∀ a, HasDerivAt (ε · a) (∑ j, deriv (ε · (P.t j)) z * ε z (P.d j a)) z) ∧ ∀ i k, HasDerivAt (fun z => E (w z) i k)
      (((∑ j, deriv (ε · (P.t j)) z • (P.Γ j).map (ε z)) * E (w z)) i k) z
variable {o m H 𝒬 E₀}
def ArtinGaloisNs3002 (a b : CoreArithmeticNs228 o m H 𝒬 E₀) : Prop := ∀ g π, PolynomialRingsNs1260 g π → ∃ c, a.P.ArtinGaloisNs82 a.A.subtype b.P (π.comp b.A.subtype) a.d c ∧
  ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) b.u ≠ 0 → ∃ c₀ : CoreArithmeticNs1920 s.N ℂ, (∀ i j, Val ⊥ x (c i j) (c₀ i j)) ∧
    b.E (o.pr (g • x)) * coeff_deg_sum_mem_lem (o.mat g) = c₀ * a.E (o.pr x)
end
def IsPolynomialRingsEqPred1400 (Q : ∀ {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280}, ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → Prop) : Prop :=
  ∀ (T : CombinatoricsGraphNs618) (D : PolynomialRingsNs280) (o : ArtinGaloisNs300 T D) (C : D.LinearRecurrenceNs6) m, Is o 1 C 3 m → Q o m
def convexMeasureDef_164 : Prop := IsPolynomialRingsEqPred1400 fun {T D} o m => ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l), ∃ μ 𝒬 E₀, ∃ (r : ℕ) (a : Fin r → CoreArithmeticNs228 o m H 𝒬 E₀),
  PolynomialRingsNs1658 s H μ 𝒬 ∧ (∀ x, D.CombinatoricsGraphNs366 (o.pr x) → WittSubspaceNs1056 x) ∧ (∀ i j, ArtinGaloisNs3002 (a i) (a j)) ∧ ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.polynomial_rings_exists_lem m.Γ) ∧ m.prod_eq_lem_2 c ^ k = ∑ j, b j * (a j).u

end PureShimura.MatrixLinearNs2048
