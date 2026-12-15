import Proofs.SchemesCurves.MatrixLinearNs2048ContEq14

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048
open Matrix MvPolynomial Filter Topology Complex
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is AlgebraicNumbers)
open CoreArithmeticNs3762 (WittSubspaceNs8 Frame coeff_deg_sum_mem_lem)
open MatrixLinearNs826 (CoreArithmeticNs812 IsMatrixLinearEventuallyPred26)

structure MatrixLinearNs186 {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) where
  M : Type
  [polynomialRingsDef_528 : Field M]
  [alg : Algebra ℂ M]
  O : IsPolynomialRingsEqPred490 D.n ℝ → Subalgebra ℂ M
  val : IsPolynomialRingsEqPred490 D.n ℝ → M → ℂ
  ξ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Derivation ℂ M M
  v : Fin K.N → M
  matrix_linear_le_of_matrix_lem_2 : ∀ x z a, ξ x (ξ z a) - ξ z (ξ x a) = -ξ (ad D.L ℂ x *ᵥ z) a
  ch : ∀ x a, ξ x a = ∑ p, ξ x (v p) * ξ (K.Bᵀ p) a
  convexMeasureDef_152 : ∀ x, let Z := ad D.L M (K.B.map (algebraMap ℂ M) *ᵥ v)
    (fun p => ξ x (v p)) = K.A.map (algebraMap ℂ M) *ᵥ ((1 - Z + (2 : M)⁻¹ • Z ^ 2) *ᵥ (algebraMap ℂ M ∘ x))
  hom : ∀ y ∈ D.X, (∃ ε : O y →ₐ[ℂ] ℂ, ∀ a, ε a = val y a) ∧ (∀ p, v p ∈ O y ∧ val y (v p) = K.cd y p) ∧
    (∀ a, ∃ b ∈ O y, b ≠ 0 ∧ b * a ∈ O y) ∧ ∀ a ∈ O y, (val y a ≠ 0 → a⁻¹ ∈ O y) ∧ (∀ x, ξ x a ∈ O y) ∧
      (∀ᶠ x in 𝓝[D.X] y, a ∈ O x) ∧ IsMatrixLinearEventuallyPred26 D (val · a) y ∧ ((val · a) =ᶠ[𝓝[D.X] y] 0 → a = 0) ∧
      ∀ w, fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (ξ (K.B *ᵥ w) a)
  pull : ∀ g, CombinatoricsGraphNs1064.CoreArithmeticNs1730 D g → ∃ π : M ≃ₐ[ℂ] M, ∀ a, (∀ x, ξ x (π a) = π (ξ (g.map ofReal *ᵥ x) a)) ∧
    ∀ y ∈ D.X, (π a ∈ O y ↔ a ∈ O (g *ᵥ y)) ∧ (π a ∈ O y → val y (π a) = val (g *ᵥ y) a)
  mvpoly_poly_ne_zero_lem_320 : ∀ f ∈ D.IsNormAbsExistsPred8, ∀ g ∈ D.IsNormAbsExistsPred8, ∃ a, ∀ y ∈ D.X, g y ≠ 0 → a ∈ O y ∧ val y a * g y = f y
  matrixLinearDef_1116 : ∀ N k, 0 < N → 3 ∣ N → 0 < k → ∀ y ∈ D.X, ∀ a ∈ O y,
    (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∀ x ∈ D.X, a ∈ O x → a ∈ O (arithmeticAction γ x) → val (arithmeticAction γ x) a = val x a) → ∃ j f g, D.ArtinGaloisNs1316 N (k * j) f ∧
      D.ArtinGaloisNs1316 N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ O x → val x a * g x = f x
attribute [instance] MatrixLinearNs186.polynomialRingsDef_528 MatrixLinearNs186.alg
def MatrixLinearNs650 (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℂ) : Prop := ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0
section
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K) {n N : ℕ}
def MatrixLinearNs186.MatrixLinearNs760 (g : CoreArithmeticNs1920 D.n ℚ) (π : μ.M ≃ₐ[ℂ] μ.M) : Prop := ∀ a, (∀ x, μ.ξ x (π a) = π (μ.ξ (coeff_deg_sum_mem_lem g *ᵥ x) a)) ∧
  ∀ y ∈ D.X, (π a ∈ μ.O y ↔ a ∈ μ.O (submoduleMatrixMatrixDef_2 g *ᵥ y)) ∧ (π a ∈ μ.O y → μ.val y (π a) = μ.val (submoduleMatrixMatrixDef_2 g *ᵥ y) a)
variable (n) in
structure MatrixLinearNs44 where
  t : Fin n → μ.M
  δ : Fin n → Derivation ℂ μ.M μ.M
  dt : ∀ i j, δ i (t j) = if i = j then 1 else 0
  ch : ∀ x a, μ.ξ x a = ∑ b, μ.ξ x (t b) * δ b a
  sp : ∀ b a, δ b a = ∑ p, δ b (μ.v p) * μ.ξ (K.Bᵀ p) a
variable {μ} (c : MatrixLinearNs44 μ n)
def MatrixLinearNs44.MatrixLinearNs2330 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ b, c.t b ∈ μ.O y ∧ ∀ a ∈ μ.O y, c.δ b a ∈ μ.O y
def MatrixLinearNs44.row (w : List (Fin n)) (b : Fin n) : IsPolynomialRingsEqPred490 D.n μ.M := fun k => w.foldr (c.δ · ·) (μ.ξ (Pi.single k 1) (c.t b))
def MatrixLinearNs44.ArtinGaloisNs2974 (y : IsPolynomialRingsEqPred490 D.n ℝ) (k : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℂ) : Prop := ∀ w b, w.length ≤ k → (μ.val y ∘ c.row w b) ⬝ᵥ x = 0
structure Real {A : Type} [CommRing A] (P : MatrixLinearNs1610 A N n) (φ : A →+* μ.M) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  co : ∀ b, φ (P.t b) = c.t b ∧ (∀ a, φ (P.d b a) = c.δ b (φ a)) ∧ (φ ∘ P.l b) ᵥ* 𝓔 = c.row [] b ∧
    𝓔.map (c.δ b) = (P.Γ b).map φ * 𝓔
  lie : 𝓔.rank = N ∧ ∀ x, 𝓔 * ad D.L μ.M x = P.ad φ (𝓔 *ᵥ x) * 𝓔
def CoreArithmeticNs1216 {A : Type} [CommRing A] (τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A) (φ : A →+* μ.M)
    (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (E₀ : Matrix (Fin N) (Fin D.n) ℂ) : Prop :=
  ∀ Q ∈ 𝒬, artin_galois_le_lem_2234 φ 𝓔 (τ Q) = artin_galois_le_lem_2234 (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M)) Q
variable (μ) {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644)
structure IsMatrixLinearExistsPred478 (ψ : T.F →+* μ.M) : Prop where
  val : ∀ x a z, Val ⊥ x a z ↔ ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z
  norm_exists_of_closed_lem : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F), LinearIndependent AlgebraicNumbers z → ∑ i, z i • ψ (a i) = 0 → a = 0
  pull : ∀ g π, PolynomialRingsNs1260 g π → ∃ π', μ.MatrixLinearNs760 (o.mat g) π' ∧ ∀ a, ψ (π a) = π' (ψ a)
  inv : ∀ x, ∀ a ∈ μ.O (o.pr x), (∀ γ ∈ m.Γ, ∀ π, μ.MatrixLinearNs760 (o.mat γ) π → π a = a) →
    let S := Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}); ∃ g ∈ S, μ.val (o.pr x) g ≠ 0 ∧ a * g ∈ S
  co : ∀ n (a : MatrixLinearNs1998 m n), ∃ c : MatrixLinearNs44 μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.ArtinGaloisNs846 x → c.MatrixLinearNs2330 (o.pr x)
  cm : ∀ x, D.CombinatoricsGraphNs366 (o.pr x) → WittSubspaceNs1056 x
  core_arithmetic_eq_of_matrix_lem_476 : ∀ γ ∈ m.Γ, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, o.mat γ = submoduleDef_162 β
end
def ArtinGaloisNs1484 (D : PolynomialRingsNs280) (s : WittSubspaceNs8) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop :=
  s.m = matrixLinearDef_510 D.L D.y₀ ∧ Frame s D.y₀ E₀ ∧ E₀ * (-I • D.artinGaloisDef_152 D.y₀) = convexMeasureDef_422 s ℂ * E₀
def IsPolynomialRingsPropPred60 (Q : ∀ {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K) {n : ℕ}, MatrixLinearNs44 μ n → Prop) : Prop := ∀ D K μ n c, @Q D K μ n c
def IsConvexMeasureNeZeroPred (Q : ∀ {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (_ : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) {K : CoreArithmeticNs812 D} (μ : MatrixLinearNs186 K) (_ : T.F →+* μ.M) {n : ℕ} (_ : MatrixLinearNs1998 m n),
    MatrixLinearNs44 μ n → T.X → Subring T.F → Prop) : Prop := ∀ T D o m K μ ψ n (a : MatrixLinearNs1998 m n) (c : MatrixLinearNs44 μ n) x L, IsMatrixLinearExistsPred478 μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) → (∀ x, a.ArtinGaloisNs846 x → c.MatrixLinearNs2330 (o.pr x)) → a.ArtinGaloisNs846 x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → @Q T D o m K μ ψ n a c x L

def CoreArithmeticNs830 : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D), Nonempty (MatrixLinearNs186 K)
def IsPolynomialRingsEqPred850 : Prop := IsPolynomialRingsEqPred1400 fun {_ D} o m => ∀ (K : CoreArithmeticNs812 D) (μ : MatrixLinearNs186 K), ∃ ψ, IsMatrixLinearExistsPred478 μ o m ψ
def IsLinIndepExistsPred20 : Prop := ∀ (D : PolynomialRingsNs280) x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) ∨ (∀ y ∈ D.X, D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = 0) → MatrixLinearNs650 D x
def FinrankSubmoduleStruct2 : Prop := IsPolynomialRingsPropPred60 fun {_ _} μ {n} c => (∀ i j a, c.δ i (c.δ j a) = c.δ j (c.δ i a)) ∧ ∀ n' (c' : MatrixLinearNs44 μ n') (B : Subring μ.M),
  (∀ i, (∀ a ∈ B, c.δ i a ∈ B) ∧ ∀ j, c.δ i (c'.t j) ∈ B ∧ c'.δ j (c.t i) ∈ B) → ∀ k (w : Fin k → Fin n') b,
    c'.row (List.ofFn w) b - ∑ u : Fin k → Fin n, ∑ a, ((∏ j, c'.δ (w j) (c.t (u j))) * c.δ a (c'.t b)) • c.row (List.ofFn u) a ∈
      Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a}
def IsMvpolyPolyAbsExistsPred4 : Prop := IsPolynomialRingsPropPred60 fun {D _} μ {_} c => (∀ x, MatrixLinearNs650 D x → ∀ w b, c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) ∧ ∀ y, c.MatrixLinearNs2330 y →
  (∀ x, (c.ArtinGaloisNs2974 y 0 x ↔ D.pm y *ᵥ x = 0) ∧ (c.ArtinGaloisNs2974 y 1 x ↔ MatrixLinearNs650 D (x - D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x)) ∧ (c.ArtinGaloisNs2974 y 2 x ↔ MatrixLinearNs650 D x)) ∧
    ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ mvpoly_poly_eq_lem_10 y = if i = b then -I else 0
def IsMatrixExistsPred164 : Prop := IsPolynomialRingsPropPred60 fun {D _} μ {n} c => ∀ y (B : Subring μ.M), D.CombinatoricsGraphNs366 y → c.MatrixLinearNs2330 y →
  (∀ a ∈ B, a ∈ μ.O y ∧ IsAlgebraic ℚ (μ.val y a) ∧ (μ.val y a ≠ 0 → a⁻¹ ∈ B) ∧ ∀ i, c.δ i a ∈ B) →
  (∀ α, D.MatrixLinearNs62 D α → submoduleMatrixMatrixDef_2 α *ᵥ y = y → ∃ π, μ.MatrixLinearNs760 α π ∧ ∀ b, π (c.t b) ∈ B) → ∃ (Ξ : Matrix (Fin D.n) (Fin n) ℂ)
    (G : Matrix (Fin n) (Fin D.n) ℂ), Ξ * G = D.pm y ∧ ∀ w b a, IsAlgebraic ℚ (((μ.val y ∘ c.row w b) ᵥ* Ξ) a)
def IsMatrixLinearEventuallyPred14 : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D) (μ : MatrixLinearNs186 K) (r : IsPolynomialRingsEqPred490 D.n μ.M), (∀ x, MatrixLinearNs650 D x → r ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) →
  ∀ y ∈ D.X, (∀ k, r k ∈ μ.O y) → (∀ᶠ x in 𝓝[D.X] y, D.CombinatoricsGraphNs366 x → (μ.val x ∘ r) ᵥ* D.pm x = 0) → r = 0
def MvpolyPolyAnalyticStruct4 : Prop := IsConvexMeasureNeZeroPred fun {_ _} _ _ {_} _ ψ {n} _ c _ L => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → ℂ) (f : ι → κ → L)
  (w : κ → List (Fin n)) (b : κ → Fin n), LinearIndependent AlgebraicNumbers z → ∑ i, z i • ∑ j, ψ (f i j) • c.row (w j) (b j) = 0 →
    ∀ i, ∑ j, ψ (f i j) • c.row (w j) (b j) = 0
def IsMvpolyPolySumExistsPred10 : Prop := IsConvexMeasureNeZeroPred fun {_ D} o _ {_} μ ψ {n} _ c x L => ∀ s E₀, ArtinGaloisNs1484 D s E₀ → ∃ (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n)
  (r : List (Fin n) → Fin n → IsPolynomialRingsEqPred490 s.N L), ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧ ∀ u a,
    c.row u a = (fun i => ψ (r u a i)) ᵥ* (of fun i => c.row (w i) (b i)) ∧ ∀ i, u.length < (w i).length → r u a i = 0
def PolynomialRingsNs1888 : Prop := IsConvexMeasureNeZeroPred fun {_ D} _ _ {_} _ ψ {n} a c _ L => ∀ s E₀, ArtinGaloisNs1484 D s E₀ → ∃ (P : MatrixLinearNs1610 L s.N n), ∃ 𝓔,
  P.ConvexMeasureSitesNs2 ∧ a.ConvexMeasureNs74 P ∧ Real c P (ψ.comp L.subtype) 𝓔
def IsCoreArithmeticExistsPred270 : Prop := ∀ D : PolynomialRingsNs280, ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l), ∃ ν 𝒬 E₀, PolynomialRingsNs1658 s H ν 𝒬 ∧ ArtinGaloisNs1484 D s E₀
def IsMatrixLinearEqPred320 (Q : ∀ (D : PolynomialRingsNs280) (s : WittSubspaceNs8) {l : ℕ}, PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l → Finset (MvPolynomial (Fin s.N) ℤ) → Matrix (Fin s.N) (Fin D.n) ℂ → Prop) :
    Prop := ∀ D s l H ν 𝒬 E₀, PolynomialRingsNs1658 s H ν 𝒬 → ArtinGaloisNs1484 D s E₀ → @Q D s l H 𝒬 E₀
def IsCoprimeMemPred4 : Prop := IsMatrixLinearEqPred320 fun D _ {_} _ 𝒬 E₀ => ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ Q ∈ 𝒬,
  artin_galois_le_lem_2234 (Int.castRingHom ℂ) (E₀ * CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) Q = artin_galois_le_lem_2234 (Int.castRingHom ℂ) E₀ Q
def IsMatrixLinearExistsPred404 : Prop := IsMatrixLinearEqPred320 fun D s {_} H 𝒬 E₀ => ∀ (K : CoreArithmeticNs812 D) (μ : MatrixLinearNs186 K) (c : MatrixLinearNs44 μ s.m) (A : Type) [CommRing A] (P : MatrixLinearNs1610 A s.N s.m) φ 𝓔 y
  (ε : A →+* ℂ), P.ConvexMeasureSitesNs2 → Real c P φ 𝓔 → c.MatrixLinearNs2330 y → (∀ a, φ a ∈ μ.O y ∧ μ.val y (φ a) = ε a) → (∀ i k, 𝓔 i k ∈ μ.O y) ∧
    (∃ g, ∃ k ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), ArtinGaloisNs1534 P ε g ∧ g * 𝓔.map (μ.val y) = k * E₀) ∧ ∀ g, ArtinGaloisNs1534 P ε g →
      Frame s y (g * 𝓔.map (μ.val y)) ∧ (CoreArithmeticNs1216 P.τ φ 𝓔 𝒬 E₀ →
        (MatrixLinearNs62 P 𝒬 ε g ↔ ∃ k ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), g * 𝓔.map (μ.val y) = k * E₀))
def MvpolyPolyContStruct4 : Prop := IsMatrixLinearEqPred320 fun D s {_} _ 𝒬 E₀ => ∀ T (o : ArtinGaloisNs300 T D) m (K : CoreArithmeticNs812 D) (μ : MatrixLinearNs186 K) ψ (a : MatrixLinearNs1998 m s.m) (c : MatrixLinearNs44 μ s.m) x
  (L : Subring T.F) (P : MatrixLinearNs1610 L s.N s.m) 𝓔, IsMatrixLinearExistsPred478 μ o m ψ → (∀ x, a.ArtinGaloisNs846 x → c.MatrixLinearNs2330 (o.pr x)) → a.ArtinGaloisNs846 x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → P.ConvexMeasureSitesNs2 → Real c P (ψ.comp L.subtype) 𝓔 → ∃ τ, CoreArithmeticNs1216 τ (ψ.comp L.subtype) 𝓔 𝒬 E₀
def IsMatrixLinearExistsPred510 : Prop := ∀ T D (o : ArtinGaloisNs300 T D) m (K : CoreArithmeticNs812 D) (μ : MatrixLinearNs186 K) ψ N n (a a' : MatrixLinearNs1998 m n) (c c' : MatrixLinearNs44 μ n) (A A' : Subring T.F)
  (P : MatrixLinearNs1610 A N n) (P' : MatrixLinearNs1610 A' N n) 𝓔 h_matrix_hyp_56 g π π', IsMatrixLinearExistsPred478 μ o m ψ → P.ConvexMeasureSitesNs2 → P'.ConvexMeasureSitesNs2 → a.ConvexMeasureNs74 P → a'.ConvexMeasureNs74 P' →
    (∀ b f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → Real c P (ψ.comp A.subtype) 𝓔 →
    Real c' P' (ψ.comp A'.subtype) h_matrix_hyp_56 → PolynomialRingsNs1260 g π → μ.MatrixLinearNs760 (o.mat g) π' → (∀ f, ψ (π f) = π' (ψ f)) → ∃ e,
      P.ArtinGaloisNs82 A.subtype P' (π.comp A'.subtype) a.d e ∧ h_matrix_hyp_56.map π' * (coeff_deg_sum_mem_lem (o.mat g)).map (algebraMap ℂ μ.M) = e.map ψ * 𝓔
def IsMatrixLinearEqPred1620 : Prop := MatrixLinearNs826.IsPolynomialRingsEqPred1016 → MatrixLinearNs806.IsFinrankExistsPred98 → CoreArithmeticNs1416 → IsMatrixLinearEqPred740 → IsMatrixCardExistsPred2 → IsFinrankLogAbsExistsPred → IsSchemesCurvesExistsPred140 → IsPolynomialRingsExistsPred100 → CoreArithmeticNs830 → IsPolynomialRingsEqPred850 → PolynomialRingsNs1888 → IsCoreArithmeticExistsPred270 → IsMatrixLinearExistsPred404 → MvpolyPolyContStruct4 → IsMatrixLinearExistsPred510 → convexMeasureDef_164

end PureShimura.MatrixLinearNs2048
