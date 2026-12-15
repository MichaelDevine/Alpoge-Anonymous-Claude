import Proofs.ArtinGalois.CoreArithmeticNs3762ArtinGaloisIff
import Proofs.CoreArithmetic.CoreArithmeticNs3762TensorLiouvilleNs96

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : CoreArithmeticNs226 p} {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {M : ℕ} (a : ComplexAnalyticNs64 v C s M)
def CombinatoricsGraphNs772 {M' : ℕ} (a' : ComplexAnalyticNs64 v C s M') (η : a'.R →+* a.R) : Prop := (∀ i, η (a'.t i) = a.t i ∧ ∀ c, η (a'.A i c) = a.A i c) ∧ Over a a' η 1 1
def PolynomialRingsNs2010 (a' : ComplexAnalyticNs64 v C s M) (h : a.R) (η : a.R →+* a'.R) : Prop := CombinatoricsGraphNs772 a' a η ∧ IsUnit (η h) ∧
  (∀ r, ∃ r₀ k, (p : a'.R) ∣ η h ^ k * r - η r₀) ∧ (∀ r, (p : a'.R) ∣ η r → (p : a.R) ∣ r) ∧
  (∀ x y E, a.ArtinGaloisNs2186 (RingHom.comp x η) y E → a'.ArtinGaloisNs2186 x y E) ∧ ∀ (T : Type) [CommRing T] (f : a.R →+* T),
    IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! f' : a'.R →+* T, f'.comp η = f
variable (v C s) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M))
structure PolynomialRingsNs176 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (MatrixDetStruct4 C s K N)) (r m : ℕ) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.ArtinGaloisNs2186 x y E
  cover : ∀ M y, M.Coprime p → IsArtinGaloisExistsPred334 v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.ArtinGaloisNs2186 x y E
  matrix_linear_exists_of_coprime_lem_4 : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → ArtinGaloisNs3002 D D d α → y ∈ D.X → b.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.ArtinGaloisNs2186 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, SchemesCurvesNs6 a i f ∧ ComplexAnalyticNs90 a i f ∧ ∀ g, AbelianHeightsNs314 v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.ArtinGaloisNs2186 x y E → g y = (∑ l, c l * x (h l) : v.V)
  abs_ne_zero_of_mvpoly_poly_lem_22 : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, SchemesCurvesNs6 a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' val_fld_48, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp val_fld_48 η = ξ ∧ RingHom.comp val_fld_48 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, IsArtinGaloisExistsPred334 v C y → ∃ a ∈ 𝓕, ∃ x E, a.ArtinGaloisNs2186 x y E
  val_lt_fld : ∀ (e : ℕ) i y, 0 < e → CoreArithmeticNs812 v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.ArtinGaloisNs2186 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, SchemesCurvesNs6 a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  sum_eq_lem_2258 : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.ArtinGaloisNs2186 x y E → b.ArtinGaloisNs2186 x' y' E' →
    ∃ g ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.ArtinGaloisNs2186 x y E → b.ArtinGaloisNs2186 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.ArtinGaloisNs2186 x'' y E''
  cont_mem_lem_26 : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.ArtinGaloisNs2186 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.ArtinGaloisNs2186 ξ y' E' ↔ g.ArtinGaloisNs2186 (v.V.subtype.comp (ξ.comp j)) y' E'
  val_lt_lem_294 : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', SchemesCurvesNs6 a i f → SchemesCurvesNs6 b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (val_fld_48 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = val_fld_48 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = val_fld_48
  sg : MatrixLinearNs1282 v C s 𝒜
  tg : PolynomialRingsNs1370 𝒜
  polynomial_rings_iff_of_mvpoly_poly_lem_42 : IsIdealCoprimeExistsPred 𝒜
  dom : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ ∃ x y E, a.ArtinGaloisNs2186 x y E
  loc : ∀ M, ∀ a ∈ 𝒜 M, ∀ h, ¬ (p : a.R) ∣ h → ∃ a' ∈ 𝒜 M, ∃ η, PolynomialRingsNs2010 a a' h η
  core_arithmetic_eq_of_matrix_lem_476 : ∀ M, ∀ a ∈ 𝒜 M, (∃ M', M = 3 * M' ∧ M'.Coprime p) ∧ ∃ b ∈ 𝒜 3, ∃ j : b.R ≃+* a.R, CombinatoricsGraphNs772 a b j.toRingHom
  core_arithmetic_prop_lem_2488 : ∀ σ (σ' : v.V →+* v.V) M y₀ h_step_hyp_62838 u₀, v.IsValLtPred4 σ ∨ v.ArtinGaloisNs1728 σ → (∀ x, (σ' x : ℂ) = σ x) → C.SchemesCurvesNs244 σ y₀ h_step_hyp_62838 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∃ c ∈ 𝒜 3, ∃ j : c.R ≃+* b.R, CombinatoricsGraphNs772 b c j.toRingHom ∧ CombinatoricsGraphNs772 a c (j.trans ι).toRingHom) ∧
      ∀ x y E y' u, a.ArtinGaloisNs2186 x y E → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) (u₀ M) → ∃ E', b.ArtinGaloisNs2186 ((σ'.comp x).comp ι.toRingHom) y' E'
  val_fld_3854 : IsCoprimeSumExistsPred 𝒜 r m c 𝔱
  up : TensorLiouvilleNs96 𝒜
  val_fld_712 : IsCoreArithmeticExistsPred236 𝒜
variable (Φ : ∀ {M} (a : ComplexAnalyticNs64 v C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R)
structure CombinatoricsGraphStruct30 (c : IsPolynomialRingsEqPred490 D.n ℝ) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop where
  core_arithmetic_eq_lem_3960 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ, Lift a φ → MatrixLinearNs1182 a φ (Φ a φ)
  iso : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ c ∈ 𝒜 3, ∀ (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R), CombinatoricsGraphNs772 b c j.toRingHom →
    CombinatoricsGraphNs772 a c (j.trans ι).toRingHom → ∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → ArtinGaloisNs3002 D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → CoreArithmeticNs3732 (Φ a φ) → ∀ x y E, a.ArtinGaloisNs2186 x y E →
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs718 v C (δ * matrixMatrixDef_106 γ.1) y ∧ ArtinGaloisNs1958 a a p φ (Φ a φ) (δ * matrixMatrixDef_106 γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.ArtinGaloisNs2186 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.ArtinGaloisNs2186 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ CoreArithmeticNs3732 (Φ b φ')
  sumDef_528 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : CoreArithmeticNs1920 s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (mvpoly_poly_ideal_eq_zero_lem_10 a (abs_sum_exists_of_deg_lem I)).map φ) * Φ a φ =
        p ^ k • Q
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → ArtinGaloisNs3002 D D d α → a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  MatrixLinearStruct286 : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → CoreArithmeticNs3732 (Φ a φ) → Nat.Coprime d p → ArtinGaloisNs3002 D D d β → a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 β c) E →
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β', ArtinGaloisNs3002 D D d β' ∧ δ * matrixMatrixDef_106 γ.1 * β = β' * δ ∧ ArtinGaloisNs1958 a a p φ (Φ a φ) (δ * matrixMatrixDef_106 γ.1) x (mvpoly_poly_eq_lem_4 β c)
  inr : IsCoreArithmeticIffPred42 v C s H 𝒜 Φ
structure ArtinGaloisStruct174 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (MatrixDetStruct4 C s K N)) (r m : ℕ) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) (δ : CoreArithmeticNs1920 D.n ℚ) :
    Prop extends PolynomialRingsNs176 v C s H 𝒜 𝒢 r m c 𝔱, CombinatoricsGraphStruct30 v C s H 𝒜 Φ c δ where
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.ArtinGaloisNs2186 x y E) ∧ ∀ φ, Lift a φ → MatrixLinearNs1182 a φ (Φ a φ)
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ h_step_hyp_62838 u₀, v.IsValLtPred4 σ ∨ v.ArtinGaloisNs1728 σ → (∀ x, (σ' x : ℂ) = σ x) → C.SchemesCurvesNs244 σ y₀ h_step_hyp_62838 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.ArtinGaloisNs2186 x y E → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) (u₀ M) → ∃ E', b.ArtinGaloisNs2186 ((σ'.comp x).comp ι.toRingHom) y' E'
  h_exists_hyp_234 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, SchemesCurvesNs6 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ ArtinGaloisNs2186 e g, MatrixLinearNs510 a ι ArtinGaloisNs2186 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', SchemesCurvesNs6 b i' f' → IsIdealMemPred4 a b ι ArtinGaloisNs2186 g i' f'
def CoreArithmeticNs816 {p : ℕ} (v : CoreArithmeticNs226 p) : Prop := IsAdicComplete (Ideal.span {(p : v.V)}) v.V ∧ IsArtinGaloisIffPred56 v
def IsPrimeValExistsPred2 (S : WittSubspaceNs1120) : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (MatrixDetStruct4 (S.C D) s K N₀)), s.L = H.L ∧ MatrixLinearNs1452.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ CoreArithmeticNs912 (S.C D) s 𝒢 ∧
  ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ → ∀ v : CoreArithmeticNs226 p, (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, CoprimeValStruct v (S.C D) r (3 * m) c 𝔱 δ ∧
      (CoreArithmeticNs816 v → ∃ 𝒜 Φ, ArtinGaloisStruct174 v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end PureShimura.CoreArithmeticNs3762
