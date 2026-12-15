import Proofs.ArtinGalois.SchemesCurvesNsPolynomialRingsLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs14
open Matrix MvPolynomial PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 matrixMatrixDef_106 coeff_deg_sum_mem_lem)

structure ComplexAnalyticNs58 where
  Y : Type
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [norm_integral_eq_of_measurable_lem : IsIntegrallyClosed H]
  ev : Y → H →ₐ[ℂ] ℂ
  cm : Set Y
  den : ∀ f, (∀ y ∈ cm, ev y f = 0) → f = 0
  n : ℕ
  d : Fin n → Derivation ℂ H H
  G : Type
  [grp : Group G]
  [act : MulAction G Y]
  π : G →* (H ≃ₐ[ℂ] H)
  prop_fld_368 : ∀ g f y, ev (g • y) (π g f) = ev y f
  prop_fld_1168 : ∀ g : G, ∀ y ∈ cm, g • y ∈ cm
  j : G → H
  ch : ∀ g, ∃ A : Matrix (Fin n) (Fin n) H, A.det = j g ∧ ∀ f p, d p (π g f) = ∑ q, A p q * π g (d q f)
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
attribute [instance] ComplexAnalyticNs58.ring ComplexAnalyticNs58.dom ComplexAnalyticNs58.alg ComplexAnalyticNs58.norm_integral_eq_of_measurable_lem ComplexAnalyticNs58.grp ComplexAnalyticNs58.act
namespace ComplexAnalyticNs58
variable (a : ComplexAnalyticNs58)
def ArtinGaloisNs1316 (A : Subgroup a.G) (w : ℕ) (f : a.H) : Prop := ∀ g ∈ A, a.j g ^ w * a.π g f = f
def deriv_dvd_lem (f : Fin (a.n + 1) → a.H) : a.H :=
  (Matrix.of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H).det
structure ComplexAnalyticNs18 (Γ : Subgroup a.G) (w : ℕ) {κ : Type} (θ : κ → a.H) : Prop where
  op : Γ ∈ a.Op ∧ 0 < w
  full : ∀ i f, a.ArtinGaloisNs1316 Γ (w * i) f ↔ ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous i ∧ f = aeval θ P
  alg : ∀ y ∈ a.cm, ∀ i l, a.ev y (θ i) / a.ev y (θ l) ∈ AlgebraicNumbers
  matrixLinearDef_1020 : ∀ I, ∃ Q : MvPolynomial κ AlgebraicNumbers, Q.IsHomogeneous ((a.n + 1) * w + 1) ∧ a.deriv_dvd_lem (θ ∘ I) ^ w = aeval θ (map (algebraMap AlgebraicNumbers ℂ) Q)
  wz : ∀ y, ∃ I, a.ev y (θ (I 0) * a.deriv_dvd_lem (θ ∘ I)) ≠ 0
def MatrixLinearNs1254 (k : ℕ) : Prop := (∃ (Γ : _) (w r e : ℕ) (θ : Fin r → a.H), a.ComplexAnalyticNs18 Γ w θ ∧ k = w * (e + 1)) ∧ ∀ A ∈ a.Op,
  (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → a.H), a.ComplexAnalyticNs18 Γ w θ) ∧ ∀ w (f : Option (Fin (a.n + 1)) → a.H), (∀ o, a.ArtinGaloisNs1316 A w (f o)) →
    ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0
structure MatrixLinearNs2322 (Γ : Subgroup a.G) (w : ℕ) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) : Prop
    extends a.ComplexAnalyticNs18 Γ w θ where
  idx : ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  mvpolyPolyIdealDef_138 : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.ArtinGaloisNs1316 A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  model : MatrixLinearNs2372.F.ArtinGaloisNs80 Set.univ (fun y i => a.ev y (θ i)) 𝒯
structure MatrixLinearNs2044 (σ : ℂ ≃+* ℂ) (Γ : ℕ → Subgroup a.G) (ℛ : ℕ → a.Y → a.Y → Prop) : Prop where
  cof : ∀ A ∈ a.Op, ∃ N, 0 < N ∧ Γ N ≤ A
  tot : ∀ N, 0 < N → (∀ y, ∃ y', ℛ N y y') ∧ (∀ y', ∃ y, ℛ N y y') ∧
    ∀ y y', ℛ N y y' → (y ∈ a.cm ↔ y' ∈ a.cm) ∧ ∀ L, L ∣ N → ℛ L y y'
  lin : ∀ N, 0 < N → ∃ (w r : ℕ) (θ : Fin r → a.H) (B : Matrix (Fin r) (Fin r) ℂ), a.ComplexAnalyticNs18 (Γ N) w θ ∧ B.det ≠ 0 ∧
    ∀ y y', ℛ N y y' → ConvexMeasureNs1122 (fun i => σ (a.ev y (θ i))) (B *ᵥ fun i => a.ev y' (θ i))
structure PolynomialRingsNs1332 (T : CombinatoricsGraphNs618) where
  pt : ℂˣ × a.Y ≃ T.X
  g : a.G ≃* T.G
  sc : ∀ (s t : ℂˣ) y, s • pt (t, y) = pt (s * t, y)
  act : ∀ γ y, ∃ s : ℂˣ, pt (1, γ • y) = s • g γ • pt (1, y) ∧ s.1 = a.ev (γ • y) (a.j γ) ^ T.k
  op : ∀ A, A ∈ T.Op ↔ A.comap g.toMonoidHom ∈ a.Op
  can : T.IsCompactAbsExistsPred2 ∧ T.n = a.n
  artin_galois_prop_lem_1672 : ∀ b, ∃ f, ∀ y, a.ev y f = T.ev (pt (1, y)) b
  polynomial_rings_iff_lem_218 : ∀ A ∈ a.Op, ∀ i f, a.ArtinGaloisNs1316 A (T.k * i) f → ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R),
    (∀ e, T.PolynomialRingsNs64 i (b e) ∧ ∀ γ ∈ A, T.ρ (g γ) (b e) = b e) ∧ ∀ y, a.ev y f = ∑ e, c e * T.ev (pt (1, y)) (b e)
  finrankDef_12 : ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e, a.MatrixLinearNs2322 Γ w θ 𝒯 → T.k = w * (e + 1) →
    ∃ (m : T.MatrixLinearNs1644) (ε : m.κ ≃ (Fin (e + 1) → κ)), (∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ) ∧
      (∀ y i, T.ev (pt (1, y)) (m.z i) = ∏ l, a.ev y (θ (ε i l))) ∧ (∀ A ∈ 𝒯, A.card ≤ m.e) ∧
      (∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l) ∧
      ∃ E : Finset AlgebraicNumbers, ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.MatrixLinearNs2044 σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
        (∀ y y', ℛ 1 y y' → ConvexMeasureNs1122 (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.CoreArithmeticNs3736 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
          ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
            ∃ s : ℂˣ, T.CombinatoricsGraphNs820 σ Φ A (pt (t, y)) (s • pt (t', y'))
end ComplexAnalyticNs58
def IsSubmoduleExistsPred114 : Prop := ∀ (a : ComplexAnalyticNs58) (k : ℕ), a.MatrixLinearNs1254 k → ∃ T : CombinatoricsGraphNs618, T.k = k ∧ Nonempty (a.PolynomialRingsNs1332 T)
def IsAnalyticNormEventuallyPred : Prop := ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (f b : (Fin n → ℂ) → ℂ), IsOpen Ω → IsPreconnected Ω → AnalyticOnNhd ℂ f Ω →
  AnalyticOnNhd ℂ b Ω → (∃ v ∈ Ω, b v ≠ 0) → (∀ v ∈ Ω, ∃ C : ℝ, ∀ᶠ u in nhds v, ‖f u‖ ≤ C * ‖b u‖) →
    ∃ h, AnalyticOnNhd ℂ h Ω ∧ ∀ v ∈ Ω, f v = b v * h v
def PolynomialRingsStruct412 : Prop := ∀ (D D' : PolynomialRingsNs280) d α, ArtinGaloisNs3002 D D' d α → ∃ j ∈ D.IsNormAbsExistsPred8, j⁻¹ ∈ D.IsNormAbsExistsPred8 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ (D = D' → α ≍ (1 : CoreArithmeticNs1920 D.n ℚ) → j = 1) ∧
  (∀ f ∈ D'.IsNormAbsExistsPred8, (fun y => f (mvpoly_poly_eq_lem_4 α y)) ∈ D.IsNormAbsExistsPred8) ∧ (∀ g g', D.MatrixLinearNs62 D g → D'.MatrixLinearNs62 D' g' → α * g = g' * α → ∀ y ∈ D.X,
    D'.detDef_26 (coeff_deg_sum_mem_lem g') (mvpoly_poly_eq_lem_4 α y) * j y = j (mvpoly_poly_eq_lem_4 g y) * D.detDef_26 (coeff_deg_sum_mem_lem g) y) ∧ ∀ (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (c' : ComplexAnalyticNs6.ComplexAnalyticNs30 D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ),
      s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.IsNormAbsExistsPred8) → ∀ y ∈ D.X, MatrixLinearNs806.deriv_dvd_lem c (fun i x => f i (mvpoly_poly_eq_lem_4 α x)) y * j y = s * MatrixLinearNs806.deriv_dvd_lem c' (f ∘ Fin.cast e) (mvpoly_poly_eq_lem_4 α y)
def CombinatoricsGraphNs484 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M, 0 < M → 3 ∣ M → ∃ (T : CombinatoricsGraphNs618) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644), Is o 1 C M m ∧
  AbelianHeightsNs16.ConvexMeasureNs1494 D M (C.θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin (C.r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * C.θ M y (ε i)
def IsComplexAnalyticEqPred156 : Prop := IsSubmoduleExistsPred114 → IsAnalyticNormEventuallyPred → PolynomialRingsStruct412 → IsMatrixExistsPred248 ∧ CombinatoricsGraphNs484

def IsValSumExistsPred : Prop := SchemesCurvesNs.IsPolynomialRingsEqPred1216 fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.SchemesCurvesNs856 V A → ∀ h ∈ m.A V ⊤, (∃ x, m.ArtinGaloisNs1088 V x ∧ V.valuation (T.ev x h) = 1) →
  ∀ (l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.polynomial_rings_exists_lem A) →
    (∀ x, m.ArtinGaloisNs1088 V x → m.WittSubspaceNs42 AlgebraicNumbers x → V.valuation (T.ev x h) = 1 → ∑ i, a i * T.ev x (f i) ∈ V) → ∀ c ∈ m.χ,
      ∃ (N r : ℕ) (a' : Fin r → V) (b : Fin r → m.B V A), ∀ x,
        T.ev x (m.prod_eq_lem_2 c) ^ N * ∑ i, a i * T.ev x (f i) = ∑ i, (a' i).1 * T.ev x (b i).1
def IsComplexAnalyticExistsPred80 : Prop := ∀ (T : CombinatoricsGraphNs618) (D D' : PolynomialRingsNs280) (o : ArtinGaloisNs300 T D) α (C : D'.LinearRecurrenceNs6) M₀ m M w, (∃ d, ArtinGaloisNs3002 D D' d α) → 0 < M₀ → 3 ∣ M₀ → Is o α C M₀ m →
  0 < M → 3 ∣ M → AbelianHeightsNs16.ConvexMeasureNs1494 D' M (C.θ M) w → ∀ A : Subgroup T.G, (∀ g, g ∈ A ↔ ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, α * o.mat g = matrixMatrixDef_106 γ.1 * α) →
    ∃ (b : (Fin T.k → Fin (C.r M)) → T.R) (s : T.X → ℂ),
    (∀ I, T.PolynomialRingsNs64 w (b I) ∧ b I ∈ T.polynomial_rings_exists_lem A ∧ ∀ x, s x ≠ 0 ∧ T.ev x (b I) = s x * ∏ l, C.θ M (mvpoly_poly_eq_lem_4 α (o.pr x)) (I l)) ∧
    ∀ j, ∀ f ∈ T.polynomial_rings_exists_lem A, T.PolynomialRingsNs64 (w * j) f → ∃ P : MvPolynomial _ AlgebraicNumbers, P.IsHomogeneous j ∧ f = aeval b P

end PureShimura.MatrixLinearNs14
