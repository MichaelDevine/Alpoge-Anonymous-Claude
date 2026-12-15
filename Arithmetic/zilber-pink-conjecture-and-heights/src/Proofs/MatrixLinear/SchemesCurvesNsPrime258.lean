import Proofs.ArtinGalois.SchemesCurvesNsPolynomialRingsLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618

variable {T : CombinatoricsGraphNs618} (m m' : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (p : ℕ) (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[AlgebraicNumbers] T.R)
def primeDef_258 : ℕ := (m'.Γ.comap (MulAut.conj g).toMonoidHom).relIndex m.Γ
structure ArtinGaloisNs842 : Prop where
  tac_step_4 : T.IsCompactAbsExistsPred2 ∧ ArtinGaloisNs636 m V p ∧ ArtinGaloisNs636 m' V p ∧ m.IsDiffMatrixExistsPred6 V
  pb : PolynomialRingsNs1260 s g Φ ∧ s.1 ∈ AlgebraicNumbers ∧ V.valuation (s.1 * p ^ T.k) = 1
  le : primeDef_258 m' m g⁻¹ ≤ p + 1
def PolynomialRingsNs1906 (x : T.X) : Prop := m.ArtinGaloisNs1088 V x ∧ m'.ArtinGaloisNs1088 V (s • g • x)
abbrev submoduleDef_176 : Set T.R := .range fun j => Φ (m'.z j)
def IsArtinGaloisEqPred1272 : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644) V p s g Φ, ArtinGaloisNs842 m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) ∧
  (∀ w, m'.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) → m.PolynomialRingsNs106 V w ∧ MatrixLinearNs1324 V fun K π =>
    CombinatoricsGraphNs72 (SchemesCurvesNs922 T K (submoduleDef_176 m' Φ)) (SchemesCurvesNs922 T K (submoduleDef_176 m' Φ ∪ .range m.z)) w p (combinatoricsGraphDef_36 T π) fun i => T.ι (m.z i)) ∧
  ∀ x, PolynomialRingsNs1906 m m' V s g x → ∃ w, m'.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) ∧ ∃ i, w.valuation (T.ι (m.z i)) = 1
def IsValExistsPred78 : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644) V p s g Φ x, ArtinGaloisNs842 m m' V p s g Φ → PolynomialRingsNs1906 m m' V s g x → ∀ N ∈ T.Op,
  (N.subgroupOf m'.Γ).Normal → (∀ γ ∈ N, γ ∈ m'.Γ → g⁻¹ * γ * g ∈ m.Γ) → p ∣ N.relIndex m'.Γ
variable {κ κ' : Type} [Field κ] [Field κ'] {m m' V}
def ConvexMeasureNs1340 (r : m.A V ⊤ →+* κ) : Prop := (∀ a, r a = 0 ↔ a ∈ m.coreArithmeticDef_62 V ⊤) ∧ ∀ b, ∃ a a', b = r a / r a'
def zmodZmodDef_140 (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (i : m.κ) : m.A V ⊤ := ⟨m.z i, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
variable (r : m.A V ⊤ →+* κ) (r' : m'.A V ⊤ →+* κ') (φ : κ' →+* κ)
def idealDerivDef_2 (j : ℕ) (b : κ) : Prop := ∃ (d : ℕ) (a a' : m.A V ⊤), T.PolynomialRingsNs64 (d + j) a.1 ∧ T.PolynomialRingsNs64 d a'.1 ∧ r a' ≠ 0 ∧ b * r a' = r a
def SchemesCurvesNs522 (τ : T.R →ₐ[AlgebraicNumbers] PolynomialRingsNs8 T ℂ) : Prop := ∀ a', PolynomialRingsNs1006 V (τ (Φ a'.1)) ∧ ∀ a b, φ (r' a') * r b = r a → CoreArithmeticNs3798 V (τ (Φ a'.1 * b.1 - a.1))
def MatrixLinearNs556 (N : ℕ) : Prop := (∀ j, idealDerivDef_2 r 1 (φ (r' (zmodZmodDef_140 m' V j)))) ∧ PolynomialRingsLemmasNs φ.fieldRange ⊤ N ∧
  φ '' (r' '' {a | a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤}) = r '' {a | a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤}
structure CombinatoricsGraphNs812 : Prop where
  pb : PolynomialRingsNs1260 s g Φ
  norm_lt_of_prime_lem : ∃ w, m.PolynomialRingsNs106 V w ∧ m'.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) ∧ ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1
  artinGaloisDef_1108 : MatrixLinearNs556 r r' φ p
  ins : (∀ y, y ^ p ∈ φ.range) ∧ ¬ Function.Surjective φ
  int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))
  reg : ∀ γ ∈ m.Γ, ∀ γ' ∈ m'.Γ, ∀ Φ' x I τ, PolynomialRingsNs1260 s (γ' * g * γ) Φ' → IsMvpolyPolyPropPred34 m V x I τ → m'.ArtinGaloisNs1088 V (s • (γ' * g * γ) • x) →
    SchemesCurvesNs522 Φ' r r' φ τ
def IsArtinGaloisEqPred2076 (P : ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (_ : ℕ) (κ κ' : Type) [Field κ] [Field κ'],
    (m.A V ⊤ →+* κ) → (m'.A V ⊤ →+* κ') → Prop) : Prop := ∀ T m m' V p (κ κ' : Type) [Field κ] [Field κ'] r r',
  ArtinGaloisNs636 m V p → ArtinGaloisNs636 m' V p → ConvexMeasureNs1340 r → ConvexMeasureNs1340 r' → P T m m' V p κ κ' r r'
def LinIndepAbsStruct : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644) V p s g Φ, ArtinGaloisNs842 m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) →
  ∀ f, T.ι f ∈ SchemesCurvesNs922 T ⊤ (.range m.z ∪ submoduleDef_176 m' Φ) → (∀ w, m'.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) →
    m.PolynomialRingsNs106 V w ∧ T.ι f ∈ w ∧ MatrixLinearNs1324 V fun K π => ∀ y ∈ SchemesCurvesNs922 T K (.range m.z ∪ submoduleDef_176 m' Φ), y ∈ w →
      ∃ a ∈ SchemesCurvesNs922 T K (.range m.z), w.valuation (y - a) ≤ w.valuation (combinatoricsGraphDef_36 T π)) →
  ∀ x I τ, IsMvpolyPolyPropPred34 m V x I τ → m'.ArtinGaloisNs1088 V (s • g • x) → PolynomialRingsNs1006 V (τ f)
def MatrixLinearNs1980 : Prop := IsArtinGaloisEqPred2076 fun _ m m' V p _ _ _ _ r r' => ∀ s g Φ s' Φ' x x', ArtinGaloisNs842 m m' V p s g Φ → ArtinGaloisNs842 m' m V p s' g⁻¹ Φ' →
  PolynomialRingsNs1906 m m' V s g x → PolynomialRingsNs1906 m' m V s' g⁻¹ x' → ∃ φ, CombinatoricsGraphNs812 p s g Φ r r' φ
def IsMatrixLinearEqPred1446 : Prop := IsArtinGaloisEqPred2076 fun T m m' V _ _ κ' _ _ r r' => ∀ (m'' : T.MatrixLinearNs1644) (h_step_hyp_61990 : Type) [Field h_step_hyp_61990] (r'' : m''.A V ⊤ →+* h_step_hyp_61990)
  s g Φ φ x I τ Φ' (φ' : h_step_hyp_61990 →+* κ') I' τ', PolynomialRingsNs1260 s g Φ → IsMvpolyPolyPropPred34 m V x I τ → SchemesCurvesNs522 Φ r r' φ τ → IsMvpolyPolyPropPred34 m' V (s • g • x) I' τ' →
    SchemesCurvesNs522 Φ' r' r'' φ' τ' → SchemesCurvesNs522 (Φ'.trans Φ) r r'' (φ.comp φ') τ
def PolynomialRingsStruct452 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ w, m.PolynomialRingsNs106 V w → ∀ E : Finset T.R, (∀ f ∈ E, T.ι f ∈ w) → ∃ a : m.A V ⊤,
  a ∉ m.coreArithmeticDef_62 V ⊤ ∧ ∀ x, (∀ i, T.ev x (m.z i) ∈ V) → V.valuation (T.ev x a.1) = 1 → ∃ γ ∈ m.Γ, ∀ f ∈ E, T.ev (γ • x) f ∈ V ∧
    (V.valuation (T.ev (γ • x) f) < 1 ↔ w.valuation (T.ι f) < 1)

def matrix_eq_lem_36 {σ R : Type} [CommRing R] (i : σ) (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun μ => (μ i + 1) * coeff (μ + .single i 1) F
structure MatrixLinearRingNs4 (c : m.κ →₀ ℕ) (I : MatrixLinearNs1568 m) (D : Fin (T.n + 1) → Derivation ℤ κ κ) : Prop where
  dual : (of fun i b => D i (r (zmodZmodDef_140 m V (I b)))) = 1
  span : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : κ →+ L), (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
    ∀ y, δ y = ∑ i, δ (r (zmodZmodDef_140 m V (I i))) * χ (D i y)
  jac : ∀ (I' : MatrixLinearNs1568 m) (J J' : m.A V ⊤), J.1 = m.J I → J'.1 = m.J I' → r J' = r J * (of fun i b => D i (r (zmodZmodDef_140 m V (I' b)))).det ^ T.k
  coeff_eq_lem_692 : ∀ j y, idealDerivDef_2 r j y → ∑ i, r (zmodZmodDef_140 m V (I i)) * D i y = j * y
  ker : ∀ y, (∀ i, D i y = 0) ↔ ∃ y', y = y' ^ p
  reg : ∀ i (a h : m.A V ⊤), h.1 = complexAnalyticDef_2 m c I → ∃ (N : ℕ) (b : m.A V ⊤), r h ^ N * D i (r a) = r b ∧ ∀ x τ, T.ev x h.1 ≠ 0 →
    sumDef_210 m x I τ → τ h.1 ^ N * matrix_eq_lem_36 i (τ a.1) = τ b.1
def LinIndepPrimeProdStruct : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (r : ℕ) (y : Fin r → κ)
  (D : Fin r → Derivation ℤ κ κ), (of fun i b => D i (y b)) = 1 →
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) ∧
    ((∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) → ∀ x, (∀ i, D i x = 0) → ∃ x', x = x' ^ p)
def IsMatrixLinearExistsPred316 : Prop := IsArtinGaloisEqPred2076 fun T m _ V p _ _ _ _ r _ => T.IsCompactAbsExistsPred2 → ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = complexAnalyticDef_2 m c I → r h ≠ 0 → ∃ D, MatrixLinearRingNs4 p r c I D
def MatrixLinearNs2598 : Prop := IsArtinGaloisEqPred2076 fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = complexAnalyticDef_2 m c I → ∀ b : κ,
  (∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 → (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) →
    b ∈ O) → ∃ (N : ℕ) (a : m.A V ⊤), r h ^ (N + 1) * b = r a
def IsPolynomialRingsNeZeroPred12 : Prop := IsArtinGaloisEqPred2076 fun T m m' V _ κ κ' _ _ r r' => T.IsCompactAbsExistsPred2 → m.IsDiffMatrixExistsPred6 V → m'.IsDiffMatrixExistsPred6 V → ∀ χ : κ' →+* κ, MatrixLinearNs556 r r' χ 1 →
  ∃ θ, θ ≠ 0 ∧ idealDerivDef_2 r 0 θ ∧ ∀ j, r.IsIntegralElem (θ * χ (r' (zmodZmodDef_140 m' V j)))
def IsPolyDiffExistsPred : Prop := IsArtinGaloisEqPred2076 fun T m m' V p κ κ' _ _ r r' => T.IsCompactAbsExistsPred2 → m.IsDiffMatrixExistsPred6 V → m'.IsDiffMatrixExistsPred6 V → ∀ φ : κ' →+* κ, MatrixLinearNs556 r r' φ (p ^ T.n) →
  (∀ j l, ∃ y, φ (r' (zmodZmodDef_140 m' V j) / r' (zmodZmodDef_140 m' V l)) = y ^ p) → ∃ χ : κ' →+* κ, MatrixLinearNs556 r r' χ 1 ∧ (∀ y, idealDerivDef_2 r' 0 y → χ y ^ p = φ y) ∧
    (∀ j, r.IsIntegralElem (χ (r' (zmodZmodDef_140 m' V j)))) ∧ ∀ i, (χ.comp r').IsIntegralElem (r (zmodZmodDef_140 m V i))
def IsMatrixLinearExistsPred592 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) K π s, m.PolynomialRingsNs30 K → ∃ (d : ℕ) (D : T.R), T.PolynomialRingsNs64 d D ∧ ∀ K' V p, K ≤ K' → m.PolynomialRingsNs30 K' →
  m.CoreArithmeticNs3170 V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), ConvexMeasureNs1340 r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, idealDerivDef_2 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.PolynomialRingsNs64 (d + j) a.1 ∧ r D' * b = r a
def IsValLtPred6 (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (d : ℕ) (S : Set T.X) : Prop :=
  ∀ a : m.A V ⊤, T.PolynomialRingsNs64 d a.1 → (∀ x ∈ S, V.valuation (T.ev x a.1) < 1) → a ∈ m.coreArithmeticDef_62 V ⊤
def IsMatrixLinearEqZeroPred14 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) (d : ℕ) (S : Set T.X), (∀ x ∈ S, m.WittSubspaceNs42 AlgebraicNumbers x) →
  (∀ f ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) →
    ∃ S₀ ⊆ S, S₀.Finite ∧ IsPrimeValExistsPred4 fun _ V => IsValLtPred6 m V d S₀ ∧ ∀ x ∈ S₀, m.ArtinGaloisNs1088 V x
def coreArithmeticDef_830 (m : T.MatrixLinearNs1644) (x : T.X) (v : Fin T.n → T.R →ₗ[AlgebraicNumbers] ℂ) : Prop := (∀ i f f', v i (f * f') = T.ev x f * v i f' + T.ev x f' * v i f) ∧
  ∀ (c₀ : ℂ) (c : Fin T.n → ℂ), (∀ j, c₀ * T.ev x (m.z j) + ∑ i, c i * v i (m.z j) = 0) → c = 0
structure ConvexMeasureNs1988 (r : m.A V ⊤ →+* κ) (x : T.X) (s : Fin T.n → ℂˣ) (δ : Fin T.n → T.G) (Φ : Fin T.n → T.R ≃ₐ[AlgebraicNumbers] T.R)
    (φ : Fin T.n → κ →+* κ) : Prop where
  pf : ∀ j, CombinatoricsGraphNs812 p (s j) (δ j) (Φ j) r r (φ j)
  fix : m.ArtinGaloisNs1088 V x ∧ ∀ j, s j • δ j • x = x ∧ ∀ i, Commute (δ i) (δ j)
  tg : ∃ (v : _) (l : Fin T.n → Fin T.n → ℂ), coreArithmeticDef_830 m x v ∧ ∀ j i, (∀ f, v i (Φ j f) = l j i * v i f) ∧
    V.valuation (l j i) = if i = j then V.valuation p else 1
def IsMatrixLinearExistsPred74 : Prop := IsArtinGaloisEqPred2076 fun T m _ V p _ _ _ _ r _ => T.IsCompactAbsExistsPred2 → ∀ x s δ Φ φ, ConvexMeasureNs1988 p r x s δ Φ φ → (∀ i j, Commute (φ i) (φ j)) ∧
  MatrixLinearNs556 r r (List.ofFn φ).prod (p ^ T.n) ∧ ∀ j l, ∃ y, (List.ofFn φ).prod (r (zmodZmodDef_140 m V j) / r (zmodZmodDef_140 m V l)) = y ^ p
def IsSubmoduleAbsExistsPred60 : Prop := IsArtinGaloisEqPred2076 fun T m _ V p _ _ _ _ r _ => T.IsCompactAbsExistsPred2 → m.IsDiffMatrixExistsPred6 V → ∀ x s δ Φ φ, ConvexMeasureNs1988 p r x s δ Φ φ → ∀ (d : ℕ) (D : m.A V ⊤) S,
  r D ≠ 0 → (∀ b, idealDerivDef_2 r 1 b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.PolynomialRingsNs64 (d + 1) a.1 ∧ r D * b = r a) → IsValLtPred6 m V (d + 2) S →
  (∀ y ∈ S, m.ArtinGaloisNs1088 V y ∧ (∀ i, V.valuation (T.ev y (m.z i) ^ p - T.ev y (m.z i)) < 1) ∧
    ∀ j, ∃ γ ∈ m.Γ, ∃ γ' ∈ m.Γ, s j • (γ' * δ j * γ) • y = y) →
  ∀ j l, (List.ofFn φ).prod (r (zmodZmodDef_140 m V j) / r (zmodZmodDef_140 m V l)) = (r (zmodZmodDef_140 m V j) / r (zmodZmodDef_140 m V l)) ^ p

end PureShimura.SchemesCurvesNs
