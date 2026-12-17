import Proofs.Derivation.DerivationPolyMatrix5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix MvPolynomial NumberField

variable {D : AuxStruct54} (C : D.AuxNs171) (s : AuxNs38) (K : IntermediateField ℚ ℂ) (N : ℕ)
structure DerivationMatrixDetStruct where
  R : Type
  [ring : CommRing R]
  dom : IsDomain R
  o : 𝓞 K →+* R
  un : IsUnit (N : R)
  t : Fin s.m → R
  aux_sym_4369 : (eval₂Hom o t).Etale
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → aux_sym_3583 s.N R
  aux_sym_7285 : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  aux_sym_1211 : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  i : Fin (C.r 3)
  f : Fin (C.r 3) → R
  aux_sym_4076 : ∃ T ∈ C.𝒯 3, ∀ j ∈ T, IsUnit (f j)
  eta : ∃ h : Rˣ, h.1 ∈ Subring.closure (Set.range o ∪ Set.range f) ∧
    (Subring.closure (insert h⁻¹.1 (Set.range o ∪ Set.range f))).subtype.Etale
  aux_sym_7508 : (R →+* ℂ) → aux_sym_3583 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  all : ∀ x, (∃ y E, aux_sym_7508 x y E) ↔ ∀ a, x (o a) = (a : K)
  fr : ∀ x y E, aux_sym_7508 x y E → y ∈ D.X ∧ Frame s y E ∧ (∀ j, x (f j) * C.θ 3 y i = C.θ 3 y j) ∧ ∀ y' E', aux_sym_7508 x y' E' ↔
    ∃ γ ∈ D.aux_sym_5807 3, y' = aux_sym_47 γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  aux_sym_5950 : ∀ x y E w, aux_sym_7508 x y E → D.AuxNs4853 w → w 0 = y → ∃ (ξ : ℂ → R →+* ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), ξ 0 = x ∧ F 0 = E ∧
    ∀ᶠ z in nhds (0 : ℂ), aux_sym_7508 (ξ z) (w z) (F z) ∧ (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
      ((ad s.L ℂ (∑ j, deriv (ξ · (t j)) z • fun c' => ξ z (A j c')) * F z) c k) z
attribute [instance] DerivationMatrixDetStruct.ring
variable {K N}
structure AuxNs1678 (𝒢 : Set (DerivationMatrixDetStruct C s K N)) : Prop where
  fin : 𝒢.Finite ∧ FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K
  gen : ∀ y ∈ D.X, ∃ g ∈ 𝒢, ∃ x E, g.aux_sym_7508 x y E
  aux_sym_5928 : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : aux_sym_360 p) y, auxDef_8790 v C y → ∃ g ∈ 𝒢, ∃ x E, g.aux_sym_7508 x y E ∧ ∀ r, x r ∈ v.V
  aux_sym_7594 : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ (σ : ℂ ≃+* ℂ) d α β x x' y y' E E' F F' u u' (c : aux_sym_5046 s.N ℂ), (∀ a ∈ K, σ a = a) → aux_sym_10430 D D d α →
    C.AuxNs1714 σ y y' u → C.AuxNs1714 σ (aux_sym_79 α y) (aux_sym_79 β y') u' → aux_sym_5838 u u' α β → g.aux_sym_7508 x y E → g'.aux_sym_7508 x' (aux_sym_79 α y) E' →
    g.aux_sym_7508 (σ.toRingHom.comp x) y' F → g'.aux_sym_7508 (σ.toRingHom.comp x') (aux_sym_79 β y') F' → E' * aux_decl_38 α = c * E → F' * aux_decl_38 β = c.map σ * F
  int : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : aux_sym_360 p), ∀ d ∈ auxDef_501 D.n p, ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ α x x' y E E' (c : aux_sym_5046 s.N ℂ),
    aux_sym_10430 D D d α → g.aux_sym_7508 x y E → g'.aux_sym_7508 x' (aux_sym_79 α y) E' → (∀ r, x r ∈ v.V) → (∀ r, x' r ∈ v.V) → E' * aux_decl_38 α = c * E → ∀ i j, c i j ∈ v.V
variable {p : ℕ} [Fact p.Prime] (v : aux_sym_360 p) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l)
structure IdealRingHomStruct (𝒢 : Set (DerivationMatrixDetStruct C s K N)) (δ : aux_sym_5046 D.n ℚ) (𝒜 : ∀ M, Set (AuxStruct121 v C s M))
    (Φ : ∀ {M} (a : AuxStruct121 v C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R) : Prop extends RingHomStruct4 v C s H δ 𝒜 Φ where
  aux_sym_7911 : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.aux_sym_7508 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.aux_sym_7508 ξ y' E' ↔ g.aux_sym_7508 (v.V.subtype.comp (ξ.comp j)) y' E'
  aux_sym_10587 : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', AuxStruct9 a i f → AuxStruct9 b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (aux_sym_444 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = aux_sym_444 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = aux_sym_444
def intermediateFieldIdealPrimeDef_4 (S : aux_sym_10109) : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (DerivationMatrixDetStruct (S.C D) s K N₀)), s.L = H.L ∧ aux_sym_5566.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ AuxNs1678 (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : aux_sym_360 p, (∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, IdealRingHomStruct (S.C D) s v H 𝒢 δ 𝒜 Φ))
def finsetCardDef_69 : Prop := aux_sym_5566.AuxNs366 fun H c Λ => ∀ (p : ℕ) [Fact p.Prime] (ϖ : ℚ_[p]ˣ) ν (s : Finset _), c < p → ϖ.1 = p →
  (∀ i, |H.wt i ⬝ᵥ ν| ≤ 1) → (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν = 1) → Set.encard {S : Set (aux_sym_5046 _ ℚ_[p]) |
    ∃ k ∈ aux_sym_5566.G H Λ (PadicInt.subring p), S = (k * H.aux_sym_9569 ν ϖ * ·) '' aux_sym_5566.G H Λ (PadicInt.subring p)} < (2 * p ^ s.card : ℕ)

end aux_sym_6671.AuxNs6498
