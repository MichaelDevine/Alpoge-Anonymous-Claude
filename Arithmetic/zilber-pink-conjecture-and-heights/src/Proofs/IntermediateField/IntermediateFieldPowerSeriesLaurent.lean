import Proofs.IntermediateField.IntermediateFieldMatrixPrime
import Proofs.Prime.RingHomPrimeCoprime

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : aux_sym_360 p} {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {M : ℕ} (a : AuxStruct121 v C s M)
def aux_sym_7859 {M' : ℕ} (a' : AuxStruct121 v C s M') (η : a'.R →+* a.R) : Prop := (∀ i, η (a'.t i) = a.t i ∧ ∀ c, η (a'.A i c) = a.A i c) ∧ Over a a' η 1 1
def aux_sym_9593 (a' : AuxStruct121 v C s M) (h : a.R) (η : a.R →+* a'.R) : Prop := aux_sym_7859 a' a η ∧ IsUnit (η h) ∧
  (∀ r, ∃ r₀ k, (p : a'.R) ∣ η h ^ k * r - η r₀) ∧ (∀ r, (p : a'.R) ∣ η r → (p : a.R) ∣ r) ∧
  (∀ x y E, a.aux_sym_7508 (RingHom.comp x η) y E → a'.aux_sym_7508 x y E) ∧ ∀ (T : Type) [CommRing T] (f : a.R →+* T),
    IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! f' : a'.R →+* T, f'.comp η = f
variable (v C s) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l) (𝒜 : ∀ M, Set (AuxStruct121 v C s M))
structure AuxStruct38 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (DerivationMatrixDetStruct C s K N)) (r m : ℕ) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.aux_sym_7508 x y E
  cover : ∀ M y, M.Coprime p → auxDef_8790 v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.aux_sym_7508 x y E
  aux_sym_6318 : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → aux_sym_10430 D D d α → y ∈ D.X → b.aux_sym_7508 x' (aux_sym_79 α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.aux_sym_7508 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, AuxStruct9 a i f ∧ AuxNs3480 a i f ∧ ∀ g, aux_sym_5701 v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.aux_sym_7508 x y E → g y = (∑ l, c l * x (h l) : v.V)
  aux_sym_8474 : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, AuxStruct9 a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' aux_sym_444, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp aux_sym_444 η = ξ ∧ RingHom.comp aux_sym_444 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, auxDef_8790 v C y → ∃ a ∈ 𝓕, ∃ x E, a.aux_sym_7508 x y E
  fld_509 : ∀ (e : ℕ) i y, 0 < e → AuxStruct76 v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.aux_sym_7508 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, AuxStruct9 a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  aux_sym_9570 : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.aux_sym_7508 x y E → b.aux_sym_7508 x' y' E' →
    ∃ g ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.aux_sym_7508 x y E → b.aux_sym_7508 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.aux_sym_7508 x'' y E''
  aux_sym_7911 : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.aux_sym_7508 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.aux_sym_7508 ξ y' E' ↔ g.aux_sym_7508 (v.V.subtype.comp (ξ.comp j)) y' E'
  aux_sym_10587 : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', AuxStruct9 a i f → AuxStruct9 b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (aux_sym_444 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = aux_sym_444 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = aux_sym_444
  sg : aux_sym_4990 v C s 𝒜
  tg : AuxNs3998 𝒜
  aux_sym_3869 : idealRingHomSubringDef_3 𝒜
  dom : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ ∃ x y E, a.aux_sym_7508 x y E
  loc : ∀ M, ∀ a ∈ 𝒜 M, ∀ h, ¬ (p : a.R) ∣ h → ∃ a' ∈ 𝒜 M, ∃ η, aux_sym_9593 a a' h η
  aux_sym_5807 : ∀ M, ∀ a ∈ 𝒜 M, (∃ M', M = 3 * M' ∧ M'.Coprime p) ∧ ∃ b ∈ 𝒜 3, ∃ j : b.R ≃+* a.R, aux_sym_7859 a b j.toRingHom
  aux_sym_7062 : ∀ σ (σ' : v.V →+* v.V) M y₀ h_step_55628 u₀, v.auxDef_8896 σ ∨ v.AuxNs3849 σ → (∀ x, (σ' x : ℂ) = σ x) → C.AuxNs1714 σ y₀ h_step_55628 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∃ c ∈ 𝒜 3, ∃ j : c.R ≃+* b.R, aux_sym_7859 b c j.toRingHom ∧ aux_sym_7859 a c (j.trans ι).toRingHom) ∧
      ∀ x y E y' u, a.aux_sym_7508 x y E → C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) (u₀ M) → ∃ E', b.aux_sym_7508 ((σ'.comp x).comp ι.toRingHom) y' E'
  fld_1698 : coprimeSumDef 𝒜 r m c 𝔱
  up : AuxStruct134 𝒜
  fld_331 : ringHomDef_70 𝒜
variable (Φ : ∀ {M} (a : AuxStruct121 v C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R)
structure AuxStruct248 (c : aux_sym_3583 D.n ℝ) (δ : aux_sym_5046 D.n ℚ) : Prop where
  aux_sym_1870 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ, Lift a φ → AuxNs3026 a φ (Φ a φ)
  iso : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ c ∈ 𝒜 3, ∀ (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R), aux_sym_7859 b c j.toRingHom →
    aux_sym_7859 a c (j.trans ι).toRingHom → ∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → aux_sym_10430 D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → AuxNs6441 (Φ a φ) → ∀ x y E, a.aux_sym_7508 x y E →
    ∃ γ ∈ D.aux_sym_5807 3, aux_sym_2504 v C (δ * aux_sym_3395 γ.1) y ∧ aux_sym_6738 a a p φ (Φ a φ) (δ * aux_sym_3395 γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.aux_sym_7508 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.aux_sym_7508 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ AuxNs6441 (Φ b φ')
  aux_sym_8814 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : aux_sym_5046 s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (aux_sym_3864 a (aux_sym_133 I)).map φ) * Φ a φ =
        p ^ k • Q
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → aux_sym_10430 D D d α → a.aux_sym_7508 x (aux_sym_79 α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  aux_sym_8267 : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → AuxNs6441 (Φ a φ) → Nat.Coprime d p → aux_sym_10430 D D d β → a.aux_sym_7508 x (aux_sym_79 β c) E →
    ∃ γ ∈ D.aux_sym_5807 3, ∃ β', aux_sym_10430 D D d β' ∧ δ * aux_sym_3395 γ.1 * β = β' * δ ∧ aux_sym_6738 a a p φ (Φ a φ) (δ * aux_sym_3395 γ.1) x (aux_sym_79 β c)
  inr : ringHomDef_52 v C s H 𝒜 Φ
structure IntermediateFieldIdealRingHomStruct {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (DerivationMatrixDetStruct C s K N)) (r m : ℕ) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) (δ : aux_sym_5046 D.n ℚ) :
    Prop extends AuxStruct38 v C s H 𝒜 𝒢 r m c 𝔱, AuxStruct248 v C s H 𝒜 Φ c δ where
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.aux_sym_7508 x y E) ∧ ∀ φ, Lift a φ → AuxNs3026 a φ (Φ a φ)
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ h_step_55628 u₀, v.auxDef_8896 σ ∨ v.AuxNs3849 σ → (∀ x, (σ' x : ℂ) = σ x) → C.AuxNs1714 σ y₀ h_step_55628 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.aux_sym_7508 x y E → C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) (u₀ M) → ∃ E', b.aux_sym_7508 ((σ'.comp x).comp ι.toRingHom) y' E'
  ring_hom_fld_3 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, AuxStruct9 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ aux_sym_7508 e g, AuxNs1361 a ι aux_sym_7508 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', AuxStruct9 b i' f' → idealDef_9 a b ι aux_sym_7508 g i' f'
def aux_sym_2031 {p : ℕ} (v : aux_sym_360 p) : Prop := IsAdicComplete (Ideal.span {(p : v.V)}) v.V ∧ aux_sym_4776 v
def intermediateFieldPrimeComplexDef (S : aux_sym_10109) : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (DerivationMatrixDetStruct (S.C D) s K N₀)), s.L = H.L ∧ aux_sym_5566.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ AuxNs1678 (S.C D) s 𝒢 ∧
  ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ → ∀ v : aux_sym_360 p, (∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (aux_sym_2031 v → ∃ 𝒜 Φ, IntermediateFieldIdealRingHomStruct v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end aux_sym_6671.AuxNs6498
