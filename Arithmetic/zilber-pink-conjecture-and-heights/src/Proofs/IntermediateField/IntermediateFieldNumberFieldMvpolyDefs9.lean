import Proofs.Scheme.SchemeIntermediateFieldNumberField5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7836
open Matrix Complex AuxStruct54

structure AuxNs5604 (p : ℕ) where
  ν : AbsoluteValue ℂ ℝ
  σ : ℂ ≃+* ℂ
  aux_sym_2268 : IsNonarchimedean ν
  hp : p.Prime ∧ ν p = (p : ℝ)⁻¹
  fr : ∀ a, ν (σ a) = ν a ∧ (ν a ≤ 1 → ν (σ a - a ^ p) < 1)
variable {D : AuxStruct54} (C : D.AuxNs171) {p n : ℕ} (v : AuxNs5604 p)
def aux_sym_4062 (α : aux_sym_5046 n ℚ) : aux_sym_5046 n ℝ := α.map Rat.cast
def aux_sym_3395 (A : aux_sym_5046 n ℤ) : aux_sym_5046 n ℚ := A.map Int.cast
def aux_sym_10647 (N : ℕ) (α : aux_sym_5046 n ℚ) : Prop := 0 < N ∧ α.det ≠ 0 ∧ ∃ A B, aux_sym_3395 A = (N : ℚ) • α ∧ aux_sym_3395 B = (N : ℚ) • α⁻¹
def Eqv (p M : ℕ) (α β : aux_sym_5046 n ℚ) : Prop := ∃ (j : ℕ) (A : aux_sym_5046 n ℤ), (p : ℚ) ^ j • (α - β) = (M : ℚ) • aux_sym_3395 A
def AuxNs34 (p M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M.Coprime p
def aux_sym_225 (y : aux_sym_3583 D.n ℝ) : ℝ := ⨆ i, v.ν (C.θ 3 y i)
def aux_sym_8606 (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = aux_sym_225 C v y ^ T.card) ∧
  ∀ τ : ℂ ≃+* ℂ, (∀ a, v.ν (τ a) = v.ν a) → ∀ i j, τ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j
def AuxNs781 (M κ : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := f ∈ D.aux_sym_4913 ∧ (∀ y ∈ D.X, v.ν (f y) ≤ aux_sym_225 C v y ^ κ) ∧
  ∀ γ ∈ D.aux_sym_5807 M, ∀ y ∈ D.X, ∀ s : ℂ, C.θ 3 (aux_sym_47 γ y) = s • C.θ 3 y → f (aux_sym_47 γ y) = s ^ κ * f y
def aux_sym_83 (D : AuxStruct54) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) (m : ℕ) : Prop :=
  Asymptotics.IsBigO (nhdsWithin y D.X) f fun x => ‖x - y‖ ^ m
def AuxNs57 (E M : ℕ) (y₀ y₁ : aux_sym_3583 D.n ℝ) : Prop := ∀ κ m f, AuxNs781 C v M κ f → aux_sym_83 D f y₀ m → ∃ (α : aux_sym_5046 D.n ℚ) (j : ℕ),
  D.Hom D α ∧ p ^ j ≤ E ∧ aux_sym_10647 (p ^ j) α ∧ Eqv p M α 1 ∧
    v.ν (f (aux_sym_4062 α *ᵥ y₁)) ≤ aux_sym_225 C v (aux_sym_4062 α *ᵥ y₁) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E)
structure aux_sym_6097 (y : aux_sym_3583 D.n ℝ) (γ : ℕ → aux_sym_5046 D.n ℤ) (c E e : ℕ) (x : aux_sym_3583 D.n ℝ) (w : ℕ → aux_sym_5527 D.n) (𝔱 : aux_sym_5898 D.n)
    (δ₀ δ : aux_sym_5046 D.n ℚ) : Prop where
  tor : D.aux_sym_7570 𝔱 x ∧ (∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, aux_sym_10647 N δ₀
  aux_sym_6375 : ∀ M, AuxNs34 p M → w M ∈ D.aux_sym_5807 3 ∧ ∀ M', AuxNs34 p M' → M ∣ M' → aux_sym_2711 M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, aux_sym_10647 N δ) ∧ aux_sym_10647 (p ^ E) (δ ^ e) ∧
    ∀ M, AuxNs34 p M → Eqv p M (aux_sym_3395 (w M).1 * δ ^ e) (aux_sym_3395 (γ M ^ (c * e) * (w M).1))
  step : ∀ M, AuxNs34 p M → AuxNs57 C v E M y (aux_sym_47 (w M) x) ∧ AuxNs57 C v E M (aux_sym_47 (w M) x) y
  fix : ∀ M, AuxNs34 p M → ∀ a, aux_sym_7755 a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
def Sub (p E : ℕ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (y x : aux_sym_3583 D.n ℝ) (γ : ℕ → aux_sym_5046 D.n ℤ) (w : ℕ → aux_sym_5527 D.n) (𝔱 : aux_sym_5898 D.n) : Prop :=
  x ∈ D.aux_sym_179 U y ∧ 𝔱 ≤ U ∧ (∀ M, AuxNs34 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, aux_sym_3395 (w M).1 *ᵥ a ∈ U) ∧
  ∀ (N : ℕ) (g : aux_sym_5046 D.n ℚ), AuxNs34 p N → D.Hom D g → g *ᵥ aux_sym_7755 t = aux_sym_7755 t → aux_sym_10647 N g → (∃ A, aux_sym_3395 (γ (N ^ 2)) * g = g * aux_sym_3395 A) →
    Set.encard {Λ : Set (aux_sym_5046 D.n ℚ) | ∃ (s : aux_sym_5046 D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ aux_sym_10647 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * aux_sym_3395 (w (N ^ 2))⁻¹.1 * g * aux_sym_3395 A}} ≤ E
def aux_sym_8954 (γ : ℕ → aux_sym_5046 D.n ℤ) (t : aux_sym_3583 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : aux_sym_3583 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ a - a) i ∧ (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ b - b) i) →
    ∀ i, (3 : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def auxDef_2239 (p E : ℕ) (γ : ℕ → aux_sym_5046 D.n ℤ) (w : ℕ → aux_sym_5527 D.n) (δ : aux_sym_5046 D.n ℚ) : Prop :=
  (aux_sym_3416 → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, aux_sym_10647 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧
  ∀ (N : ℕ) (g : aux_sym_5046 D.n ℚ), AuxNs34 p N → D.Hom D g → aux_sym_10647 N g → (∃ A, aux_sym_3395 (γ (N ^ 2)) * g = g * aux_sym_3395 A) →
    Set.encard {Λ : Set (aux_sym_5046 D.n ℚ) | ∃ s ∈ Algebra.adjoin ℚ {δ}, ∃ d : ℕ, D.Hom D s ∧ d.Coprime N ∧ aux_sym_10647 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * aux_sym_3395 (w (N ^ 2))⁻¹.1 * g * aux_sym_3395 A}} ≤ E
def aux_sym_3308 (c p : ℕ) : ℕ := c * p ^ c * ∏ i ∈ Finset.Icc 1 c, (p ^ i - 1) ^ c
def auxDef_591 (P : AuxStruct54 → Prop) (S : aux_sym_10109) : Prop := ∀ D, P D → ∃ (c : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : AuxNs5604 p) y γ, c < p → v.σ ζ = ζ → aux_sym_8606 (S.C D) v y → (S.C D).AuxNs1714 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ auxDef_2239 p (p ^ c) γ w δ
def auxDef_12506 (P : AuxStruct54 → Prop) (S : aux_sym_10109) : Prop := aux_sym_3416 → ∀ D, P D → ∃ c : ℕ, 0 < c ∧ ∀ y k η U (t : aux_sym_3583 D.n ℤ) (B : ℕ), (S.C D).AuxStruct101 k y →
  (S.C D).AuxNs211 k y η → D.aux_sym_7570 U y → D.AuxNs313 U B → (∀ i, |t i| ≤ B) → aux_sym_7755 t ∈ U → (∀ a ∈ U, ad D.L ℚ (aux_sym_7755 t) *ᵥ a = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c ∧ Module.finrank ℚ k₁ ≤ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : AuxNs5604 p) γ, ¬ p ∣ r → (∀ a ∈ k ⊔ k₁, v.σ a = a) → (S.C D).AuxNs1714 v.σ y y γ → aux_sym_8954 γ t →
      ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ (E : ℝ) ≤ (X + p) ^ c ∧ Sub p E U t y x γ w 𝔱
def mvpolySubmoduleComplexDef_9 (S : aux_sym_10109) : Prop := ∀ D y k, (S.C D).AuxStruct101 k y → ∀ l (v : AuxNs5604 l), ∃ (s : ℕ) (Z : Fin s → aux_sym_3583 D.n ℂ) (g : aux_sym_5046 D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 (D.aux_decl_364 y) : Set (aux_sym_3583 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ,
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).AuxNs1714 σ y y u → Filter.Tendsto
      (fun j => v.ν (MvPolynomial.eval (fun i => (u (l ^ j) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval
      (fun i => (g * (1 + (z - 1) • D.aux_sym_68 y + (z⁻¹ - 1) • D.pm y) * g⁻¹) i.1 i.2) Q = 0

structure AuxNs4060 (n l : ℕ) where
  L : MatrixSumStruct n
  wt : Fin n → Fin l → ℤ
  aux_sym_8744 : ∀ i j k, L.c i k j ≠ 0 → wt k = wt i + wt j
  one : ∀ i j, wt i = wt j → wt i ≠ 0 → i = j
  aux_sym_5874 : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)}
variable {l : ℕ} (H : AuxNs4060 n l) {R : Type} [CommRing R]
def AuxNs4060.aux_sym_9569 (lam : Fin l → ℤ) (ϖ : Rˣ) : aux_sym_5046 n R := diagonal fun i => ((ϖ ^ (H.wt i ⬝ᵥ lam) : Rˣ) : R)
def AuxNs4060.K (A : Subring R) : Submonoid (aux_sym_5046 n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧
  g = H.aux_sym_9569 lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def AuxNs4060.AuxNs6111 (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : aux_sym_5046 n R) : Prop :=
  ∃ k ∈ H.K A, ∃ k' ∈ H.K A, b = k * H.aux_sym_9569 μ ϖ * k'
def auxDef_3002 : Prop := ∀ n l (H : AuxNs4060 n l) (μ : Fin l → ℤ), (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨
    H.wt i = 0) → (aux_sym_9261 H.L ℚ).det ≠ 0 → ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
  IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
  ∀ lam b, H.AuxNs6111 O.toSubring μ ϖ b → H.AuxNs6111 O.toSubring μ ϖ (H.aux_sym_9569 (-lam) ϖ * b * H.aux_sym_9569 lam ϖ) →
    ∃ B : aux_sym_5046 n (Polynomial F), (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = b ∧
      (B.map (Polynomial.eval 1)).IsDiag ∧ let A := (Polynomial.mapRingHom O.subtype).range
      let π := Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ
      H.AuxNs6111 A μ π B ∧ H.AuxNs6111 A μ π (H.aux_sym_9569 (-lam) π * B * H.aux_sym_9569 lam π)

end aux_sym_6671.aux_sym_7836
