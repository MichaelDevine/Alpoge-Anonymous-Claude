import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs9
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2521
open Matrix Complex AuxStruct54
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 Eqv AuxNs34 aux_sym_225 AuxNs57 auxDef_2239 aux_sym_3308 AuxNs4060)

variable {D : AuxStruct54} (C : D.AuxNs171) {p n : ℕ} (v : AuxNs5604 p)
def aux_sym_8606 (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = aux_sym_225 C v y ^ T.card) ∧
  ∀ i j (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (C.θ 3 y i / C.θ 3 y j - q) < ε
structure aux_sym_6097 (r₀ : ℕ) (y : aux_sym_3583 D.n ℝ) (γ : ℕ → aux_sym_5046 D.n ℤ) (c E e : ℕ) (x : aux_sym_3583 D.n ℝ) (w : ℕ → aux_sym_5527 D.n) (𝔱 : aux_sym_5898 D.n)
    (δ₀ δ : aux_sym_5046 D.n ℚ) : Prop where
  tor : D.aux_sym_7570 𝔱 x ∧ (∀ b, b ∈ 𝔱 ↔ ∀ a ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, aux_sym_10647 N δ₀
  sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
  aux_sym_6375 : ∀ M, AuxNs34 p M → w M ∈ D.aux_sym_5807 3 ∧ ∀ M', AuxNs34 p M' → M ∣ M' → aux_sym_2711 M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, aux_sym_10647 N δ) ∧ aux_sym_10647 (p ^ E) (δ ^ e) ∧
    IsIntegral ℤ ((p : ℚ) ^ c • δ) ∧ ∀ M, AuxNs34 p M → Eqv p M (aux_sym_3395 (w M).1 * δ ^ e) (aux_sym_3395 (γ M ^ (c * e) * (w M).1))
  one : ∀ j : ℕ, ∃ (d : ℕ) (A : aux_sym_5046 D.n ℤ), d.Coprime (3 * r₀) ∧ let M := (3 * r₀) ^ (j + 1)
    (d : ℚ) • (aux_sym_3395 (w M).1 * δ - aux_sym_3395 (γ M ^ c * (w M).1)) = (M : ℚ) • aux_sym_3395 A
  step : ∀ M, AuxNs34 p M → AuxNs57 C v E M y (aux_sym_47 (w M) x) ∧ AuxNs57 C v E M (aux_sym_47 (w M) x) y
  fix : ∀ M, AuxNs34 p M → ∀ a, aux_sym_7755 a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
section
variable (D : AuxStruct54) (r₀ : ℕ) [Fact r₀.Prime]
def aux_sym_9732 (h : aux_sym_3583 D.n ℚ_[r₀]) : Prop :=
  ∃ s : Finset ℤ, Polynomial.aeval (ad D.L ℚ_[r₀] h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def aux_sym_6058 (U₀ : aux_sym_5898 D.n) : Prop := ∀ a : aux_sym_3583 D.n ℚ_[r₀], (minpoly ℚ_[r₀] (ad D.L ℚ_[r₀] a)).Separable →
  (∀ x ∈ U₀, ad D.L ℚ_[r₀] a *ᵥ (fun i => (x i : ℚ_[r₀])) ∈
    Submodule.span ℚ_[r₀] ((fun (x : aux_sym_3583 D.n ℚ) i => (x i : ℚ_[r₀])) '' (U₀ : Set (aux_sym_3583 D.n ℚ)))) →
  ∃ h h', aux_sym_9732 D r₀ h ∧ aux_sym_9732 D r₀ h' ∧ ad D.L ℚ_[r₀] h *ᵥ a = 0 ∧
    (∀ b b', ad D.L ℚ_[r₀] h *ᵥ b = 0 → ad D.L ℚ_[r₀] h *ᵥ b' = 0 → ad D.L ℚ_[r₀] b *ᵥ b' = 0) ∧
    ∀ b, ad D.L ℚ_[r₀] a *ᵥ b = 0 ↔ ad D.L ℚ_[r₀] h' *ᵥ b = 0
def aux_sym_10453 (y : aux_sym_3583 D.n ℝ) : Prop := ∃ U₀, D.aux_sym_7570 U₀ y ∧ aux_sym_6058 D r₀ U₀
end
def primeDef_121 : Prop := ∀ D U₀, Top.AuxNs3660 D U₀ → ∃ (r₀ : ℕ) (_ : Fact r₀.Prime), 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ aux_sym_4713 U₀ → aux_sym_10453 D r₀ y
def aux_sym_8954 (r₀ : ℕ) (γ : ℕ → aux_sym_5046 D.n ℤ) (t : aux_sym_3583 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : aux_sym_3583 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ a - a) i ∧
    (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ b - b) i) → ∀ i, (r₀ : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def auxDef_11578 (S : aux_sym_10109) : Prop := ∀ (D : AuxStruct54) σ y u U, (S.C D).AuxNs1714 σ y y u → D.aux_sym_7570 U y → AuxNs339 u U U
def auxDef_591 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : AuxNs5604 p) y γ, aux_sym_10453 D r₀ y → aux_sym_2711 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → aux_sym_8606 (S.C D) v y → (S.C D).AuxNs1714 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ auxDef_2239 p (p ^ c') γ w δ
def auxDef_12506 (S : aux_sym_10109) : Prop := aux_sym_3416 → ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : aux_sym_3583 D.n ℤ) (B : ℕ), aux_sym_10453 D r₀ y → (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → D.aux_sym_7570 U y → D.AuxNs313 U B →
  (∀ i, |t i| ≤ B) → aux_sym_7755 t ∈ U → (∀ a ∈ U, ad D.L ℚ (aux_sym_7755 t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : AuxNs5604 p) γ, ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).AuxNs1714 v.σ y y γ → aux_sym_2711 r₀ (γ r₀) 1 → aux_sym_8954 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        aux_sym_7836.Sub p E U t y x γ w 𝔱
def mvpolySubmoduleComplexDef_9 (S : aux_sym_10109) : Prop := ∀ D y k, (S.C D).AuxStruct101 k y → ∀ l (v : AuxNs5604 l), ∃ (s : ℕ) (Z : Fin s → aux_sym_3583 D.n ℂ) (g : aux_sym_5046 D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 (D.aux_decl_364 y) : Set (aux_sym_3583 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : aux_sym_5046 D.n ℚ) (Q : MvPolynomial (Fin D.n × Fin D.n) ℂ),
    (∀ a, A *ᵥ a ∈ Submodule.span ℚ {b | ∃ x ∈ D.aux_decl_364 y, ∃ x' ∈ D.aux_decl_364 y, b = ad D.L ℚ x *ᵥ x'}) →
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).AuxNs1714 σ y y u → Filter.Tendsto (fun j => v.ν (MvPolynomial.eval
      (fun i => ((aux_sym_3395 (u (l ^ j)) * A) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (fun i =>
      (g * (1 + (z - 1) • D.aux_sym_68 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * A.map (Rat.cast : ℚ → ℂ)) i.1 i.2) Q = 0

variable {l : ℕ} (H : AuxNs4060 n l) (Ψ : Set (Fin l → ℤ)) {R : Type} [CommRing R]
def aux_sym_2706 (A : Subring R) : Submonoid (aux_sym_5046 n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧
  u⁻¹.1 ∈ A ∧ g = H.aux_sym_9569 lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def AuxNs6111 (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : aux_sym_5046 n R) : Prop :=
  ∃ k ∈ aux_sym_2706 H Ψ A, ∃ k' ∈ aux_sym_2706 H Ψ A, b = k * H.aux_sym_9569 μ ϖ * k'
def auxDef_8242 (A : Subring R) (ϖ : Rˣ) (lam : Fin l → ℤ) (k : aux_sym_5046 n R) : Prop :=
  k ∈ aux_sym_2706 H Ψ A ∧ H.aux_sym_9569 (-lam) ϖ * k * H.aux_sym_9569 lam ϖ ∈ aux_sym_2706 H Ψ A
def Loc (Q : ∀ {n l : ℕ} (_ : AuxNs4060 n l) (_ : Set (Fin l → ℤ)) (_ : ℕ) (F : Type) [Field F], ValuationSubring F → Fˣ → Prop) :
    Prop := ∀ n l (H : AuxNs4060 n l) (Ψ : AddSubgroup (Fin l → ℤ)),
  (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨ H.wt i = 0) → (aux_sym_9261 H.L ℚ).det ≠ 0 →
  (∀ f : Fin n → ℤ, (∀ i j k, H.L.c i k j ≠ 0 → f k = f i + f j) → ∃ lam, ∀ i, f i = H.wt i ⬝ᵥ lam) →
  ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
    IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
    Q H Ψ c F O ϖ
def auxDef_3104 : Prop := Loc fun H Ψ _ _ _ O ϖ => ∀ μ lam b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AuxNs6111 H Ψ O.toSubring μ ϖ b →
  AuxNs6111 H Ψ O.toSubring μ ϖ (H.aux_sym_9569 (-lam) ϖ * b * H.aux_sym_9569 lam ϖ) → ∃ μ' k₀ k k',
    (∃ w ∈ aux_sym_2706 H Ψ O.toSubring, ∀ u, w * H.aux_sym_9569 μ u = H.aux_sym_9569 μ' u * w) ∧ auxDef_8242 H Ψ O.toSubring ϖ lam k₀ ∧
    auxDef_8242 H Ψ O.toSubring ϖ (lam + μ') k ∧ auxDef_8242 H Ψ O.toSubring ϖ lam k' ∧ b = k₀ * k * H.aux_sym_9569 μ' ϖ * k'
def polyRingHomEvalDef_5 : Prop := Loc fun H Ψ c F _ O ϖ => ∀ lam k, auxDef_8242 H Ψ O.toSubring ϖ lam k → ∃ B : aux_sym_5046 _ (Polynomial F),
  (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ (B.map (Polynomial.eval 1)).IsDiag ∧
    auxDef_8242 H Ψ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) lam B
def detTraceSubgroupDef : Prop := ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ G : Subgroup (GL (Fin 2) (ZMod p)),
  (∀ g : GL (Fin 2) (ZMod p), g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : ZMod p, (h.1 - a • (1 : aux_sym_5046 2 (ZMod p))).det ≠ 0) → G = ⊤

end aux_sym_6671.AuxNs2521
