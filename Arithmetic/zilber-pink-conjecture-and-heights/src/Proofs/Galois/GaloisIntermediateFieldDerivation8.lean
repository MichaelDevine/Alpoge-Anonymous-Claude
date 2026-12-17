import Proofs.Matrix.MatrixDetSubmodule46
import Proofs.Galois.GaloisNumberFieldMvpoly14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9728
open MvPolynomial
open W (aux_sym_1830)

abbrev aux_sym_924 : Subring ℂ := (integralClosure ℤ ℂ).toSubring
abbrev AuxNs7 : Subring ℂ := aux_sym_9078.F.aux_sym_4014.toSubring
section
variable {σ R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) (x : σ → R) (δ : σ → Derivation ℂ R R)
  (𝔇 : MvPolynomial σ ℂ) (d : ℕ)
def aux_sym_4731 (K : Subring ℂ) : MvPolynomial σ K →+* R := eval₂Hom ((algebraMap ℂ R).comp K.subtype) x
def aux_sym_8743 (K : Subring ℂ) (r : R) : Prop := (aux_sym_4731 x K).IsIntegralElem r
def aux_sym_3053 : List σ → R →ₗ[ℂ] R
  | [] => .id
  | i :: l => (δ i).toLinearMap ∘ₗ aux_sym_3053 l - ((l.length : R) * aeval x (pderiv i 𝔇)) • aux_sym_3053 l
structure aux_sym_3464 : Prop where
  dom : IsDomain R ∧ ∀ r, aux_sym_8743 x ⊤ r
  aux_sym_8744 : 1 ∈ V 0 ∧ (∀ i, x i ∈ V 1) ∧ ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k)
  ind : ∀ (s : Finset ℕ) (v : ℕ → R), (∀ k, v k ∈ V k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0
  aux_sym_1508 : ∀ i, (∀ k, ∀ r ∈ V k, δ i r ∈ V (k + d)) ∧ δ i (x i) = aeval x 𝔇 ∧ ∀ l ≠ i, δ i (x l) = 0
  aux_sym_4684 : 𝔇.IsHomogeneous (d + 1) ∧ aeval x 𝔇 ≠ 0 ∧ ∀ μ, 𝔇.coeff μ ∈ aux_sym_924
def aux_sym_9784 (T : Set R) (n : ℕ) : Prop := ∀ f : Fin (n + 1) → R, (∀ i, f i ∈ T) →
  ∃ P : Fin (n + 1) → MvPolynomial σ ℂ, P ≠ 0 ∧ ∑ i, aeval x (P i) * f i = 0
def AuxNs2883 (Δ ν : ℕ) : Prop := aux_sym_9784 x Set.univ ν ∧ ∃ R₀ : Subalgebra ℂ R, (∀ i, x i ∈ R₀) ∧ aux_sym_9784 x R₀ Δ ∧ ∀ k, ∀ r ∈ V k,
  ∃ m : Multiset R, r ∈ m ∧ ∀ j, (m.map fun a => Polynomial.X - Polynomial.C a).prod.coeff j ∈ R₀
variable [Fintype σ]
def aux_sym_6599 (B : ℝ) (k : ℕ) (r : R) : Prop := ∀ (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ), (∀ c, χ (algebraMap ℂ R c) = τ c) →
  ‖χ r‖ ≤ Real.exp B * ‖χ ∘ x‖ ^ k
variable [DecidableEq σ]
def aux_decl_347 (l : List σ) : ℕ := ∏ i, (l.count i).factorial
def aux_decl_385 (n : ℕ) (l : List σ) (r : R) : R := ((n : ℂ) ^ (2 * l.length) / aux_decl_347 l) • aux_sym_3053 x δ 𝔇 l r
def AuxNs1704 (n : ℕ) (P B : ℝ) (k : ℕ) (F : R) : Prop := F ∈ V k ∧ ∀ l, aux_sym_8743 x aux_sym_924 (aux_decl_385 x δ 𝔇 n l F) ∧
  aux_sym_6599 x (B + l.length * P) (k + l.length * d) (aux_decl_385 x δ 𝔇 n l F)
variable {m : ℕ} (φ : Fin m → R) (κ : Fin m → ℕ)
def aux_sym_1281 (k : ℕ) : Set R := {g | ∃ (a : Fin m) (μ : σ →₀ ℕ), μ.degree + κ a = k ∧ g = aeval x (monomial μ (1 : ℂ)) * φ a}
def aux_sym_9917 (K : Set ℂ) (k : ℕ) (r : R) : Prop := r ∈ AddSubmonoid.closure {u | ∃ c ∈ K, ∃ g ∈ aux_sym_1281 x φ κ k, u = c • g}
structure aux_sym_7179 {A : Type} (ev : A → ℂ → R →ₐ[ℂ] ℂ) (O : A → ℕ → Ideal R) : Prop where
  hom : ∀ y t k, ∀ r ∈ V k, ev y t r = t ^ k * ev y 1 r
  ord : ∀ y, O y 0 = ⊤ ∧ ∀ j, ∀ r ∈ O y (j + 1), r ∈ O y j ∧ ev y 1 r = 0
  aux_sym_1508 : ∀ y j k, ∀ r ∈ V k, (r ∈ O y (j + 1) → ∀ i, δ i r ∈ O y j) ∧
    (ev y 1 (aeval x 𝔇) ≠ 0 → ev y 1 r = 0 → (∀ i, δ i r ∈ O y j) → r ∈ O y (j + 1))
structure AuxNs231 (n : ℕ) (P C : ℝ) (K : IntermediateField ℚ ℂ) : Prop where
  pos : 0 < n ∧ FiniteDimensional ℚ K ∧ ∀ a, aux_sym_8743 x aux_sym_924 (φ a)
  gen : ∀ k, (∀ r ∈ V k, aux_sym_8743 x AuxNs7 r → aux_sym_9917 x φ κ Set.univ k r) ∧ ∀ g ∈ aux_sym_1281 x φ κ k, AuxNs1704 V x δ 𝔇 d n P (C + k * P) k g ∧
    ∀ l, aux_sym_9917 x φ κ K (k + l.length * d) (aux_sym_3053 x δ 𝔇 l g)
end
def auxDef_4789 (P : ∀ (_ e : ℕ) {R : Type} [CommRing R] [Algebra ℂ R], (ℕ → Submodule ℂ R) → (Fin (e + 1) → R) →
    (Fin (e + 1) → Derivation ℂ R R) → MvPolynomial (Fin (e + 1)) ℂ → ℕ → Prop) : Prop :=
  ∀ e, ∃ c, ∀ (R : Type) [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) x δ 𝔇 d, aux_sym_3464 V x δ 𝔇 d → P c e V x δ 𝔇 d

def auxDef_10206 : Prop := auxDef_4789 fun _ _ R _ _ V x δ 𝔇 d => AlgebraicIndependent ℂ x ∧ (∀ l l', l.Perm l' → aux_sym_3053 x δ 𝔇 l = aux_sym_3053 x δ 𝔇 l') ∧
  (∀ k l, ∀ r ∈ V k, aux_sym_3053 x δ 𝔇 l r ∈ V (k + l.length * d)) ∧ ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O, aux_sym_7179 V x δ 𝔇 ev O →
    ∀ y k j, ∀ r ∈ V k, (∀ l, r ∈ O y (j + l.length) → aux_sym_3053 x δ 𝔇 l r ∈ O y j) ∧
      (ev y 1 (aeval x 𝔇) ≠ 0 → (∀ l, l.length < j → ev y 1 (aux_sym_3053 x δ 𝔇 l r) = 0) → r ∈ O y j)
def algHomComplexDef_11 : Prop := auxDef_4789 fun _ _ R _ _ V x _ _ _ => (∀ B k r, aux_sym_8743 x aux_sym_924 r → aux_sym_6599 x B k r → ∀ (A : Type) (X : Set A) a b,
    (∀ y ∈ X, ∃ χ : R →ₐ[ℂ] ℂ, χ r = a y ∧ χ ∘ x = b y) → W.AuxNs188 X B k a b) ∧ ∀ k, ∀ r ∈ V k, aux_sym_8743 x AuxNs7 r → ∃ C, aux_sym_6599 x C k r
def auxDef_5734 : Prop := auxDef_4789 fun _ _ R _ _ V x δ _ _ => ∀ ν, aux_sym_9784 x Set.univ ν → (∀ i r, aux_sym_8743 x AuxNs7 r → aux_sym_8743 x AuxNs7 (δ i r)) ∧
  ∃ (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), (∀ a, φ a ∈ V (κ a) ∧ aux_sym_8743 x aux_sym_924 (φ a)) ∧ ∀ k, ∀ r ∈ V k, aux_sym_8743 x AuxNs7 r → aux_sym_9917 x φ κ AuxNs7 k r
def auxDef_7544 : Prop := auxDef_4789 fun c _ R _ _ _ x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ (Y C₀ : ℝ), (∀ a, aux_sym_6599 x C₀ (κ a) (φ a) ∧
    ∀ i, aux_sym_9917 x φ κ AuxNs7 (κ a + d) (δ i (φ a))) → (∀ μ, aux_sym_1830 Y (𝔇.coeff μ)) → (d + 2 : ℝ) ≤ Y →
  ∃ (C : ℝ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K ∧ ∀ k, ∀ g ∈ aux_sym_1281 x φ κ k, ∀ l,
    aux_sym_9917 x φ κ K (k + l.length * d) (aux_sym_3053 x δ 𝔇 l g) ∧ aux_sym_6599 x (C + (k + l.length) * Y ^ c) (k + l.length * d) (aux_decl_385 x δ 𝔇 1 l g)
def galoisFinrankAlgHomDef : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (A : ValuationSubring F) (π : A) (T : ℕ → E →+ E), ¬ IsUnit π → (∀ a : A, a ≠ 0 → ∃ k, a ∣ π ^ k) → π ≠ 0 →
  T 0 = AddMonoidHom.id E → (∀ m f g, T m (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, T p.1 f * T p.2 g) →
  (∀ m (a : A), IsIntegral A (T m (algebraMap F E a))) → ∀ m f, IsIntegral A f →
    IsIntegral A ((Module.finrank F E * algebraMap F E π ^ 3) ^ (2 * m) * T m f)
def ringHomAlgHomDef_69 : Prop := ∀ (σ F E : Type) [Fintype σ] [DecidableEq σ] [Field F] [Field E] [Algebra (MvPolynomial σ AuxNs7) F]
  [IsFractionRing (MvPolynomial σ AuxNs7) F] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (j : MvPolynomial σ AuxNs7 →+* E)
  (i₀ : aux_sym_924 →+* AuxNs7) (D : σ → Derivation ℤ E E), (∀ p, j p = algebraMap F E (algebraMap _ F p)) → (∀ a, (i₀ a : ℂ) = a) →
  (∀ i p, D i (j p) = j (pderiv i p)) → ∀ (f y : E) (l : List σ) p, (j.comp (map i₀)).IsIntegralElem f →
  aux_decl_347 l * y = j (map i₀ p) * Module.finrank F E ^ (2 * l.length) * l.foldr (D ·) f → j.IsIntegralElem y →
    (j.comp (map i₀)).IsIntegralElem y
def auxDef_13764 : Prop := galoisFinrankAlgHomDef → ringHomAlgHomDef_69
def auxDef_1553 : Prop := auxDef_4789 fun _ _ R _ _ V x δ 𝔇 _ => ∀ Δ ν (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), AuxNs2883 V x Δ ν →
  (∀ a, φ a ∈ V (κ a) ∧ aux_sym_8743 x aux_sym_924 (φ a)) → ∃ n, 0 < n ∧ n ≤ ν ^ Δ ∧ ∀ k, ∀ g ∈ aux_sym_1281 x φ κ k, ∀ l, aux_sym_8743 x aux_sym_924 (aux_decl_385 x δ 𝔇 n l g)
def auxDef_5324 : Prop := auxDef_10206 → auxDef_5734 → ringHomAlgHomDef_69 → auxDef_1553
def logCoeffDef_2 : Prop := auxDef_4789 fun c _ R _ _ V x δ 𝔇 d => ∀ (Δ ν : ℕ) (Y : ℝ), AuxNs2883 V x Δ ν → (∀ μ, aux_sym_1830 Y (𝔇.coeff μ)) →
  d + 2 + Δ + Real.log ν ≤ Y → ∃ (m : ℕ) (φ : Fin m → R), ∃ κ n C K, AuxNs231 V x δ 𝔇 d φ κ n (Y ^ c) C K
def auxDef_6164 : Prop := algHomComplexDef_11 → auxDef_5734 → auxDef_7544 → auxDef_1553 → logCoeffDef_2
def auxDef_2501 : Prop := auxDef_4789 fun _ _ R _ _ V x δ 𝔇 d => ∀ (𝔭 : Ideal R) (J : Finset _) (h : ℕ → ℕ), Monotone h →
  (∀ k, ∀ g ∈ V k, g ∈ 𝔭 → (∀ i ∈ J, δ i g ∈ 𝔭) → ∀ i, δ i g ∈ 𝔭) →
  (∀ k (f : Fin (h k + 1) → R), (∀ i, f i ∈ V k) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∑ i, a i • f i ∈ 𝔭) → ∀ k j,
    ∃ Λ : R →ₗ[ℂ] Fin (j ^ J.card * h (k + j * d)) → ℂ, ∀ r ∈ V k, Λ r = 0 → ∀ l, l.length < j → aux_sym_3053 x δ 𝔇 l r ∈ 𝔭
def auxDef_11804 : Prop := auxDef_4789 fun _ _ R _ _ V x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ n P C K (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O
  (Ξ : Finset A) (η : ℝ) (N : ℕ), AuxNs231 V x δ 𝔇 d φ κ n P C K → aux_sym_7179 V x δ 𝔇 ev O → 0 ≤ P → 0 ≤ η →
  (∀ b ∈ Ξ, ev b 1 (aeval x 𝔇) ≠ 0 ∧ W.AuxNs173 η (ev b 1 ∘ x)) → ∃ C' : ℝ, ∀ (k j q ρ : ℕ) (Λ : R →ₗ[ℂ] Fin ρ → ℂ)
    (E : Fin N → Submodule ℂ R), 0 < q → V k ≤ Submodule.span ℂ {r ∈ V k | aux_sym_8743 x AuxNs7 r} →
    (∀ r ∈ V k, Λ r = 0 → ∀ b ∈ Ξ, r ∈ O b j) → (∀ t, ∃ f : Fin ((q + 1) * ρ + 1) → R, (∀ i, f i ∈ V k) ∧
      ∀ a : _ → ℂ, ∑ i, a i • f i ∈ E t → a = 0) →
    ∃ F, AuxNs1704 V x δ 𝔇 d n P (C' + k * (P + 1) + (k + j) * (P + (d + 1) * η) / q) k F ∧ (∀ b ∈ Ξ, F ∈ O b j) ∧ ∀ t, F ∉ E t
def auxDef_13579 : Prop := E.auxDef_13782 → auxDef_10206 → auxDef_11804
def auxDef_3595 : Prop := auxDef_4789 fun _ _ R _ _ V x δ 𝔇 d => ∀ N, ∃ C : ℝ, ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) n P B k F j,
  aux_sym_7179 V x δ 𝔇 ev O → T.card ≤ N → 0 < n → 0 ≤ P → AuxNs1704 V x δ 𝔇 d n P B k F → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∉ O b j) →
  ∃ G ∈ V (k + j * d), aux_sym_8743 x aux_sym_924 G ∧ aux_sym_6599 x (C + B + j * P) (k + j * d) G ∧ (∀ b ∈ T, ev b 1 G ≠ 0) ∧
    ∀ y i, F ∈ O y (i + j) → G ∈ O y i
def mvpolyRingHomComplexDef_8 : Prop := ∀ (σ : Type) [Fintype σ] (S : Finset (σ → ℂ)) (Φ : MvPolynomial σ ℂ) (m r : ℕ), Φ ≠ 0 →
  (∀ a ∈ S, Φ ∈ RingHom.ker (eval a) ^ m) → Fintype.card σ * Φ.totalDegree < (r + 1) * m →
  ∃ Ψ : MvPolynomial σ ℂ, Ψ ≠ 0 ∧ Ψ.totalDegree ≤ r ∧ ∀ a ∈ S, eval a Ψ = 0
def mvpolyAlgHomComplexDef_11 : Prop := auxDef_4789 fun _ e R _ _ V x δ 𝔇 _ => ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) ν k, ∀ F ∈ V k,
  aux_sym_7179 V x δ 𝔇 ev O → aux_sym_9784 x Set.univ ν → 0 < k → F ≠ 0 → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∈ O b k) →
  ∃ j ≤ (e + 1) * ν, ∃ Ψ : MvPolynomial _ ℂ, Ψ ≠ 0 ∧ Ψ.IsHomogeneous j ∧ ∀ b ∈ T, ev b 1 (aeval x Ψ) = 0
def auxDef_5730 : Prop := auxDef_10206 → mvpolyRingHomComplexDef_8 → mvpolyAlgHomComplexDef_11

end aux_sym_6671.aux_sym_9728
