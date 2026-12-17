import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly155
import Proofs.Galois.GaloisDerivationMvpoly
import Proofs.MvPolynomial.MvpolyMatrixDet202
import Proofs.Galois.GaloisNumberFieldMvpoly14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E
open Matrix Complex NumberField Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 Eqv AuxNs34)
open W (aux_sym_816 aux_sym_8415 auxDef_194 AuxNs363 auxDef_1415 aux_sym_4529 AuxStruct121 AuxNs21 aux_sym_1830)
abbrev AuxStruct297 := IntermediateField ℚ ℂ

variable {D : AuxStruct54} (C : D.AuxNs171)
def AuxNs181 (k : AuxStruct297) (y : aux_sym_3583 D.n ℝ) (u : ℕ → aux_sym_5046 D.n ℤ) : Prop := ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) ∧ C.AuxNs1714 σ y y u
def AuxStruct65 (D : AuxStruct54) : Prop := ∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 a = 0) → a = 0
def aux_sym_7815 (D : AuxStruct54) : Prop := auxDef_194 D ∧ AuxNs363 D ∧ auxDef_1415 D
variable (S : aux_sym_10109)

def auxDef_3853 : Prop := ∀ D, Top.auxDef_13952 D → ∃ c : ℕ, ∀ y k η, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).AuxNs1714 σ y y u → aux_sym_2711 N (u N) 1
def auxDef_407 : Prop := ∀ D₁ : AuxStruct54, auxDef_194 D₁ → (¬ ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D₁.L D₁.y₀ g m)) →
  ∃ (D : AuxStruct54) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), Top.AuxNs3660 D (LinearMap.range ι.mulVecLin) ∧ aux_sym_7815 D ∧ aux_sym_8415 D₁ D ι 1 X
def finrankDef_56 : Prop := ∀ (D D' : AuxStruct54) α, D.Hom D' α → ∃ c : ℕ, ∀ y k η, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (S.C D').AuxStruct101 k' (aux_sym_816 α y) ∧
    (S.C D').AuxNs211 k' (aux_sym_816 α y) ((Module.finrank ℚ k + η + 2) ^ c)
def matrixDef_130 : Prop := ∀ (D : AuxStruct54) U y, Minimal (fun V => D.AuxNs458 V y ∧ V ≠ ⊥) U → ∃ (D₁ : AuxStruct54) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ),
  auxDef_194 D₁ ∧ Lie.AuxNs79 D.L D₁.L φ ∧ (∀ x, aux_sym_7755 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - Lie.aux_sym_833 φ *ᵥ D₁.y₀) * Lie.aux_sym_833 φ = 0 ∧
    ∀ k, (S.C D).AuxStruct101 k y → ∃ k', k ≤ k' ∧ (S.C D₁).AuxStruct101 k' D₁.y₀ ∧ ∀ σ u u₁, (∀ a ∈ k', σ a = a) → (S.C D).AuxNs1714 σ y y u →
      (S.C D₁).AuxNs1714 σ D₁.y₀ D₁.y₀ u₁ → ∀ N, 0 < N → aux_sym_2711 N (u N * φ) (φ * u₁ N)
def auxDef_6276 : Prop := ∀ D₀ : AuxStruct54, auxDef_194 D₀ → ∀ f, ∃ c : ℕ, ∀ (F : AuxStruct297) [NumberField F] [IsTotallyReal F] (j : aux_sym_5046 D₀.n ℚ → F),
  Module.finrank ℚ F ≤ f → j 1 = 1 → (∀ a ∈ W.auxDef_2239 D₀, ∀ b ∈ W.auxDef_2239 D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) →
  ∃ (D : AuxStruct54) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* aux_sym_5046 D.n ℚ), auxDef_194 D ∧ D.n ≤ c ∧ aux_sym_8415 D₀ D ι 1 X ∧
    X ≤ ((discr F).natAbs + 2) ^ c ∧ Set.range ω = W.auxDef_2239 D ∧ (∀ a ∈ W.auxDef_2239 D₀, ι * a = ω (j a) * ι) ∧
    Set.range aux_sym_7755 = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : aux_sym_3583 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ aux_sym_7755 x} : Set (aux_sym_3583 D.n ℚ))
def AuxNs163 (D : AuxStruct54) (M w : ℕ) {r : ℕ} (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (Δ : ℕ) : Prop :=
  (∀ y ∈ D.X, ∀ y' ∈ D.X, aux_sym_9078.aux_sym_5591 (z y) (z y') → ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y) ∧
  (∀ M' k f, 0 < M' → D.AuxStruct153 M' (w * k) f → ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ D.X, P.eval₂ (MvPolynomial.eval (z y)) (f y) = 0) ∧
  ∀ k m (f : Fin m → aux_sym_3583 D.n ℝ → ℂ), (∀ i, D.AuxStruct153 M k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
    m ≤ Δ * (k + 1) ^ aux_sym_3558 D.L D.y₀
def aux_sym_3252 : Prop := ∀ D₀, aux_sym_7815 D₀ → ∀ n, ∃ (c : ℕ) (r : AuxStruct54 → ℕ → ℕ)
  (z : ∀ D M, aux_sym_3583 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ AuxNs163 D M w (z D M) ((X + 2) ^ c) ∧ aux_sym_4529 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AuxStruct121 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', auxDef_194 D' → aux_sym_8415 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ aux_sym_1830 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, aux_sym_8415 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.aux_sym_8435 j ∧ AuxNs21 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aux_sym_816 α y)) (z D' M')

def matrixLinearMapSubgroupDef : Prop := ∀ (n l : ℕ) [Fact l.Prime], ∃ c : ℕ, ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
  (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
    (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0

section
variable {𝔤 𝔰 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔰] [LieAlgebra ℂ 𝔰] (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤)
def aux_decl_497 : Submodule ℂ 𝔤 := ⨅ y : 𝔰, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 (f y))
def aux_sym_5600 {r : ℕ} (e : Fin r → 𝔤) (𝓜 : Set 𝔤) : Set (Fin r → ℤ) := {μ | ∃ x ∈ 𝓜, ∀ i, ⁅x, e i⁆ = μ i • e i}
end
def auxDef_7525 : Prop := Lie.auxDef_2306 fun {𝔤 _ _ H _} b => Lie.auxDef_2306 fun {𝔰 _ _ H' _} b' => ∀ (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤) (𝓜 : Set 𝔤), f ≠ 0 →
  H'.map f ≤ H → (∀ x ∈ 𝓜, x ∈ H ∧ LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x ∧ x ∈ f.range.normalizer) →
  (∃ x ∈ 𝓜, x ∉ aux_decl_497 f) → ¬ Lie.Ab b'.A (aux_sym_5600 (fun i => f (b'.e i)) 𝓜) →
  b.A.IsSymm ∧ 4 ≤ Module.finrank ℂ H' ∧ H ≤ f.range.normalizer ∧
    (∀ y, (∀ x ∈ H', ⁅f x, y⁆ = 0) → y ∈ f.range.toSubmodule ⊔ aux_decl_497 f) ∧ ∃ μ ∈ 𝓜, ∃ ν ∈ H, Lie.aux_sym_35 ν = ⊤ ∧
      Module.finrank ℂ ↥(aux_decl_497 f ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) <
        Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) ∧
      ((μ ∈ f.range ∧ Lie.aux_sym_35 ((2 : ℂ)⁻¹ • ν) = f.range.toSubmodule ⊔ aux_decl_497 f) ∨
        (LinearMap.ker (LieAlgebra.ad ℂ 𝔤 ν) = f.range.toSubmodule ⊔ H.toSubmodule ∧ Module.finrank ℂ H ≤ 7))

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def aux_sym_7106 (ε : ℝ) (A B : aux_sym_5046 n ℚ_[l]) : Prop := ∀ i j, ‖(A - B) i j‖ < ε
def aux_sym_274 (α : aux_sym_5046 n ℚ) : aux_sym_5046 n ℚ_[l] := α.map Rat.cast
end
def aux_sym_3254 (D : AuxStruct54) (l M : ℕ) : Set (aux_sym_5046 D.n ℚ) := {α | D.Hom D α ∧ (∃ j, aux_sym_10647 (l ^ j) α) ∧ Eqv l M α 1}
def auxDef_2037 : Prop := ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime], ∀ Γ ≤ D.aux_sym_5807 3,
  (∀ x, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = aux_sym_3395 γ.1 - 1}) → ∃ ε > 0, ∀ g : aux_sym_5046 D.n ℚ_[l], Lie.AuxNs120 D.L g →
    aux_sym_7106 ε g 1 → ∀ ε' > 0, ∃ γ ∈ Γ, aux_sym_7106 ε' (aux_sym_274 (aux_sym_3395 γ.1)) g
def auxDef_8584 : Prop := ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : aux_sym_5046 D.n ℚ_[l]) (a : aux_sym_3583 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.AuxNs120 D.L s → (minpoly ℚ_[l] (ad D.L ℚ_[l] a)).Separable → (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ aux_sym_3254 D l M, ∃ (j : ℕ) (v v' : aux_sym_5046 D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, aux_sym_816 τ x = x) ∧ Lie.AuxNs120 D.L v ∧ Lie.AuxNs120 D.L v' ∧ aux_sym_7106 ε v 1 ∧ aux_sym_7106 ε v' 1 ∧ aux_sym_274 τ * v = v * s ^ j * v' ∧
        s * v' = v' * s
def auxDef_6171 : Prop := ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : aux_sym_3583 D.n ℚ_[l]), AuxStruct65 D → 0 < M → M.Coprime l →
  IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0, ∃ α ∈ aux_sym_3254 D l M, aux_sym_7106 ε (aux_sym_274 α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))

def subringDef_42 : Prop := aux_sym_5566.AuxNs366 fun {n _} H _ _ => ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) ϖ, aux_sym_5566.idealDef O ϖ →
  ∃ c : ℕ, ∀ Δ ≤ aux_sym_5566.G H ⊤ (⊤ : Subring K), (∀ g ∈ Δ, g⁻¹ ∈ Δ) → (∃ j : ℕ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ j * g a b ∈ O) →
    ∃ h ∈ aux_sym_5566.U H (⊤ : Subring K) Set.univ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ c * (h⁻¹ * g * h : aux_sym_5046 n K) a b ∈ O

def numberFieldFinrankLogDef_52 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y k η, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → ∃ (k₀ : AuxStruct297) (_ : NumberField k₀),
  k₀ ≤ k ∧ (S.C D).AuxStruct101 k₀ y ∧ (S.C D).AuxNs211 k₀ y (Module.finrank ℚ k * η) ∧
    Real.log |(discr k₀ : ℝ)| ≤ (Module.finrank ℚ k + η + 2) ^ c
def auxDef_2239 (D : AuxStruct54) (U : aux_sym_5898 D.n) (z : aux_sym_5046 D.n ℤ) : Prop := ∀ a, aux_sym_7755 a ∈ U → aux_sym_7755 (z *ᵥ a) ∈ U ∧
  ∀ b, aux_sym_7755 b ∈ U → z *ᵥ ad D.L ℤ a *ᵥ b = ad D.L ℤ a *ᵥ z *ᵥ b
def auxDef_1748 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y k η, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ p (v : AuxNs5604 p), ¬ p ∣ r → (∀ a ∈ k, v.σ a = a) → AuxNs2521.aux_sym_8606 (S.C D) v y
def auxDef_388 : Prop := ∀ D, aux_sym_7815 D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → aux_sym_10647 N δ → x ∈ D.X → (∀ y ∈ D.X, aux_sym_816 δ y = y ↔ y = x) →
  ∃ k, (S.C D).AuxStruct101 k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).AuxNs211 k x ((N + 2) ^ c)
def aux_sym_2561 (D : AuxStruct54) (U : aux_sym_5898 D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U ⊔ D.aux_sym_5619 U
def AuxNs2409 (D : AuxStruct54) (V : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (x : aux_sym_3583 D.n ℝ) : Prop :=
  aux_sym_7755 t ∈ V ∧ ∀ a ∈ V, ad D.L ℚ a *ᵥ aux_sym_7755 t = 0 → ad D.L ℝ x *ᵥ aux_sym_8218 a = 0
def auxDef_3293 : Prop := ∀ D, aux_sym_7815 D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → D.AuxNs458 U y →
  D.AuxNs313 U B → aux_sym_2561 D U → x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y → AuxNs2409 D (D.aux_sym_5619 U) t x → |t ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).AuxStruct101 k' x ∧ (S.C D).AuxNs211 k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).AuxNs1714 σ y y u → (S.C D).AuxNs1714 σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, aux_sym_7755 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def auxDef_3992 : Prop := ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : AuxNs5604 p) y γ, AuxNs2521.aux_sym_10453 D r₀ y → aux_sym_2711 r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  AuxNs2521.aux_sym_8606 (S.C D) v y → (S.C D).AuxNs1714 v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → aux_sym_5527 D.n) (δ η : aux_sym_5046 D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, aux_sym_816 η x = x) ∧ (∃ j, aux_sym_10647 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, AuxNs34 p M → w M ∈ D.aux_sym_5807 3 ∧ (∀ M', AuxNs34 p M' → M ∣ M' → aux_sym_2711 M (w M).1 (w M').1) ∧
      Eqv p M (aux_sym_3395 (w M).1 * δ) (aux_sym_3395 (γ M ^ e * (w M).1))
def AuxNs5436 (D : AuxStruct54) (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) : Prop := D.AuxNs458 U y ∧ U ≤ D.aux_decl_364 y ∧
  ∀ U' ≤ U, U' ≠ ⊥ → ∀ (g : ℕ) (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ) τ, ¬ Real D U' ρ y τ
def aux_sym_8642 : Prop := ∀ (D : AuxStruct54) y k U, (S.C D).AuxStruct101 k y → AuxNs5436 D U y → ∀ l (v : AuxNs5604 l) (e : aux_sym_5046 D.n ℂ) (Z : aux_sym_3583 D.n ℂ),
  e * e = e → (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) → (∀ z, auxDef_2239 D ⊤ z → ∃ t : ℂ, e * z.map (Int.cast : ℤ → ℂ) = t • e) →
  Z ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 U : Set (aux_sym_3583 D.n ℝ))) → (e * ad D.L ℂ Z) ^ 3 = 0 →
  ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ, (∀ u, AuxNs181 (S.C D) k y u → Tendsto (fun j => v.ν (MvPolynomial.eval
    (fun i => (e * (u (l ^ j)).map (Int.cast : ℤ → ℂ)) i.1 i.2) Q)) atTop (𝓝 0)) →
    MvPolynomial.eval (fun i => (e * D.e2 Z) i.1 i.2) Q = 0
def aux_sym_2937 : Prop := ∀ (D : AuxStruct54) y k U, (S.C D).AuxStruct101 k y → AuxNs5436 D U y → ∀ l : ℕ, l.Prime → ∀ e : ℕ → aux_sym_5046 D.n ℤ,
  (∀ j, auxDef_2239 D U (e j) ∧ aux_sym_2711 (l ^ j) (e (j + 1)) (e j) ∧ ∀ z, auxDef_2239 D U z → ∃ t : ℤ, ∀ a, aux_sym_7755 a ∈ U →
    ∀ i, (l : ℤ) ^ j ∣ (e j *ᵥ (z *ᵥ a - t • a)) i) →
  ∃ m : ℕ, ∀ j ≥ m, ∀ a, aux_sym_7755 a ∈ U → ∃ u, AuxNs181 (S.C D) k y u ∧ ∀ b, aux_sym_7755 b ∈ U →
    ∀ i, (l : ℤ) ^ (2 * j - m) ∣ (e (2 * j) *ᵥ (u (l ^ (2 * j)) - 1 - (l : ℤ) ^ j • ad D.L ℤ a) *ᵥ b) i
def auxDef_9023 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y k η U, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → AuxNs5436 D U y →
  ∃ N, D.AuxNs313 U N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
structure Ext : Prop where
  fr : auxDef_12687 ∧ auxDef_1901 ∧ auxDef_9491 ∧ auxDef_4396 ∧ aux_sym_122 ∧ finrankDef_51 ∧ auxDef_5492 ∧ auxDef_10135
  lie : Lie.aux_sym_8163 ∧ Lie.AuxNs2224 ∧ Lie.AuxNs6120 ∧ Lie.AuxNs3165 ∧ Lie.auxDef_10986 ∧ Lie.auxDef_10081 ∧ Lie.auxDef_229 ∧ Lie.aux_sym_7671 ∧ Lie.aux_sym_5538 ∧ auxDef_7525 ∧ auxDef_6276
  aux_sym_10991 : auxDef_407 ∧ finrankDef_56 S ∧ matrixDef_130 S ∧ Top.auxDef_650
  aux_sym_3262 : AuxNs2521.primeDef_121 ∧ AuxNs2521.auxDef_591 S ∧ AuxNs2521.auxDef_12506 S ∧ AuxNs2521.mvpolySubmoduleComplexDef_9 S ∧ AuxNs2521.auxDef_11578 S ∧ auxDef_3853 S
  w : aux_sym_3252 S ∧ W.galoisDerivationFinrankDef
def auxDef_3029 : Prop := aux_sym_3416 → AuxNs2521.auxDef_591 S → auxDef_3992 S
def auxDef_8240 : Prop := Ext S → aux_sym_8136 → auxDef_6 → auxDef_13782 → auxDef_2037 → auxDef_8584 → auxDef_6171 → subringDef_42 → numberFieldFinrankLogDef_52 S → auxDef_1748 S → auxDef_388 S → aux_sym_8642 S
def auxDef_7093 : Prop := Ext S → auxDef_6 → auxDef_3293 S
def auxDef_13467 : Prop := Ext S → aux_sym_8642 S → aux_sym_2937 S
def auxDef_2708 : Prop := Ext S → aux_sym_3416 → aux_sym_8136 → auxDef_4223 → auxDef_6 → auxDef_13782 → matrixLinearMapSubgroupDef → auxDef_5558 → auxDef_6171 → numberFieldFinrankLogDef_52 S → auxDef_1748 S → auxDef_388 S → auxDef_3293 S →
  auxDef_3992 S → aux_sym_8642 S → aux_sym_2937 S → auxDef_9023 S
end aux_sym_6671.E
