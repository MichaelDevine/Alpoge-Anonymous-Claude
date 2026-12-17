import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly162
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly111
import Proofs.Galois.GaloisMvpolyPoly2
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix Complex NumberField Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 Eqv AuxNs34 aux_sym_83 AuxNs57)
open W (aux_sym_816 aux_sym_8415 auxDef_194)
open aux_sym_10278 (AuxNs363 aux_sym_9701)
open E hiding auxDef_3853 auxDef_3992 auxDef_388 auxDef_3293 auxDef_407 Ext auxDef_3029 auxDef_8240 auxDef_13467 auxDef_7093 auxDef_2708 aux_sym_8642 aux_sym_2937 aux_sym_3252 aux_sym_7815 AuxNs163
open Top (auxDef_13952 AuxNs3660)
variable (S : aux_sym_10109)

def auxDef_3853 : Prop := ∀ D, Top.auxDef_13952 D → ∃ c n : ℕ, ∀ y k η, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).AuxNs1714 σ y y u → aux_sym_2711 N (u N) 1
def auxDef_407 : Prop := ∀ D₁ : AuxStruct54, auxDef_194 D₁ → (¬ ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D₁.L D₁.y₀ g m)) →
  ∃ (D : AuxStruct54) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), AuxNs3660 D (LinearMap.range ι.mulVecLin) ∧ AuxNs363 D ∧ aux_sym_8415 D₁ D ι 1 X
def auxDef_3992 : Prop := ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : AuxNs5604 p) y γ, AuxNs2424.aux_sym_7783 v → AuxNs2521.aux_sym_10453 D r₀ y → aux_sym_2711 r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  AuxNs2521.aux_sym_8606 (S.C D) v y → (S.C D).AuxNs1714 v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → aux_sym_5527 D.n) (δ η : aux_sym_5046 D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, aux_sym_816 η x = x) ∧ (∃ j, aux_sym_10647 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, AuxNs34 p M → w M ∈ D.aux_sym_5807 3 ∧ (∀ M', AuxNs34 p M' → M ∣ M' → aux_sym_2711 M (w M).1 (w M').1) ∧
      Eqv p M (aux_sym_3395 (w M).1 * δ) (aux_sym_3395 (γ M ^ e * (w M).1))
def auxDef_388 : Prop := ∀ D, AuxNs363 D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → aux_sym_10647 N δ → x ∈ D.X → (∀ y ∈ D.X, aux_sym_816 δ y = y ↔ y = x) →
  ∃ k, (S.C D).AuxStruct101 k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).AuxNs211 k x ((N + 2) ^ c)
def auxDef_3293 : Prop := ∀ D, AuxNs363 D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → D.AuxNs458 U y →
  D.AuxNs313 U B → aux_sym_2561 D U → x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y → AuxNs2409 D (D.aux_sym_5619 U) t x → |t ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).AuxStruct101 k' x ∧ (S.C D).AuxNs211 k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).AuxNs1714 σ y y u → (S.C D).AuxNs1714 σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, aux_sym_7755 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def submodulePrimeCoprimeDef : Prop := ∀ (D : AuxStruct54) U y (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : aux_sym_3583 D.n ℚ_[l]), D.AuxNs458 U y → 0 < M → M.Coprime l →
  Z ∈ Submodule.span ℚ_[l] ((fun (x : aux_sym_3583 D.n ℚ) i => (x i : ℚ_[l])) '' (U : Set _)) → IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0,
    ∃ α ∈ aux_sym_3254 D l M, (∀ a ∈ D.aux_sym_5619 U, α *ᵥ a = a) ∧ U.map α.mulVecLin = U ∧ aux_sym_7106 ε (aux_sym_274 α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))
structure Ext : Prop where
  lie : Lie.auxDef_10986 ∧ Lie.auxDef_10081 ∧ Lie.auxDef_229 ∧ Lie.aux_sym_7671 ∧ Lie.aux_sym_5538 ∧ auxDef_7525 ∧ auxDef_6276
  aux_sym_10991 : auxDef_407 ∧ finrankDef_56 S ∧ matrixDef_130 S ∧ Top.auxDef_650
  aux_sym_3262 : AuxNs2521.primeDef_121 ∧ AuxNs2424.auxDef_591 S ∧ aux_sym_4504.auxDef_12506 S ∧ AuxNs2521.mvpolySubmoduleComplexDef_9 S ∧ AuxNs2521.auxDef_11578 S ∧ auxDef_3853 S
  w : aux_sym_10278.complexLogFinsetDef_2 S ∧ aux_sym_10278.auxDef_4593 ∧ aux_sym_10278.aux_sym_7103 ∧ aux_sym_10278.complexDef_477
  ar : aux_sym_3416 ∧ aux_sym_8136 ∧ numberFieldFinrankLogDef_52 S ∧ auxDef_1748 S ∧ auxDef_2037 ∧ auxDef_8584 ∧ auxDef_6171 ∧ submodulePrimeCoprimeDef

section
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54}
def AuxNs6770 {n : ℕ} (u : ℕ → aux_sym_5046 n ℤ) (g : aux_sym_5046 n ℚ_[l]) : Prop := Tendsto (fun j => (u (l ^ j)).map (Int.cast : ℤ → ℚ_[l])) atTop (𝓝 g)
def aux_sym_5128 {n : ℕ} (L : MatrixSumStruct n) (g : aux_sym_5046 n ℚ_[l]) (a : aux_sym_3583 n ℚ_[l]) : Prop := ∃ m : ℕ, 0 < m ∧
  Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (m * l ^ j) - 1)) atTop (𝓝 (ad L ℚ_[l] a))
variable (l) in
def aux_decl_27 (C : D.AuxNs171) (k : AuxStruct297) (y : aux_sym_3583 D.n ℝ) : Submodule ℚ_[l] (aux_sym_3583 D.n ℚ_[l]) := Submodule.span ℚ_[l]
  {b | ∃ ω ∈ W.auxDef_2239 D, ∃ u g a, AuxNs181 C k y u ∧ AuxNs6770 u g ∧ aux_sym_5128 D.L g a ∧ b = aux_sym_274 ω *ᵥ a}
end
def primeDef_49 : Prop := ∀ (D : AuxStruct54) y k U, (S.C D).AuxStruct101 k y → AuxNs5436 D U y → ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U,
  (fun i => (x i : ℚ_[l])) ∈ aux_decl_27 l (S.C D) k y

section
variable (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n))
def complexDef_150 (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := f ∈ D.aux_sym_4913 ∧
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def AuxNs5727 (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ D.aux_sym_5807 M ≤ Γ ∧ Γ ≤ D.aux_sym_5807 3
def AuxNs3832 (Z : ℕ) (Ξ : Finset (aux_sym_3583 D.n ℝ)) : Prop := ∀ y ∈ Ξ, y ∈ D.X ∧ ∀ y' ∈ Ξ, ∀ γ ∈ Γ,
  Z * ((aux_sym_47 γ y' - y) ⬝ᵥ D.aux_sym_6532 y *ᵥ (aux_sym_47 γ y' - y)) < 1 → γ = 1 ∧ y' = y
def AuxNs3273 (U : aux_sym_5898 D.n) (x : aux_sym_3583 D.n ℝ) (δ : ℕ) : Prop := D.aux_sym_5787 U x ∧ D.aux_sym_5355 U x < aux_sym_3558 D.L D.y₀ ∧
  ∀ (k : ℕ) (f : Fin (δ * (k + 1) ^ D.aux_sym_5355 U x + 1) → aux_sym_3583 D.n ℝ → ℂ), (∀ i, complexDef_150 D Γ k (f i)) →
    ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.aux_sym_179 U x, ∑ i, a i * f i y = 0
def auxDef_150 (Ξ : Set (aux_sym_3583 D.n ℝ)) (δ : ℕ) : Prop := ∃ (m : ℕ) (U : Fin m → aux_sym_5898 D.n) (x : Fin m → aux_sym_3583 D.n ℝ) (d : Fin m → ℕ),
  ∑ i, d i ≤ δ ∧ (∀ i, AuxNs3273 D Γ (U i) (x i) (d i)) ∧ ∀ y ∈ Ξ, ∃ i, y ∈ aux_sym_1032 Γ (D.aux_sym_179 (U i) (x i))
end

abbrev aux_sym_3340 (D₀ D : AuxStruct54) := Matrix (Fin D.n) (Fin D₀.n) ℚ
section
variable {D₀ D : AuxStruct54} (Γ : Subgroup (aux_sym_5527 D.n)) (M : ℕ) (A : Finset (aux_sym_3340 D₀ D))
abbrev aux_sym_1905 (D₀ : AuxStruct54) (M : ℕ) := Submonoid (aux_sym_5046 D₀.n (ZMod (M ^ 3)))
def AuxNs3073 (𝒢 : aux_sym_1905 D₀ M) : Prop := ∀ γ₀ ∈ D₀.aux_sym_5807 3, γ₀.1.map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢 →
  ∀ α ∈ A, ∃ β ∈ A, ∃ γ ∈ Γ, α * aux_sym_3395 γ₀.1 = aux_sym_3395 γ.1 * β
def submoduleLogCardDef (n : ℕ) (X : ℝ) : Prop := auxDef_194 D ∧ D.n ≤ n ∧ AuxNs5727 D Γ M ∧ 2 ≤ X ∧ Real.log M ≤ X ∧ Real.log A.card ≤ X ∧
  ∃ (ι : aux_sym_3340 D₀ D) (Y : ℕ), aux_sym_8415 D₀ D ι Y Y ∧ (Y : ℝ) ≤ X ∧ ∀ α ∈ A, aux_sym_8415 D₀ D α M Y ∧ (∀ i j, (α i j).den ∣ M) ∧
    (∀ ω ∈ W.auxDef_2239 D₀, ∃ ω' ∈ W.auxDef_2239 D, α * ω = ω' * α ∧ ι * ω = ω' * ι) ∧
    ∀ a, (M : ℚ) • aux_sym_7755 a ∈ Submodule.span ℤ {v | ∃ z x, auxDef_2239 D ⊤ z ∧ v = aux_sym_3395 z *ᵥ α *ᵥ aux_sym_7755 x}
def AuxNs5672 (𝒢 : aux_sym_1905 D₀ M) (k : AuxStruct297) (X : ℝ) (y : aux_sym_3583 D₀.n ℝ) : Prop := (S.C D₀).AuxStruct101 k y ∧ (S.C D₀).AuxNs211 k y X ∧
  (Module.finrank ℚ k : ℝ) ≤ X ∧ ∀ u, AuxNs181 (S.C D₀) k y u → (u (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def AuxNs6506 (p p' E Z R : ℕ) (x : aux_sym_3583 D₀.n ℝ) : Prop := ∀ g : aux_sym_3340 D₀ D → aux_sym_5046 D₀.n ℚ, (∀ α, ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧
  D₀.Hom D₀ (g α) ∧ aux_sym_10647 (p ^ a * p' ^ b) (g α) ∧ Eqv (p * p') (M ^ 3) (g α) 1) →
    ∃ Ξ : Finset _, R ≤ Ξ.card ∧ AuxNs3832 D Γ Z Ξ ∧ ∀ b ∈ Ξ, ∃ α ∈ A, b = aux_sym_816 (α * g α) x
end
def auxDef_6592 : Prop := ∀ D₀, AuxNs363 D₀ → ∀ n, ∃ c : ℕ, ∀ D X Γ M (A : Finset (aux_sym_3340 D₀ D)) 𝒢 k x y x' p p' (v : AuxNs5604 p) (v' : AuxNs5604 p')
  (E Z δ R : ℕ), submoduleLogCardDef Γ M A n X → AuxNs3073 Γ M A 𝒢 → AuxNs5672 S M 𝒢 k X x → AuxNs5672 S M 𝒢 k X y → AuxNs5672 S M 𝒢 k X x' → p ≠ p' →
  M.Coprime (p * p') → (E + Z + p + p' : ℝ) ≤ X → AuxNs57 (S.C D₀) v E (M ^ 3) x y → AuxNs57 (S.C D₀) v' E (M ^ 3) y x' →
  auxDef_150 D Γ {b | ∃ α ∈ A, b = aux_sym_816 α x} δ → AuxNs6506 Γ M A p p' E Z R x' → (R : ℝ) ≤ δ * X ^ c

def aux_sym_10136 {ι : Type} (x : ι → ℂ) : Prop := ∀ i, IsIntegral ℤ (x i)
section
variable (D : AuxStruct54)
def aux_sym_251 (U : aux_sym_5898 D.n) : aux_sym_5898 D.n := Submodule.span ℚ {b | ∃ ω ∈ W.auxDef_2239 D, ∃ a ∈ U, b = ω *ᵥ a}
def aux_sym_6077 (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) : aux_sym_5898 D.n := D.aux_sym_5619 U ⊓ LinearMap.ker (ad D.L ℚ (aux_sym_7755 t)).mulVecLin
structure aux_sym_11009 (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (B : ℕ) : Prop where
  aux_sym_3986 : AuxNs5436 D U y ∧ ∃ N ≤ B, D.AuxNs313 (aux_sym_251 D U) N
  aux_sym_6069 : AuxNs2409 D (D.aux_sym_5619 U) t y ∧ (∀ i, |t i| ≤ B) ∧ ∀ a ∈ aux_sym_6077 D U t, ∀ b, ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0
def aux_sym_1505 (U : aux_sym_5898 D.n) (e : aux_sym_5046 D.n ℂ) : Prop := e * e = e ∧ eᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * e ∧ Minimal (fun V : Submodule ℂ _ =>
  V ≠ ⊥ ∧ V ≤ aux_sym_13 (aux_sym_251 D U) ∧ ∀ a ∈ aux_sym_251 D U, ∀ b ∈ V, aux_sym_9701 (ad D.L ℚ a) *ᵥ b ∈ V) (LinearMap.range e.mulVecLin)
structure AuxNs104 (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (E : ℕ) (x : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) (δ : aux_sym_5046 D.n ℚ) : Prop where
  tor : D.aux_sym_7570 𝔱 x ∧ D.aux_sym_5619 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  reg : D.Hom D δ ∧ (∃ N ≤ E, aux_sym_10647 N δ) ∧ (minpoly ℚ δ).Separable ∧ D.n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  sub : x ∈ D.aux_sym_179 (aux_sym_251 D U) y ∧ 𝔱 ≤ aux_sym_251 D U ⊔ aux_sym_6077 D U t
def auxDef_5201 (K : AuxStruct297) (e : aux_sym_5046 D.n ℂ) (𝔱 : aux_sym_5898 D.n) : Prop := ∀ ν ∈ aux_sym_13 𝔱, e *ᵥ ν = ν → ν ≠ 0 →
  (∀ z ∈ spectrum ℂ (ad D.L ℂ ν), ∃ q : ℚ, z = q) → ∀ a ∈ aux_sym_13 𝔱,
    e *ᵥ a ∈ Submodule.span ℂ {b | ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) ∧ b = σ ∘ ν}
def aux_sym_96 {G : Type} [Group G] (ρ : G → ℕ → aux_sym_5046 D.n ℤ) : Prop := ∀ g, aux_sym_2711 3 (ρ g 3) 1 ∧ ∀ N, 0 < N → aux_sym_2711 N (ρ 1 N) 1 ∧
  (∀ N', N' ∣ N → aux_sym_2711 N' (ρ g N') (ρ g N)) ∧ (∀ h, aux_sym_2711 N (ρ (g * h) N) (ρ g N * ρ h N)) ∧
  (∀ a, aux_sym_2711 N (ρ g N * ad D.L ℤ a) (ad D.L ℤ (ρ g N *ᵥ a) * ρ g N)) ∧ ∀ z, auxDef_2239 D ⊤ z → aux_sym_2711 N (ρ g N * z) (z * ρ g N)
end
def auxDef_8316 {n : ℕ} (V : aux_sym_5898 n) (u : ℕ → aux_sym_5046 n ℤ) : Prop := ∀ N : ℕ, 0 < N → ∀ a, aux_sym_7755 a ∈ V → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i
section
variable {D D' : AuxStruct54} (ψ : Matrix (Fin D'.n) (Fin D.n) ℂ)
structure AuxNs21 (U : aux_sym_5898 D.n) (U' : aux_sym_5898 D'.n) (β : aux_sym_3340 D D') (e : aux_sym_5046 D.n ℂ) (e' : aux_sym_5046 D'.n ℂ) : Prop where
  fac : aux_sym_1505 D U e ∧ aux_sym_1505 D' U' e'
  iso : U.map β.mulVecLin = U' ∧ ∀ a ∈ U, (β *ᵥ a = 0 → a = 0) ∧ ∀ b ∈ U, β *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (β *ᵥ a) *ᵥ β *ᵥ b
  psi : ψ * e = ψ ∧ ∀ a ∈ aux_sym_13 U, ψ *ᵥ a = e' *ᵥ aux_sym_9701 β *ᵥ a
def AuxNs3239 (p E : ℕ) (δ : aux_sym_5046 D.n ℚ) : Prop := ∃ q ≤ E, 0 < q ∧ ∃ j : ℕ, ∀ π ∈ Algebra.adjoin ℂ {aux_sym_9701 δ}, π * π = π →
  ∀ a, aux_sym_10136 (ψ *ᵥ a) → aux_sym_10136 (((q * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)
def complexDef_399 (q N : ℕ) : Prop := 0 < N ∧ ∃ j : ℕ, ∀ i, aux_sym_10136 ((((N * q ^ j : ℕ) : ℂ) • ψ) i)
end
def auxDef_8165 (Q : ℕ → ∀ {D D' : AuxStruct54}, Matrix (Fin D'.n) (Fin D.n) ℂ → aux_sym_5046 D.n ℂ → aux_sym_3583 D.n ℝ → aux_sym_5898 D.n → aux_sym_3583 D.n ℤ → ℝ → Prop) : Prop :=
  ∀ D U₀ D' h_step_45381, AuxNs3660 D U₀ → AuxNs363 D → AuxNs3660 D' h_step_45381 → ∃ c : ℕ, ∀ y ∈ aux_sym_4713 U₀, ∀ y' ∈ aux_sym_4713 h_step_45381, ∀ k η U U' t (B : ℕ) β e e' ψ,
    (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → (S.C D').AuxStruct101 k y' → (S.C D').AuxNs211 k y' η → aux_sym_11009 D y U t B → AuxNs5436 D' U' y' →
    (∃ N ≤ B, D'.AuxNs313 (aux_sym_251 D' U') N) → AuxNs21 ψ U U' β e e' → (∀ σ u u', (∀ a ∈ k, σ a = a) → (S.C D).AuxNs1714 σ y y u →
      (S.C D').AuxNs1714 σ y' y' u' → aux_sym_2902.matrixDef_261 u u' U β β) → Q c ψ e y U t (Module.finrank ℚ k + η + B + 2)
def aux_sym_3450 : Prop := auxDef_8165 S fun c _ _ ψ _ _ _ _ X => ∃ N, complexDef_399 ψ 1 N ∧ (N : ℝ) ≤ X ^ c
def auxDef_4043 : Prop := ∀ f : ℕ, auxDef_8165 S fun c D _ ψ e y U t X => ∀ (K : AuxStruct297) [NumberField K] (r : ℕ), Module.finrank ℚ K ≤ f → 0 < r →
  ∃ (p : ℕ) (v : AuxNs5604 p) (E : ℕ) (P : Polynomial ℚ), ¬ p ∣ r ∧ (p + E : ℝ) ≤ (X + Real.log |(discr K : ℝ)| + Real.log r) ^ c ∧
    ∀ M, AuxNs34 p M → ∃ x 𝔱 δ, minpoly ℚ δ = P ∧ AuxNs104 D y U t E x 𝔱 δ ∧ AuxNs3239 ψ p E δ ∧ auxDef_5201 D K e 𝔱 ∧
      AuxNs57 (S.C D) v E M x y ∧ AuxNs57 (S.C D) v E M y x
def auxDef_11668 : Prop := ∀ D D' : AuxStruct54, AuxNs363 D → ∃ n : ℕ, ∀ j : ℕ, ∃ c : ℕ, ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  aux_sym_11009 D y U t B → AuxNs5436 D' U' y' → (∃ N ≤ B, D'.AuxNs313 (aux_sym_251 D' U') N) → AuxNs21 ψ U U' β e e' → ∃ (K : AuxStruct297) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → AuxNs104 D y U t E x 𝔱 δ → AuxNs3239 ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' h_step_6848 δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → AuxNs104 D y U t E x' h_step_6848 δ' →
    AuxNs3239 ψ p' E δ' → auxDef_5201 D K e h_step_6848 → IsLeast {N | complexDef_399 ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : AuxStruct54) (Γ : _) (M : ℕ) (A : Finset (aux_sym_3340 D D₁)) (𝒢 : _) (Y d R : ℕ), submoduleLogCardDef Γ M A n Y ∧ AuxNs3073 Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ auxDef_150 D₁ Γ {b | ∃ α ∈ A, b = aux_sym_816 α x} d ∧ AuxNs6506 Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', aux_sym_96 D (G := G) ρ → ((∀ g, auxDef_8316 𝔱 (ρ g)) ∨ (∀ g, auxDef_8316 h_step_6848 (ρ g)) ∨ (aux_sym_96 D' ρ' ∧
          ∀ g, AuxNs339 (ρ g) U U ∧ auxDef_8316 (aux_sym_6077 D U t) (ρ g) ∧ aux_sym_2902.matrixDef_261 (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def aux_sym_6736 : Prop := ∀ D U₀, AuxNs3660 D U₀ → ∃ c : ℕ, ∀ y ∈ aux_sym_4713 U₀, ∀ k η U, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → AuxNs5436 D U y →
  ∃ N, D.AuxNs313 (aux_sym_251 D U) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def finrankSubmoduleLinearMapDef_2 : Prop := ∀ (D : AuxStruct54) U y, AuxNs5436 D U y → aux_sym_2561 D (aux_sym_251 D U) ∧ ∀ e V x 𝔱, aux_sym_1505 D U e → D.aux_sym_7570 V y → (∀ a ∈ V, ∀ b ∈ aux_sym_251 D U, ad D.L ℚ a *ᵥ b ∈ aux_sym_251 D U) →
  x ∈ D.aux_sym_179 V y → D.aux_sym_7570 𝔱 x → D.aux_sym_5619 𝔱 = 𝔱 → 𝔱 ≤ V → let H := LinearMap.range e.mulVecLin
  let C := ⨅ a ∈ H, LinearMap.ker (ad D.L ℂ a).mulVecLin
  let w := fun a (z : ℂ) => Module.End.eigenspace (ad D.L ℂ a).mulVecLin z
  4 ≤ Module.finrank ℂ ↥(H ⊓ aux_sym_13 𝔱) ∧ ∃ (ε : aux_sym_5046 D.n ℂ) (σ : ℂ ≃+* ℂ) (μ ν : _), ε * ε = ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (aux_sym_9701 '' W.auxDef_2239 D) ∧ (∀ ω ∈ W.auxDef_2239 D, ∃ z : ℂ, ε * aux_sym_9701 ω = z • ε) ∧ μ = ε *ᵥ (σ ∘ (-I • aux_sym_135 x)) ∧
    (∀ a b c, ε *ᵥ a = a → (∀ s ∈ aux_sym_13 𝔱, (∃ z, a ∈ w s z) ∧ ∃ z, b ∈ w s z) → a ∉ aux_sym_13 𝔱 → c = ad D.L ℂ a *ᵥ b → c ∉ aux_sym_13 𝔱 →
      ad D.L ℂ a *ᵥ c = 0) ∧ ν ∈ aux_sym_13 𝔱 ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, w ν i = ⊤ ∧
    Module.finrank ℂ ↥(C ⊓ w μ 1) < Module.finrank ℂ ↥(H ⊓ w μ 1) ∧ ((μ ∈ H ∧ ⨆ i : ℤ, w ν (2 * i) = H ⊔ C) ∨
      ((w ν 0).map ε.mulVecLin = H ⊔ (aux_sym_13 𝔱).map ε.mulVecLin ∧ Module.finrank ℂ ((aux_sym_13 𝔱).map ε.mulVecLin) ≤ 7))

def auxDef_3029 : Prop := Ext S → auxDef_3992 S
def auxDef_11511 : Prop := Ext S → finrankSubmoduleLinearMapDef_2
def auxDef_7093 : Prop := aux_sym_10278.complexLogFinsetDef_2 S → auxDef_3293 S
def auxDef_12492 : Prop := auxDef_3293 S → auxDef_388 S
def auxDef_1614 : Prop := Ext S → auxDef_388 S → finrankSubmoduleLinearMapDef_2 → primeDef_49 S
def auxDef_5272 : Prop := Ext S → auxDef_3992 S → primeDef_49 S → finrankSubmoduleLinearMapDef_2 → aux_sym_6736 S
def auxDef_6256 : Prop := Ext S → auxDef_3992 S → primeDef_49 S → finrankSubmoduleLinearMapDef_2 → auxDef_4043 S
def auxDef_2713 : Prop := Ext S → finrankSubmoduleLinearMapDef_2 → auxDef_11668
def auxDef_2948 : Prop := Ext S → auxDef_6592 S
def auxDef_5666 : Prop := auxDef_388 S → auxDef_4043 S → auxDef_11668 → auxDef_6592 S → aux_sym_3450 S
def auxDef_1151 : Prop := Ext S → finrankSubmoduleLinearMapDef_2 → auxDef_3293 S → aux_sym_6736 S → aux_sym_3450 S → auxDef_9023 S
theorem aux_lem_4579 (x : Ext S) (h1 : auxDef_3029 S) (h2 : auxDef_11511 S) (h3 : auxDef_7093 S) (h4 : auxDef_12492 S) (h5 : auxDef_1614 S) (aux_sym_10106 : auxDef_5272 S)
    (h7 : auxDef_6256 S) (h_step_21241 : auxDef_2713 S) (h_step_256 : auxDef_2948 S) (h_step_42554 : auxDef_5666 S) (h_step_11541 : auxDef_1151 S) : auxDef_9023 S :=
  have r := h5 x (h4 (h3 x.w.1)) (h2 x)
  h_step_11541 x (h2 x) (h3 x.w.1) (aux_sym_10106 x (h1 x) r (h2 x)) (h_step_42554 (h4 (h3 x.w.1)) (h7 x (h1 x) r (h2 x)) (h_step_21241 x (h2 x)) (h_step_256 x))
end aux_sym_6671.aux_sym_2639
