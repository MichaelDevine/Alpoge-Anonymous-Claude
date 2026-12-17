import Proofs.Measure.MeasureGaloisIntermediateFieldDefs
import Proofs.MvPolynomial.MvpolyMatrixDet202
import Proofs.Galois.GaloisNumberFieldMvpoly14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex MvPolynomial
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364)

def aux_sym_9701 {a b : Type} (A : Matrix a b ℚ) : Matrix a b ℂ := A.map (Rat.cast : ℚ → ℂ)
def aux_sym_3395 {n : ℕ} (γ : aux_sym_5527 n) : aux_sym_5046 n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
section
variable (D : AuxStruct54)
def aux_sym_8639 (y v : aux_sym_3583 D.n ℝ) : ℝ := v ⬝ᵥ D.aux_sym_6532 y *ᵥ v
def aux_sym_6058 : Prop := ∃ ω ∈ auxDef_2239 D, ∀ q : ℚ, ω ≠ q • 1
def AuxNs3581 : Prop := ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.AuxNs2409 D.L J E A ⊤),
  Lie.aux_sym_3590 E ∧ P.aux_sym_142 ∧ Aᵀ = A ∧ 2 ≤ r
structure AuxNs200 (y : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) : Prop where
  aux_sym_10990 : auxDef_194 D ∧ aux_sym_6058 D ∧ AuxNs3581 D ∧ y ∈ D.X
  inv : ∀ i, D.AuxNs199 D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ auxDef_2239 D, ω * t i = t i * ω) ∧ aux_sym_816 (t i) y = y
  tr : ∀ v ∈ D.pp y, (∀ i, aux_sym_816 (t i) v = -v) → v = 0
  nd : ∀ i, ∃ P ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), P ≠ 0 ∧ P * P = P ∧ ∀ W : Submodule ℝ (aux_sym_3583 D.n ℝ),
    (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥
structure MatrixStruct4 (t : aux_sym_5046 D.n ℚ) (H : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : aux_sym_3583 D.n ℝ) : Prop where
  hom : auxDef_194 H ∧ φ.rank = H.n ∧ ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ c *ᵥ aux_sym_8218 (φ *ᵥ x) = 0
  aux_sym_4418 : (fun x => aux_sym_816 φ x + c) '' H.X = aux_sym_4831 D (aux_sym_1372 t)
  aux_sym_5619 : (∀ ω ∈ auxDef_2239 D, ∃ ω' ∈ auxDef_2239 H, ω * φ = φ * ω') ∧ ∀ ω' ∈ auxDef_2239 H, ∃ ω ∈ auxDef_2239 D, ω * φ = φ * ω'
  aux_sym_9261 : ∃ q : ℚ, 0 < q ∧ φᵀ * aux_sym_9261 D.L ℚ * φ = q • aux_sym_9261 H.L ℚ
variable {D} {m k : ℕ} (ρ : Fin D.n → aux_sym_5046 m ℚ) (ψ a : aux_sym_5046 m ℚ)
def aux_sym_4416 (x : aux_sym_3583 D.n ℂ) : aux_sym_5046 m ℂ := ∑ i, x i • aux_sym_9701 (ρ i)
def AuxNs4985 (φ : Matrix (Fin D.n) (Fin k) ℚ) : Set (aux_sym_5046 m ℂ) :=
  {c | c * aux_sym_9701 a = aux_sym_9701 a * c ∧ ∀ x, c * aux_sym_4416 ρ (aux_sym_9701 φ *ᵥ x) = aux_sym_4416 ρ (aux_sym_9701 φ *ᵥ x) * c}
structure AuxNs882 (y : aux_sym_3583 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : aux_sym_5046 m ℚ) : Prop where
  aux_sym_3817 : e * e = e ∧ eᵀ * ψ = ψ * e ∧ aux_sym_9701 e ∈ AuxNs4985 ρ a φ ∧ ∀ x, aux_sym_4416 ρ (aux_sym_9701 φ *ᵥ x) * aux_sym_9701 e = 0 → x = 0
  iso : ∀ c ∈ AuxNs4985 ρ a φ, aux_sym_9701 e * c * aux_sym_9701 e * aux_sym_4416 ρ (aux_sym_135 y) = aux_sym_4416 ρ (aux_sym_135 y) * (aux_sym_9701 e * c * aux_sym_9701 e)
  ext : ∃ Ψ : aux_sym_5046 m (MvPolynomial (Fin m × Fin m) ℚ), ∀ g G : aux_sym_5046 m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * aux_sym_9701 ψ * g = aux_sym_9701 ψ → g * (1 - aux_sym_9701 e) = 1 - aux_sym_9701 e → (∀ c ∈ AuxNs4985 ρ a φ, aux_sym_9701 e * c * aux_sym_9701 e * g = g * (aux_sym_9701 e * c * aux_sym_9701 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {aux_sym_9701 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * aux_sym_9701 e = g * aux_sym_9701 e ∧
      Gᵀ * aux_sym_9701 ψ * G = aux_sym_9701 ψ ∧ (∀ c ∈ AuxNs4985 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * aux_sym_4416 ρ x = aux_sym_4416 ρ x' * G) ∧
      ∀ x, ∃ x', G * aux_sym_4416 ρ (aux_sym_9701 φ *ᵥ x) = aux_sym_4416 ρ (aux_sym_9701 φ *ᵥ x') * G
structure AuxStruct249 (y : aux_sym_3583 D.n ℝ) (z : aux_sym_5046 m ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (e : Fin 2 → aux_sym_5046 m ℚ) : Prop where
  cut : AuxNs200 D y t
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0
  aux_sym_947 : ∀ c : aux_sym_5046 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  aux_sym_5619 : ∀ i (c : aux_sym_5046 m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  gen : ∃ p ∈ Algebra.adjoin ℝ {aux_sym_1372 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (h : Fin 2 → aux_sym_5046 D.n ℝ) (A : Fin 2 → aux_sym_5046 m ℝ),
    (∀ i, h i ∈ aux_sym_11009 D ∧ h i * aux_sym_1372 (t i) = aux_sym_1372 (t i) * h i ∧ IsUnit (A i) ∧ A i * aux_sym_1372 a = aux_sym_1372 a * A i ∧
      ∀ j, A i * aux_sym_1372 (ρ j) = (∑ l, h i l j • aux_sym_1372 (ρ l)) * A i) →
    (aux_sym_1372 (e 0) * p).rank ≤ (aux_sym_1372 (e 1) * (A 1)⁻¹ * A 0 * aux_sym_1372 (e 0) * p).rank + 2
  sub : ∀ i, ∃ H φ c y' t', MatrixStruct4 D (t i) H φ c ∧ AuxNs200 H y' t' ∧ ∀ j, ∃ H' φ' c' e', MatrixStruct4 H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ AuxNs4985 ρ a φ, b * aux_sym_9701 e' = aux_sym_9701 e' * b) ∧ AuxNs882 ρ ψ a (aux_sym_816 φ y' + c) (φ * φ') e'
end
def aux_sym_2857 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) : Prop := ∃ m ρ ψ a z e, AuxStruct249 (m := m) ρ ψ a y z t e
def AuxNs363 (D : AuxStruct54) : Prop := ∃ y t, aux_sym_2857 D y t
def auxDef_5371 : Prop := ∀ D, auxDef_194 D → aux_sym_6058 D → AuxNs3581 D → AuxNs363 D

section
variable (D : AuxStruct54)
def AuxNs5727 (Γ : Subgroup (aux_sym_5527 D.n)) (Y : ℕ) : Prop := Γ ≤ D.aux_sym_5807 3 ∧ 0 < Γ.relIndex (D.aux_sym_5807 3) ∧ Γ.relIndex (D.aux_sym_5807 3) ≤ Y
def AuxNs462 (l : aux_sym_5046 D.n ℚ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := D.aux_sym_8435 f ∧ ∃ (C : ℝ) (j : ℕ), ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j
def aux_sym_4509 (Γ : Subgroup (aux_sym_5527 D.n)) (l : aux_sym_5046 D.n ℚ) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := AuxNs462 D l f ∧
  ∀ γ ∈ Γ, aux_sym_3395 γ * l = l * aux_sym_3395 γ → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y
def AuxNs2478 (B : ℕ) (α : aux_sym_5046 D.n ℚ) : Prop := D.AuxNs199 D α ∧ aux_sym_1372 α ∈ aux_sym_11009 D ∧ matrixDef_334 B α
def aux_sym_10258 (B : ℕ) (t l : aux_sym_5046 D.n ℚ) : Prop := ∃ α, AuxNs2478 D B α ∧ l * α = α * t
def auxDef_11276 (y : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (η : ℝ) (B : ℕ) (l : Fin 2 → aux_sym_5046 D.n ℚ) (x : aux_sym_3583 D.n ℝ) : Prop := aux_sym_5458 D B x ∧
  (∀ i, aux_sym_816 (l i) x = x) ∧ ∃ h ∈ aux_sym_11009 D, ∀ i v, aux_sym_8639 D (h *ᵥ y) ((aux_sym_1372 (l i) * h - h * aux_sym_1372 (t i)) *ᵥ v) ≤ η * aux_sym_8639 D y v
def Span {r : ℕ} (A : Set (aux_sym_3583 D.n ℝ)) (P : (aux_sym_3583 D.n ℝ → ℂ) → Prop) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop :=
  (∀ i, P (z · i)) ∧ ∀ f, P f → ∃ b, ∀ y ∈ A, f y = b ⬝ᵥ z y
end
def auxDef_9744 (R : ∀ D : AuxStruct54, aux_sym_3583 D.n ℝ → (Fin 2 → aux_sym_5046 D.n ℚ) → Prop) {T : Type} (Q : T → Prop)
    (P : ℕ → T → ∀ D : AuxStruct54, ℕ → aux_sym_3583 D.n ℝ → (Fin 2 → aux_sym_5046 D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, ∃ c τ, Q τ ∧
  ∀ D ι X t, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → P c τ D X (aux_sym_816 ι y₀) t
abbrev auxDef_3007 (P : ℕ → ∀ D : AuxStruct54, ℕ → aux_sym_3583 D.n ℝ → (Fin 2 → aux_sym_5046 D.n ℚ) → Prop) : Prop :=
  auxDef_9744 AuxNs200 (fun _ : Unit => True) fun c _ => P c
def AuxNs1431 (P : ℕ → AuxStruct54 → ℕ → Prop) : Prop := ∀ n, ∃ c : ℕ, ∀ (D : AuxStruct54) (X : ℕ), D.n ≤ n → auxDef_194 D → |(aux_sym_9261 D.L ℤ).det| ≤ X → P c D X

def auxDef_4023 : Prop := ∀ (D : AuxStruct54) (α : aux_sym_5046 D.n ℚ) (q : ℕ), auxDef_194 D → AuxNs3581 D ∨ (∃ D₀ ι X, auxDef_194 D₀ ∧ AuxNs3581 D₀ ∧ aux_sym_8415 D₀ D ι X X) →
  D.AuxNs199 D α → q.Coprime 3 → (∀ i j, ((α - 1) i j / 3).den ∣ q) → aux_sym_1372 α ∈ aux_sym_11009 D
def auxDef_1415 : Prop := auxDef_3007 fun c D X y₀ _ => ∀ Z y, AuxNs5263 D Z y → ∃ α, AuxNs2478 D ((X + Z + 2) ^ c) α ∧ aux_sym_995 D 1 (aux_sym_816 α y₀) y
def auxDef_2554 : Prop := auxDef_3007 fun c D X y₀ _ => ∀ Z, ∀ h ∈ aux_sym_11009 D, AuxNs5263 D Z (h *ᵥ y₀) → ∃ α, AuxNs2478 D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * aux_sym_8639 D (h *ᵥ y₀) ((aux_sym_1372 α - h) *ᵥ v) ≤ aux_sym_8639 D y₀ v
def auxDef_11465 : Prop := AuxNs1431 fun c D X => ∀ (B : ℕ) (l : Fin 2 → aux_sym_5046 D.n ℚ) x, 0 < B → (∀ i, D.AuxNs199 D (l i) ∧ matrixDef_334 B (l i) ∧
  aux_sym_816 (l i) x = x) → AuxNs5263 D B x → ∃ x', aux_sym_5458 D ((X + B + 2) ^ c) x' ∧ aux_sym_995 D (1 / B) x' x ∧ ∀ i, aux_sym_816 (l i) x' = x'
def AuxNs539 : Prop := AuxNs1431 fun c D X => ∀ Γ Y B, AuxNs5727 D Γ Y → ∃ s : Finset (aux_sym_5046 D.n ℚ × aux_sym_3583 D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.AuxNs199 D l → matrixDef_334 B l → aux_sym_816 l x = x → AuxNs5263 D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * aux_sym_3395 γ = aux_sym_3395 γ * l ∧ aux_sym_816 p.1 p.2 = p.2 ∧
    aux_sym_995 D (1 / B) p.2 (aux_sym_47 γ x)
def auxDef_11078 : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, AuxNs1431 fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯, X + 2 ≤ T ∧
  T ≤ (X + 2) ^ c ∧ ∃ y₁, AuxNs5263 D T y₁ ∧ ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → aux_sym_3583 D.n ℝ) (h : aux_sym_3583 D.n ℝ),
    Lie.AuxStruct153 D.L y₁ h τ κ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁ ∧ (∀ j, C * Real.log T ≤ τ j) ∧
    (∀ t, aux_sym_10665.aux_sym_4497 D (aux_sym_1372 t) → matrixDef_334 T t → aux_sym_816 t y = y → aux_sym_816 t h = h) ∧ ∀ μ : ℝ, ∃ S : Set (aux_sym_3583 D.n ℤ),
      (∀ v ∈ S, aux_sym_8639 D y₁ (aux_sym_8218 (aux_sym_7755 v)) ≤ T) ∧ ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν =
        Submodule.span ℝ ((fun v => aux_sym_8218 (aux_sym_7755 v)) '' S)
def auxDef_650 : Prop := AuxNs1431 fun c D X => ∀ Γ Y l (B k κ : ℕ) f, AuxNs5727 D Γ Y → D.AuxNs199 D l → l * l = 1 → matrixDef_334 B l → 0 < k → aux_sym_4509 D Γ l k f →
  (∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k f y ≤ 1) → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ¬ AuxNs5263 D ((X + Y + B + k + κ + 2) ^ c) y → aux_sym_2804 D k f y ≤ Real.exp (-κ)
def aux_sym_7290 : Prop := AuxNs1431 fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : aux_sym_3583 D.n ℂ →L[ℂ] ℂ), AuxNs5263 D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ v‖) → ∃ f, D.AuxStruct153 3 k f ∧ (∀ x ∈ D.X, aux_sym_2804 D k f x ≤ c) ∧
    ∀ x, aux_sym_995 D (1 / k) x y → ‖f x * D.aux_sym_9256 (aux_sym_10665.aux_sym_6806 D y) x ^ k / √(aux_sym_10665.aux_decl_156 D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
def auxDef_6114 : Prop := AuxNs1431 fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : aux_sym_3583 D.n ℝ → Fin r → ℂ,
  (∀ i, D.AuxStruct153 M w (z · i)) ∧ ∀ k f, D.AuxStruct153 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
def auxDef_1437 : Prop := AuxNs1431 fun c D _ => ∀ M w (s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.AuxStruct153 M w (s · i)) →
  (∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.aux_sym_8435 g → ∃ f, D.AuxStruct153 M k f ∧ aux_sym_5701 D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → aux_decl_266 D v f y = aux_decl_266 D v g y) ∧
    ∀ x ∈ D.X, aux_sym_9078.aux_sym_5591 (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.aux_sym_5807 M, x = aux_sym_47 γ y
def auxDef_8152 : Prop := ∀ D Γ Y k k' f g φ, auxDef_194 D → aux_sym_6058 D → AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 (k + k') f → aux_sym_4509 D Γ 1 k' g → (∃ y ∈ D.X, g y ≠ 0) →
  D.aux_sym_8435 φ → (∀ y ∈ D.X, f y = φ y * g y) → aux_sym_4509 D Γ 1 k φ
def auxDef_10271 : Prop := ∀ D₀, auxDef_194 D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X Γ Y k j (f : Fin j → aux_sym_3583 D.n ℝ → ℂ), auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X →
  AuxNs5727 D Γ Y → (∀ i, aux_sym_4509 D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ aux_decl_190 D
def auxDef_4593 : Prop := ∀ w₀, 0 < w₀ → auxDef_3007 fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.AuxStruct153 M w) z → AuxNs79 D M w z ((X + M + 2) ^ c)
def complexDerivDistDef_12 : Prop := ∀ e, ∃ c : ℕ, ∀ (f g : (Fin e → ℂ) → ℂ) (p q : Fin e → ℂ), DifferentiableOn ℂ f (Metric.ball 0 5) →
  DifferentiableOn ℂ g (Metric.ball 0 5) → (∀ x ∈ Metric.ball 0 5, ‖f x‖ ≤ 1 ∧ ‖g x‖ ≤ 1) → ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
    ∃ x, ‖x‖ ≤ 1 ∧ ‖f p * g q‖ ^ c ≤ ‖f x * g x‖
def auxDef_12860 : Prop := ∀ e > 0, ∃ c : ℕ, ∀ (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (u ψ : L) (δ k₀ ρ m K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → u ≠ 0 → E.aux_sym_7418 j k₀ u → (∀ x : Fin (δ + 1) → L,
    ∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ, b ≠ 0 ∧ ∑ i, j (b i) * x i = 0) → I ≤ homogeneousSubmodule _ ℂ K →
  (K + e).choose e * K ≤ Module.finrank ℂ I * K + ρ * K ^ e → (δ + k₀ + ρ + 2) ^ c ≤ m → m ≤ K →
  (∀ P ∈ I, j.IsIntegralElem (j P * u * ψ ^ m)) → j.IsIntegralElem ψ
def auxDef_2806 : Prop := auxDef_3007 fun c D X _ t => ∀ Γ Y k B f, AuxNs5727 D Γ Y → (X + Y + k + 2) ^ c ≤ B → aux_sym_4509 D Γ 1 k f →
  (∀ l y, aux_sym_10258 D B (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
def auxDef_1968 : Prop := AuxNs1431 fun c D X => ∀ Γ Y k f, AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 k f → (∀ y, aux_sym_5458 D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
def auxDef_9209 : Prop := ∀ η > 0, auxDef_3007 fun c D X y₀ t => ∀ Γ Y k B (f : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → ℂ), AuxNs5727 D Γ Y →
  (X + Y + k + 2) ^ c ≤ B → (∀ i l, aux_sym_10258 D B (t i) l → AuxNs462 D l (f i l) ∧ ∀ γ ∈ Γ, ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l),
    f i (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f i l y) →
  (∀ l x, (∀ i, aux_sym_10258 D B (t i) (l i)) → auxDef_11276 D y₀ t η (B ^ c) l x → f 0 (l 0) x = f 1 (l 1) x) →
    ∃ u, aux_sym_4509 D Γ 1 k u ∧ ∀ i l, aux_sym_10258 D B (t i) l → Set.EqOn u (f i l) (aux_sym_4831 D (aux_sym_1372 l))
def auxDef_502 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => ∃ c : ℕ, ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → AuxNs173 B (aux_sym_9078.aux_sym_9136 M τ) →
  AuxNs173 ((B + N + 2) ^ c) (aux_sym_9078.aux_sym_9136 (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    AuxNs173 ((B + N + 2) ^ c) (Sum.elim (fun i => aux_sym_9078.aux_sym_9136 M (aux_sym_9078.complexDef_601 α τ) i ^ 2)
      fun i => ((aux_sym_9701 α).toBlocks₂₁ * τ + (aux_sym_9701 α).toBlocks₂₂).det * aux_sym_9078.aux_sym_9136 M τ i ^ 2)
def traceSubmoduleDef : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => ∃ c : ℕ, ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, ∀ (N : ℕ) (U : Set (aux_sym_9078.AuxNs196 g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ aux_sym_9078.aux_sym_822 τ * A.map Int.cast = A.map Int.cast * aux_sym_9078.aux_sym_822 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  aux_sym_9078.aux_sym_822 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → AuxNs173 ((N + 2) ^ c) (aux_sym_9078.aux_sym_9136 M τ)
def polyComplexCoeffDef_3 : Prop := ∀ m, ∃ c r : ℕ, 0 < r ∧ ∀ (β : aux_sym_5046 m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : aux_sym_5046 r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
def complexDef_68 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, auxDef_194 D₀ → AuxNs3581 D₀ → D₀.AuxNs199 D₀ t₀ → t₀ * t₀ = 1 →
  MatrixStruct4 D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ c p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ D ι X t Γ Y B α l, auxDef_194 D →
  D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι (fun _ => t₀) (fun _ => t) → AuxNs5727 D Γ Y → AuxNs2478 D B α → l * α = α * t → ∃ H φ ι' Γ', ∃ j : aux_sym_3583 H.n ℝ → ℂ,
    MatrixStruct4 D l H φ (aux_sym_816 (α * ι) c₀) ∧ matrixDef_334 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ aux_sym_8415 H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    AuxNs5727 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' ∧ aux_sym_3395 γ * l = l * aux_sym_3395 γ) ∧
    (∀ y ∈ H.X, j y ≠ 0 ∧ ∀ B', (aux_sym_5458 H B' y → aux_sym_5458 D ((X + B + B' + 2) ^ c) (aux_sym_816 φ y + aux_sym_816 (α * ι) c₀)) ∧
      (aux_sym_5458 D B' (aux_sym_816 φ y + aux_sym_816 (α * ι) c₀) → aux_sym_5458 H ((X + B + B' + 2) ^ c) y)) ∧ ∀ k f', aux_sym_4509 H Γ' 1 (q * k) f' ↔
        H.aux_sym_8435 f' ∧ ∃ f, aux_sym_4509 D Γ l (p * k) f ∧ ∀ y ∈ H.X, f' y = j y ^ k * f (aux_sym_816 φ y + aux_sym_816 (α * ι) c₀)
def auxDef_12462 : Prop := auxDef_9744 aux_sym_2857 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∃ fr : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → ℂ,
  (∀ B l x, (∀ i, aux_sym_10258 D B (t i) (l i)) → auxDef_11276 D y₀ t τ.2 B l x → AuxNs173 ((X + B + 2) ^ c) fun i => fr i (l i) x) ∧
  ∀ i B l, aux_sym_10258 D B (t i) l → (∀ y, aux_sym_816 l y = y → aux_sym_5458 D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.aux_sym_5807 3, AuxNs173 ((X + B + 2) ^ c)
      ![fr i (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) (aux_sym_47 γ y), D.aux_sym_9256 (aux_sym_364 D γ) y ^ τ.1 * fr i l y]) ∧
    ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : aux_sym_3583 D.n ℝ → Fin r → ℂ,
      Span D (aux_sym_4831 D (aux_sym_1372 l)) (aux_sym_4509 D (D.aux_sym_5807 M) l (τ.1 * k)) φ ∧ ∀ B', ∀ y, aux_sym_816 l y = y → aux_sym_5458 D B' y →
        AuxNs173 ((X + B + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ y)
def linIndepComplexDef_14 : Prop := auxDef_9744 aux_sym_2857 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.AuxStruct153 M w) z ∧
    ∀ l y, aux_sym_10258 D B (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D B y → z y ≠ 0 → AuxNs173 ((X + M + w + B + 2) ^ c) (z y)
def complexDef_314 (S : aux_sym_10109) : Prop := ∀ (D : AuxStruct54) M w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) Δ A B, aux_sym_6058 D → AuxNs79 D M w z Δ →
  Span D D.X (D.AuxStruct153 M w) z → AuxNs2084 D M (2 * w) A → (∀ y ∈ A, D.sd y = 0 ∧ AuxNs173 B (z y)) → aux_sym_4529 D M w ((S.C D).θ M) z
def complexDef_477 : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), 0 < k' → AuxNs188 X B k a b → ((∀ i, AuxNs188 X B' k' (b · i) c) → AuxNs188 X (B + k * B') (k * k') a c) ∧
    AuxNs188 X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ AuxNs188 X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, aux_sym_1830 B' d → AuxNs188 X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, AuxNs188 X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def aux_sym_7103 : Prop := ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [CharZero K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (π : A) (σ : Type) [DecidableEq σ] (m : ℕ) (T : (σ →₀ ℕ) → L →+ L), Irreducible π → T 0 = AddMonoidHom.id L →
  (∀ ν, ν.degree ≤ m → (∀ f g, T ν (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ν, T p.1 f * T p.2 g) ∧
    ∀ a, IsIntegral A (T ν (algebraMap A L a))) → ∀ f ν, ν.degree ≤ m → IsIntegral A f →
    IsIntegral A ((Module.finrank K L * algebraMap A L π) ^ (2 * ν.degree - 1) * T ν f)
def auxDef_14276 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : AuxStruct54) (X : ℕ), D.n ≤ n → auxDef_194 D → auxDef_194 D' → |(aux_sym_9261 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : AuxStruct54, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, aux_sym_8415 D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.AuxNs199 D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, auxDef_194 p.1 ∧ p.1.n = D.n ∧ aux_sym_8415 D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, aux_sym_2678 p.1 p.2 t' t → aux_sym_10258 D' B (t' 0) l' →
      aux_sym_816 l' y = y → aux_sym_5458 D' B y → ∃ l, aux_sym_10258 p.1 ((X + B + 2) ^ c) (t 0) l ∧ aux_sym_816 l (aux_sym_816 p.2 y) = aux_sym_816 p.2 y ∧
        aux_sym_5458 p.1 ((X + B + 2) ^ c) (aux_sym_816 p.2 y)) ∧ ∃ j, D'.aux_sym_8435 j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, AuxNs79 p.1 M w z Δ →
        (∀ i, D'.AuxStruct153 M (e * w) fun y => j y ^ w * z (aux_sym_816 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.AuxStruct153 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (aux_sym_816 p.2 y)
def complexLogFinsetDef_2 (S : aux_sym_10109) : Prop := ∀ D₀, AuxNs363 D₀ → ∀ n, ∃ (c : ℕ) (r : AuxStruct54 → ℕ → ℕ)
  (z : ∀ D M, aux_sym_3583 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, AuxNs79 D M w (z D M) ((X + 2) ^ c) ∧ aux_sym_4529 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AuxStruct121 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', auxDef_194 D' → aux_sym_8415 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ aux_sym_1830 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, aux_sym_8415 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.aux_sym_8435 j ∧ AuxNs21 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aux_sym_816 α y)) (z D' M')
def auxDef_12239 : Prop := aux_sym_5566.detDef_9 → aux_sym_5566.auxDef_3761 → aux_sym_5566.auxDef_10264 → aux_sym_5566.auxDef_11238 → aux_sym_5566.auxDef_10987 → aux_sym_5566.subringISupDef → auxDef_4023
def auxDef_8188 : Prop := E.aux_sym_8136 → aux_sym_5566.detDef_9 → aux_sym_5566.auxDef_3761 → aux_sym_5566.aux_sym_3096 → aux_sym_5566.aux_sym_8085 → aux_sym_5566.aux_sym_8087 → auxDef_4023 → AuxNs539 → auxDef_1415
def auxDef_2288 : Prop := E.aux_sym_8136 → aux_sym_5566.detDef_9 → aux_sym_5566.aux_sym_8087 → auxDef_4023 → auxDef_1415 → auxDef_2554
def auxDef_9604 : Prop := auxDef_11078 → auxDef_650
def auxDef_5609 : Prop := auxDef_11078 → AuxNs539 → auxDef_6114
def auxDef_7591 : Prop := aux_sym_5566.auxDef_5027 → auxDef_8152
def auxDef_14226 : Prop := auxDef_11078 → auxDef_6114 → auxDef_1437 → auxDef_650 → aux_sym_3402 → aux_sym_7290 → AuxNs539 → E.auxDef_6 → auxDef_10271
def auxDef_7088 : Prop := auxDef_11078 → auxDef_6114 → auxDef_1437 → auxDef_8152 → auxDef_10271 → auxDef_4593
def auxDef_2878 : Prop := auxDef_11078 → auxDef_11465 → AuxNs539 → auxDef_650 → auxDef_11092 → aux_sym_7290 → auxDef_1968 ∧ (auxDef_2554 → auxDef_2806)
def auxDef_12084 : Prop := auxDef_4023 → auxDef_2554 → auxDef_11465 → AuxNs539 → auxDef_10267 → auxDef_11092 → auxDef_11078 → auxDef_650 → aux_sym_3402 → aux_sym_7290 → auxDef_10271 → auxDef_4593 → complexDerivDistDef_12 → auxDef_12860 → auxDef_9209
def auxDef_2157 : Prop := auxDef_4023 → AuxNs539 → auxDef_11078 → complexDef_68
def auxDef_13145 : Prop := auxDef_4023 → auxDef_502 → traceSubmoduleDef → polyComplexCoeffDef_3 → complexDef_68 → auxDef_11465 → AuxNs539 → auxDef_11078 → auxDef_10271 → auxDef_8152 → auxDef_1968 → auxDef_2806 → auxDef_9209 → finrankSubmoduleComplexDef_6 → auxDef_3761 → auxDef_12462
def auxDef_7759 : Prop := auxDef_4023 → AuxNs539 → auxDef_11078 → auxDef_2806 → auxDef_9209 → auxDef_12462 → finrankSubmoduleComplexDef_6 → linIndepComplexDef_14
def auxDef_6946 : Prop := finrankDef_51 → auxDef_10148 → auxDef_8152 → ∀ S, complexDef_314 S
def auxDef_10150 : Prop := aux_sym_7103 → complexDef_494
def auxDef_6280 : Prop := ∀ S, auxDef_4593 → auxDef_2806 → linIndepComplexDef_14 → complexDef_314 S → auxDef_4220 S → complexDef_477 → auxDef_1899 → auxDef_11963 → detComplexLogDef → AuxNs3175 → auxDef_14276 → complexLogFinsetDef_2 S

end aux_sym_6671.aux_sym_10278
