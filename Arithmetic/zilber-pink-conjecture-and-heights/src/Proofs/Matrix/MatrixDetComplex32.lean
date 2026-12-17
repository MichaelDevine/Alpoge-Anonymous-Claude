import Proofs.Scheme.SchemeIntermediateFieldNumberField5
import Proofs.MvPolynomial.MvpolyMatrixComplex32

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N
open Matrix Complex Filter Topology aux_sym_6671.AuxStruct54
variable (D : AuxStruct54)

def aux_sym_1028 (R : Type) [CommRing R] (x x' : aux_sym_3583 D.n R) : aux_sym_3583 D.n R := ad D.L R x *ᵥ x'
def AuxNs120 {R : Type} [CommRing R] (g : aux_sym_5046 D.n R) : Prop := IsUnit g.det ∧ ∀ x, g * ad D.L R x = ad D.L R (g *ᵥ x) * g
def complexDef_122 (g : aux_sym_5046 D.n ℂ) (x y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ D.aux_sym_68 y *ᵥ (aux_sym_135 y - g *ᵥ aux_sym_135 x) = aux_sym_135 y - g *ᵥ aux_sym_135 x
def aux_sym_5344 (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2
abbrev aux_sym_6047 (n : ℕ) := Fin n → Fin n → ℂ

def aux_sym_8136 : Prop := ∀ D : AuxStruct54, (∀ y₁ ∈ D.X, ContinuousOn (D.co y₁) D.X ∧ ∀ y ∈ D.X, D.pm y₁ *ᵥ D.co y₁ y = D.co y₁ y ∧
    D.aux_sym_1065 (D.co y₁ y) y₁ y ∧ (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 ∧
    ∀ O ∈ 𝓝[D.X] y, D.co y₁ '' O ∈ 𝓝[{ξ | D.pm y₁ *ᵥ ξ = ξ}] D.co y₁ y) ∧
  ∀ Z : aux_sym_3583 D.n ℝ, AuxNs120 D (NormedSpace.exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, NormedSpace.exp (ad D.L ℝ Z) *ᵥ y ∈ D.X
def auxDef_11238 : Prop := ∀ D : AuxStruct54, (∀ Z, ad D.L ℂ Z ^ 3 = 0 → AuxNs120 D (D.e2 Z)) ∧
  (∀ (a : D.AuxNs3719) z z', D.e2 (a.aux_sym_4347 (z + z')) = D.e2 (a.aux_sym_4347 z) * D.e2 (a.aux_sym_4347 z')) ∧ ∀ x ∈ D.X, AuxNs120 D (aux_sym_5344 D x) ∧
    (∀ ξ, D.pm x *ᵥ ξ = ξ → ad D.L ℂ ξ ^ 3 = 0) ∧
    (∀ v : aux_sym_5046 D.n ℝ, D.AuxNs5301 (v.map ofReal) x → v * ad D.L ℝ x = ad D.L ℝ x * v) ∧ ∀ g y, AuxNs120 D g → complexDef_122 D g x y →
      (∀ y', complexDef_122 D g x y' → y' = y) ∧ (∀ g' y', AuxNs120 D g' → (complexDef_122 D g' y y' ↔ complexDef_122 D (g' * g) x y')) ∧
      ∀ v, D.AuxNs5301 v y ↔ D.AuxNs5301 (g⁻¹ * v * g) x
def auxDef_13518 : Prop := ∀ D : AuxStruct54, ∀ y₀ ∈ D.X, ∀ y₁ ∈ D.X, ∃ Φ : aux_sym_6047 D.n → aux_sym_3583 D.n ℂ, AnalyticAt ℂ Φ (1 : aux_sym_5046 D.n ℂ) ∧
  (∀ Z, y₀ = y₁ → fderiv ℂ Φ (1 : aux_sym_5046 D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z) ∧ ∀ O ∈ 𝓝[D.X] y₁,
    ∀ᶠ g in 𝓝 (1 : aux_sym_5046 D.n ℂ), AuxNs120 D g → ∃ y ∈ O, complexDef_122 D g y₁ y ∧ D.co y₀ y = Φ g
def auxDef_2633 : Prop := aux_sym_8136 → auxDef_11238 → auxDef_13518
def complexDef_172 : Prop := ∀ (D : AuxStruct54) (a : D.AuxNs3719), ∀ x₀ ∈ D.X, ∃ (k : ℕ) (ξ : Fin k → aux_sym_3583 D.n ℂ), (∀ i, D.pm x₀ *ᵥ ξ i = ξ i) ∧
  (∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.X] x₀, ∃ p ∈ O,
    complexDef_122 D (D.e2 (a.aux_sym_4347 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x) ∧
  ∃ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ p ∈ O, ∀ p' ∈ O, ∀ x,
    complexDef_122 D (D.e2 (a.aux_sym_4347 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x → complexDef_122 D (D.e2 (a.aux_sym_4347 p'.1) * D.e2 (∑ i, p'.2 i • ξ i)) x₀ x → p = p'
def auxDef_4643 : Prop := aux_sym_8136 → auxDef_11238 → auxDef_13518 → complexDef_172
def auxDef_9224 {D : AuxStruct54} (a : D.AuxNs3719) (B : ℝ) : Set (aux_sym_3583 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ a.K,
  D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def aux_sym_10117 : Prop := ∀ (D : AuxStruct54) (a : D.AuxNs3719), ∃ B, a.set ⊆ auxDef_9224 a B
def auxDef_4130 : Prop := auxDef_13075 fun D M κ _ θ => ∀ a : D.AuxNs3719, ∀ x₀ ∈ a.K, ∃ η : ℝ, 0 < η ∧
  ∃ Θ : (Fin a.m → ℂ) × aux_sym_3583 D.n ℂ → κ → ℂ, AnalyticOnNhd ℂ Θ (Metric.ball 0 (Real.exp (Real.pi * η / M)) ×ˢ
    Metric.ball (D.co D.y₀ x₀) η) ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.aux_sym_1065 (a.aux_sym_4347 z) x y →
      aux_sym_9078.aux_sym_5591 (Θ (fun j => aux_sym_9078.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
def aux_decl_763 : Prop := aux_sym_9078.AuxNs20.mvpolyComplexAnalyticDef_3 → aux_sym_9078.F.aux_sym_8323 → auxDef_11238 → auxDef_13518 → complexDef_172 → aux_sym_10117 → auxDef_4130 → auxDef_12337

def auxDef_6181 : Prop := ∀ (ι A : Type) [Fintype ι] (𝒰 : Ultrafilter A) (l : A → ι → ℝ), ∃ (a : ι → ℤ) (φ : A → ι → ℝ) (C : ℝ),
  (∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - φ y i| ≤ C) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∀ y, ∑ i, m i * φ y i = 0) ∧
    (0 < ∑ i, m i * a i → Tendsto (fun y => ∑ i, m i * φ y i) (𝒰 : Filter A) atTop)
structure aux_sym_6440 (W : ℤ → aux_sym_5898 D.n) : Prop where
  anti : Antitone W
  aux_sym_1207 : ∃ b, W b = ⊥ ∧ W (-b) = ⊤
  aux_sym_1028 : ∀ b c, ∀ x ∈ W b, ∀ x' ∈ W c, aux_sym_1028 D ℚ x x' ∈ W (b + c)
  dual : ∀ b x, x ∈ W (-b) ↔ ∀ x' ∈ W (b + 1), x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x' = 0
structure AuxNs4126 (W : ℤ → aux_sym_5898 D.n) (y H : aux_sym_3583 D.n ℝ) (f : ℤ →₀ aux_sym_3583 D.n ℝ) : Prop where
  mem : y ∈ D.X ∧ H ∈ D.pp y
  aux_sym_8744 : ∀ b, ∀ x ∈ aux_sym_4713 (W b), aux_sym_1028 D ℝ H x - (b : ℝ) • x ∈ aux_sym_4713 (W (b + 1))
  cmp : (f.sum fun _ x => x) = y ∧ ∀ b, aux_sym_1028 D ℝ H (f b) = (b : ℝ) • f b
def auxDef_2600 : Prop := ∀ (D : AuxStruct54) P (c : ℝ) (𝒰 : Ultrafilter (aux_sym_3583 D.n ℝ)), 0 < c → (∀ᶠ y in (𝒰 : Filter _), D.aux_sym_22 P c y) →
  ∃ W y₁ H f, aux_sym_6440 D W ∧ AuxNs4126 D W y₁ H f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in (𝒰 : Filter _), ∃ Z ∈ aux_sym_4713 (W 0), ‖Z‖ < ε ∧
    ∃ φ : ℤ → ℝ, MonotoneOn φ (insert 0 f.support) ∧ (∀ b, φ (-b) = -φ b) ∧
      y = NormedSpace.exp (ad D.L ℝ Z) *ᵥ f.sum fun b x => Real.exp (φ b) • x
def auxDef_7687 : Prop := aux_sym_9078.AuxNs238 → aux_sym_8136 → auxDef_11238 → auxDef_13518 → auxDef_6181 → auxDef_2600
structure AuxNs4960 (y : aux_sym_3583 D.n ℝ) {ι : Type} [Fintype ι] (e : ι → aux_sym_3583 D.n ℝ) : Prop where
  aux_sym_1126 : ∀ i j, aux_sym_1028 D ℝ (e i) (e j) = 0 ∧ (i ≠ j → aux_sym_1028 D ℝ (e i) (aux_sym_5344 D y *ᵥ e j) = 0)
  aux_sym_5108 : ∀ i, aux_sym_1028 D ℝ (y - ∑ j, (e j + aux_sym_5344 D y *ᵥ e j)) (e i) = 0
  sl2 : ∀ i, aux_sym_1028 D ℝ (aux_sym_1028 D ℝ (e i) (aux_sym_5344 D y *ᵥ e i)) (e i) = -(2 : ℝ)⁻¹ • e i
  nil : ∀ s t : Finset ι, Disjoint s t → ad D.L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, aux_sym_5344 D y *ᵥ e i) ^ 3 = 0
def auxDef_10148 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, ∀ H ∈ D.pp y, ∃ (r : ℕ) (e : Fin r → aux_sym_3583 D.n ℝ) (l : Fin r → ℝ), StrictAnti l ∧
  (∀ i, 0 < l i ∧ e i ≠ 0) ∧ AuxNs4960 D y e ∧ H = ∑ i, (-2 * l i) • aux_sym_1028 D ℝ (e i) (aux_sym_5344 D y *ᵥ e i)
def sumDef_87 : Prop := ∀ (D : AuxStruct54) (ι : Type) [Fintype ι] (e : ι → aux_sym_3583 D.n ℝ), ∀ y ∈ D.X, AuxNs4960 D y e →
  ∀ (m : ι → ℝ) x, x ≠ 0 → (∀ i, aux_sym_1028 D ℝ ((-4 : ℝ) • aux_sym_1028 D ℝ (e i) (aux_sym_5344 D y *ᵥ e i)) x = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, (∃ k : ℤ, m i = k) ∧ (m i < 0 → aux_sym_1028 D ℝ (e i) x ≠ 0)
def auxDef_768 : Prop := ∀ (D : AuxStruct54) (ι : Type) [Fintype ι] (e : ι → aux_sym_3583 D.n ℝ) (t : ι → ℝ), ∀ y ∈ D.X, AuxNs4960 D y e →
  (∀ i, 0 < t i) → D.aux_sym_1065 (I • aux_sym_135 (∑ i, (-2 * (t i - 1)) • e i)) y
    (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • aux_sym_5344 D y *ᵥ e i))
def top {D : AuxStruct54} (f : ℤ →₀ aux_sym_3583 D.n ℝ) (b : ℤ) : aux_sym_3583 D.n ℝ := f.sum fun c x => if b ≤ c then (-2 : ℝ) • x else 0
def auxDef_2938 : Prop := ∀ (D : AuxStruct54) W y H f, aux_sym_6440 D W → AuxNs4126 D W y H f → ∃ (U : ℤ → aux_sym_5898 D.n) (η : ℝ), 0 < η ∧ Antitone U ∧
  (∀ x ∈ U 1, ∀ x' ∈ U 1, aux_sym_1028 D ℚ x x' = 0 ∧ ∀ x'' ∈ U 1, ad D.L ℚ x * ad D.L ℚ x' * ad D.L ℚ x'' = 0) ∧
  (∀ b, 0 < b → top f b ∈ aux_sym_4713 (U b) ∧ ∀ z ∈ W 0, ∀ x ∈ U b, aux_sym_1028 D ℚ z x ∈ U b) ∧ ∀ Y ∈ PointedCone.hull ℝ
    {N | ∃ b, 0 < b ∧ N ∈ aux_sym_4713 (U b) ∧ ‖N - top f b‖ < η}, ∀ Y' ∈ aux_sym_4713 (U 1), ‖Y'‖ < η → ∃ y', D.aux_sym_1065 (I • aux_sym_135 (Y + Y')) y y'
def auxDef_3436 : Prop := auxDef_11238 → auxDef_10148 → sumDef_87 → auxDef_768 → auxDef_2938
def auxDef_7580 : Prop := aux_sym_8136 → auxDef_11238 → auxDef_13518 → auxDef_2600 → auxDef_10148 → auxDef_768 → auxDef_2938 → ∀ (D : AuxStruct54) P (c : ℝ), 0 < c →
  ∃ (𝒞 : Set D.AuxNs3719) (B : ℝ), 𝒞.Finite ∧ ∀ y, D.aux_sym_22 P c y → ∃ a ∈ 𝒞, y ∈ auxDef_9224 a B

def auxDef_10730 : Prop := ∀ (n : ℕ) (s : Set (Fin n)) (R : ℝ) (f : (Fin n → ℂ) → ℂ),
  DifferentiableOn ℂ f {q ∈ Metric.ball 0 R | ∀ j ∈ s, q j ≠ 0} →
  (∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → ∀ j ∈ s, Tendsto (fun w => w * f (Function.update q j w)) (𝓝[≠] 0) (𝓝 0)) →
  ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 R) ∧ ∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → F q = f q

end aux_sym_6671.N
