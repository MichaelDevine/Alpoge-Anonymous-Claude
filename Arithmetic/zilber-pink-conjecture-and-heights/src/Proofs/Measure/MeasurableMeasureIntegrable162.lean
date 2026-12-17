import Proofs.Galois.GaloisMvpolyPoly2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open MeasureTheory Metric

section
variable (D : AuxStruct54)
def aux_decl_452 (y x : aux_sym_3583 D.n ℝ) : ℝ := aux_sym_8639 D y (x - y)
def aux_sym_7793 (x y : aux_sym_3583 D.n ℝ) : ℝ := aux_decl_156 D x * aux_decl_156 D y / ‖D.aux_sym_9256 (aux_sym_6806 D y) x‖ ^ 2
def aux_sym_3836 (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (y x : aux_sym_3583 D.n ℝ) : ℂ := f x * D.aux_sym_9256 (aux_sym_6806 D y) x ^ k / √(aux_decl_156 D y ^ k)
def aux_sym_10170 (g : aux_sym_5046 D.n ℝ) (x : aux_sym_3583 D.n ℝ) : ℂ := D.aux_sym_9256 (g.map ofReal) x
def AuxNs262 (t : aux_sym_5046 D.n ℝ) (y : aux_sym_3583 D.n ℝ) : Prop := aux_sym_4497 D t ∧ t * t = 1 ∧ t *ᵥ y = y ∧ y ∈ D.X
def complexDerivDef_8 (y : aux_sym_3583 D.n ℝ) (A : Set (aux_sym_3583 D.n ℝ)) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop :=
  ∃ φ, DifferentiableOn ℂ φ (D.co y '' A) ∧ ∀ x ∈ A, f x = φ (D.co y x)
end
def auxDef_10688 (P : ℕ → AuxStruct54 → Prop) : Prop := ∀ n, ∃ c : ℕ, 0 < c ∧ ∀ D : AuxStruct54, D.n ≤ n → P c D

def aux_sym_10769 : Prop := ∀ (D₁ D : AuxStruct54) g, aux_sym_10481 D₁ D g → Set.BijOn (g *ᵥ ·) D₁.X D.X ∧ (∀ y v, aux_sym_8639 D (g *ᵥ y) (g *ᵥ v) = aux_sym_8639 D₁ y v) ∧
  (∀ y x, D.co (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ D₁.co y x) ∧ (∀ f, D.aux_sym_8435 f ↔ D₁.aux_sym_8435 fun x => f (g *ᵥ x)) ∧
  ∃ j ∈ D₁.aux_sym_4913, (fun x => (j x)⁻¹) ∈ D₁.aux_sym_4913 ∧ (∀ x ∈ D₁.X, ‖j x‖ ^ 2 * aux_decl_156 D (g *ᵥ x) = aux_decl_156 D₁ x ∧ ∀ y ∈ D₁.X,
    D.aux_sym_9256 (aux_sym_6806 D (g *ᵥ y)) (g *ᵥ x) * j x * star (j y) = D₁.aux_sym_9256 (aux_sym_6806 D₁ y) x) ∧ ∀ h₁ h, h * g = g * h₁ → (aux_sym_4497 D h ↔ aux_sym_4497 D₁ h₁) ∧
      (h ∈ aux_sym_11009 D ↔ h₁ ∈ aux_sym_11009 D₁) ∧ (aux_sym_4497 D h → ∀ x ∈ D₁.X, aux_sym_10170 D h (g *ᵥ x) * j x = j (h₁ *ᵥ x) * aux_sym_10170 D₁ h₁ x)
def aux_sym_8323 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, (∀ f, D.aux_sym_8435 f ↔ complexDerivDef_8 D y D.X f) ∧ D.aux_sym_9256 (aux_sym_6806 D y) y = aux_decl_156 D y ∧ (∀ x ∈ D.X,
  D.aux_sym_9256 (aux_sym_6806 D y) x = star (D.aux_sym_9256 (aux_sym_6806 D x) y) ∧ D.aux_sym_9256 (aux_sym_6806 D y) x ≠ 0 ∧ aux_decl_452 D y x = aux_decl_452 D x y ∧ ∀ g, aux_sym_4497 D g →
    D.aux_sym_9256 (aux_sym_6806 D (g *ᵥ y)) (g *ᵥ x) * aux_sym_10170 D g x * star (aux_sym_10170 D g y) = D.aux_sym_9256 (aux_sym_6806 D y) x) ∧ ∀ θ : ℝ, ∀ x ∈ D.X,
      D.co y (NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ x) = exp (-(θ * I)) • D.co y x
def auxDef_144 : Prop := ∀ D : AuxStruct54, IsClosed (aux_sym_11009 D) ∧ (∀ x, NormedSpace.exp (ad D.L ℝ x) ∈ aux_sym_11009 D) ∧
  (∀ g ∈ aux_sym_11009 D, aux_sym_4497 D g ∧ g⁻¹ ∈ aux_sym_11009 D ∧ ∀ h ∈ aux_sym_11009 D, g * h ∈ aux_sym_11009 D) ∧
  (∀ O ∈ nhds 0, (fun x => NormedSpace.exp (ad D.L ℝ x)) '' O ∈ nhdsWithin 1 {g | N.AuxNs120 D g}) ∧ ∀ y ∈ D.X,
    (∀ R, IsCompact {g ∈ aux_sym_11009 D | aux_decl_452 D y (g *ᵥ y) ≤ R}) ∧ IsPreconnected {g ∈ aux_sym_11009 D | g *ᵥ y = y} ∧
    (∀ x ∈ D.X, ∃ v ∈ D.pp y, x = NormedSpace.exp (ad D.L ℝ v) *ᵥ y ∧ ∀ t, aux_sym_4497 D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v) ∧
    ∀ t, AuxNs262 D t y → ∀ O ∈ nhds (1 : aux_sym_5046 D.n ℝ), ∀ᶠ l in nhds t, N.AuxNs120 D l → l * l = 1 → ∃ u ∈ aux_sym_11009 D ∩ O, l * u = u * t
def AuxNs1720 : Prop := auxDef_10688 fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < aux_sym_7793 D x y ∧ aux_sym_7793 D x y * (1 + aux_decl_452 D y x / c) ≤ 1 ∧
  1 ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ c ∧ (∀ v, aux_sym_8639 D x v ≤ (1 + √(aux_decl_452 D y x)) ^ c * aux_sym_8639 D y v) ∧
  (∀ T : ℝ, (∀ v, aux_sym_8639 D x v ≤ T * aux_sym_8639 D y v) → 0 ≤ T → aux_decl_452 D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (aux_decl_452 D y x) ∧ aux_sym_8639 D y y ≤ c ∧
  ∀ v w, aux_sym_8639 D y (ad D.L ℝ v *ᵥ w) ≤ aux_sym_8639 D y v * aux_sym_8639 D y w ∧ (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w) ^ 2 ≤ aux_sym_8639 D y v * aux_sym_8639 D y w
structure AuxStruct76 (c : ℕ) (D : AuxStruct54) (t : aux_sym_5046 D.n ℝ) (y : aux_sym_3583 D.n ℝ) {d : ℕ} (β : (Fin d → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ)
    (χ : (Fin d → ℂ) → aux_sym_3583 D.n ℝ) : Prop where
  aux_sym_4391 : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ
  pt : ∀ a ∈ ball 0 1, χ a ∈ aux_sym_4831 D t ∧ D.co y (χ a) = β a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ^ 2 ≤ c * aux_decl_452 D (χ a) (χ b) ∧
    aux_decl_452 D (χ a) (χ b) ≤ ‖a - b‖ ^ 2
  aux_sym_1139 : χ 0 = y ∧ ∀ x ∈ aux_sym_4831 D t, c * aux_decl_452 D y x < 1 → x ∈ χ '' ball 0 1
  aux_sym_2786 : ∀ a ∈ ball 0 1, χ (-a) = N.aux_sym_5344 D y *ᵥ χ a
def auxDef_11313 : Prop := auxDef_10688 fun c D => ∀ t y, AuxNs262 D t y → ∃ d ≤ aux_decl_190 D, (t = 1 → d = aux_decl_190 D) ∧ ∃ β χ, AuxStruct76 c D t y (d := d) β χ
def finsetCardDef_78 : Prop := ∀ n (Q : aux_sym_5046 n ℝ) (R : ℝ) (s : Finset (aux_sym_3583 n ℝ)), Q.PosDef → 0 ≤ R → (∀ v ∈ s, v ⬝ᵥ Q *ᵥ v ≤ R ^ 2 ∧
  ∀ w ∈ s, v ≠ w → 1 ≤ (v - w) ⬝ᵥ Q *ᵥ (v - w)) → (s.card : ℝ) ≤ (2 * R + 1) ^ n
def auxDef_4853 : Prop := aux_sym_8323 → AuxNs1720 → auxDef_11313 → auxDef_11092
def auxDef_7120 : Prop := auxDef_10688 fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (aux_sym_3583 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ aux_decl_452 D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ aux_decl_452 D y y') →
    ∑ y ∈ s, √(aux_sym_7793 D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
def auxDef_5726 : Prop := aux_sym_8323 → AuxNs1720 → finsetCardDef_78 → auxDef_7120
def auxDef_4082 : Prop := AuxNs1431 fun c D X => ∀ (M Z : ℕ) y, AuxNs5263 D Z y → (∃ P : aux_sym_5527 D.n, ∀ i, aux_sym_8639 D y (aux_sym_8218 (aux_sym_7755 (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.aux_sym_5807 M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * aux_decl_452 D y (aux_sym_47 γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + aux_decl_452 D y (aux_sym_47 γ y)) ^ c
def auxDef_3163 : Prop := aux_sym_8323 → AuxNs1720 → auxDef_7120 → auxDef_4082 → aux_sym_7290

abbrev aux_sym_6047 (n : ℕ) := Fin n → Fin n → ℝ
def measureDef (D : AuxStruct54) (ν : Measure (aux_sym_6047 D.n)) : Prop := ν (aux_sym_11009 D)ᶜ = 0 ∧ (∀ h ∈ aux_sym_11009 D, ν.map (fun g => (h * of g : aux_sym_5046 D.n ℝ)) = ν) ∧
  ∀ r > 0, 0 < ν {g | aux_decl_452 D D.y₀ (of g *ᵥ D.y₀) ≤ r} ∧ ν {g | aux_decl_452 D D.y₀ (of g *ᵥ D.y₀) ≤ r} < ⊤
def auxDef_4686 : Prop := auxDef_144 → ∀ D, ∃ ν, measureDef D ν
def auxDef_3462 : Prop := ∀ D ν, measureDef D ν → ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c,
  let w := fun g : aux_sym_6047 D.n => aux_decl_156 D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ C * ∫ g, w g ∂ν ∧
    ∫ g in {g | R ≤ k * aux_decl_452 D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ ε * ∫ g, w g ∂ν
def auxDef_12447 : Prop := aux_sym_8323 → auxDef_144 → AuxNs1720 → finsetCardDef_78 → auxDef_3462
def AuxNs3054 : Prop := ∀ (e : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ Ψ : (Fin e → ℂ) → ℂ, (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ ε
def aux_sym_10369 (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℝ) : Prop := (∀ i, AuxNs262 D (t i) D.y₀) ∧ ∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0
def eventuallyNhdsSumDef : Prop := ∀ D t, aux_sym_10369 D t → ∃ C : ℝ, ∀ᶠ u in nhds (1 : Fin 2 → aux_sym_5046 D.n ℝ), (∀ i, u i ∈ aux_sym_11009 D) → ∃ x,
  (∀ i, x ∈ (u i *ᵥ ·) '' aux_sym_4831 D (t i)) ∧ aux_decl_452 D D.y₀ x ≤ C * ∑ i, aux_decl_452 D D.y₀ (u i *ᵥ D.y₀)
def aux_decl_752 (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℝ) (η : ℝ) (k : ℕ)
    (P : ∀ {ι : Type}, (ι → aux_sym_5046 D.n ℝ) → (ι → aux_sym_3583 D.n ℝ → ℂ) → aux_sym_3583 D.n ℝ → Prop) (r : ℝ) : Prop :=
  ∀ Ω (ι : Type) s l K (f : ι → aux_sym_3583 D.n ℝ → ℂ), AuxStruct113 D t Ω η (1 / k) s l K →
    (∀ a, D.aux_sym_8435 (f a) ∧ ∀ y ∈ aux_sym_4831 D (l a), aux_sym_2804 D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∀ y ∈ D.X, (∀ x, aux_sym_995 D r x y → x ∈ Ω) → P l f y
def normDef_42 : Prop := ∀ D t η, aux_sym_10369 D t → 0 < η → ∀ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, aux_decl_752 D t η k (fun l f y => ∀ a b,
  ∀ x ∈ aux_sym_4831 D (l a), ∀ x' ∈ aux_sym_4831 D (l b), k ^ 2 * aux_decl_452 D y x ≤ C → k ^ 2 * aux_decl_452 D y x' ≤ C →
    ‖aux_sym_3836 D k (f a) y x - aux_sym_3836 D k (f b) y x'‖ ≤ ε) 0
def auxDef_13085 : Prop := aux_sym_10769 → aux_sym_8323 → auxDef_144 → AuxNs1720 → auxDef_11313 → eventuallyNhdsSumDef → normDef_42
def auxDef_12188 : Prop := ∀ D t η, aux_sym_10369 D t → 0 < η → ∀ R : ℝ, ∃ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, aux_decl_752 D t η k (fun l f y => ∃ φ,
  complexDerivDef_8 D y {x ∈ D.X | k * aux_decl_452 D y x < R} φ ∧ ∀ x ∈ D.X, k * aux_decl_452 D y x < R → ‖φ x‖ ≤ C ∧
    ∀ a, x ∈ aux_sym_4831 D (l a) → ‖aux_sym_3836 D k (f a) y x - φ x‖ ≤ ε) 1
def auxDef_5958 : Prop := aux_sym_10769 → aux_sym_8323 → auxDef_144 → AuxNs1720 → auxDef_11313 → AuxNs3054 → normDef_42 → auxDef_12188
def auxDef_3720 : Prop := ∀ D : AuxStruct54, ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c, ∀ Φ : aux_sym_6047 D.n → ℂ, Measurable Φ → (∀ g, ‖Φ g‖ ≤ 1) →
  ∃ u, D.aux_sym_8435 u ∧ ∀ h ∈ aux_sym_11009 D, aux_sym_2804 D k u (h *ᵥ D.y₀) ≤ C ∧
    ((∀ g ∈ aux_sym_11009 D, Φ (h * g : aux_sym_5046 D.n ℝ) = Φ g) → ∀ y ∈ D.X, u (h *ᵥ y) = aux_sym_10170 D h y ^ k * u y) ∧ ∀ φ (δ : ℝ),
      complexDerivDef_8 D D.y₀ {x ∈ D.X | k * aux_decl_452 D D.y₀ x < R} φ → (∀ g ∈ aux_sym_11009 D, k * aux_decl_452 D D.y₀ (g *ᵥ D.y₀) < R →
        ‖Φ (h * g : aux_sym_5046 D.n ℝ) * aux_sym_10170 D g D.y₀ ^ k - φ (g *ᵥ D.y₀)‖ ≤ δ) →
      ‖u (h *ᵥ D.y₀) / aux_sym_10170 D h D.y₀ ^ k - φ D.y₀‖ ≤ δ + ε * (1 + ‖φ D.y₀‖)
def auxDef_4168 : Prop := aux_sym_8323 → auxDef_144 → AuxNs1720 → auxDef_4686 → auxDef_3462 → auxDef_3720
def auxDef_377 : Prop := aux_sym_10769 → aux_sym_8323 → auxDef_144 → AuxNs1720 → auxDef_11313 → auxDef_12188 → auxDef_3720 → auxDef_10267

def aux_sym_1573 {n j : ℕ} (Q : aux_sym_5046 n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) : ℝ := (Bᵀ * Q * B).det
def auxDef_879 : Prop := ∀ n j (Q S : aux_sym_5046 n ℝ) (B : Matrix (Fin n) (Fin j) ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  aux_sym_1573 Q B ^ 2 ≤ aux_sym_1573 (Q * S) B * aux_sym_1573 (Q * S⁻¹) B ∧ (aux_sym_1573 (Q * S) B * aux_sym_1573 (Q * S⁻¹) B ≤ aux_sym_1573 Q B ^ 2 → ∃ A : aux_sym_5046 j ℝ, S * B = B * A)
def aux_sym_9945 {n : ℕ} (Q : aux_sym_5046 n ℝ) (j : ℕ) : ℝ := ⨅ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j}, aux_sym_1573 Q (B.1.map Int.cast)
def AuxNs2769 : Prop := ∀ n, ∃ c : ℝ, 1 ≤ c ∧ ∀ Q : aux_sym_5046 n ℝ, Q.PosDef → ∃ (P : aux_sym_5527 n) (χ : Fin n → ℝ), Monotone χ ∧
  aux_sym_9078.aux_sym_7418 c⁻¹ ((aux_sym_9078.matrixDef_73 P.1)ᵀ * Q * aux_sym_9078.matrixDef_73 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * aux_sym_9945 Q j ∧
    aux_sym_9945 Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : aux_sym_5046 n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → aux_sym_9945 Q' j ≤ T ^ j * aux_sym_9945 Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        aux_sym_9945 Q' j = aux_sym_1573 Q' ((aux_sym_9078.matrixDef_73 P.1).submatrix id (Fin.castLE h)))
def auxDef_9143 : Prop := ∀ (D : AuxStruct54) (t P : aux_sym_5046 D.n ℝ), AuxNs262 D t D.y₀ → (∀ W : Submodule ℝ (aux_sym_3583 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧
  x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P * P = P →
  (∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P) → ∀ c d β χ, AuxStruct76 c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧
    0 < η ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * aux_sym_9261 D.L ℝ * B = 0 → (∃ A : aux_sym_5046 j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, aux_sym_1573 (D.aux_sym_6532 (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * aux_sym_1573 (D.aux_sym_6532 D.y₀) B ^ (-s : ℝ)
def auxDef_11097 : Prop := auxDef_144 → auxDef_879 → auxDef_9143
def submoduleDef_31 : Prop := AuxNs1431 fun c D X => IsField (Algebra.adjoin ℚ (auxDef_2239 D)) ∧ ∃ S : Set (aux_sym_5046 D.n ℤ),
  (Submodule.span ℚ (aux_sym_7836.aux_sym_3395 '' S) : Set (aux_sym_5046 D.n ℚ)) = auxDef_2239 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    aux_sym_8639 D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * aux_sym_8639 D y v
def auxDef_8866 : Prop := aux_sym_10769 → aux_sym_8323 → auxDef_144 → AuxNs1720 → auxDef_11313 → AuxNs2769 → auxDef_9143 → submoduleDef_31 → aux_sym_3402

end aux_sym_6671.aux_sym_10278
