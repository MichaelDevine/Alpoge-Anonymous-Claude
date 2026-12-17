import Proofs.Measure.MeasurableMeasureIntegralDefs12
import Proofs.MvPolynomial.MvpolyPolyMatrix84

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open Metric Filter Topology

def aux_sym_3459 {n : ℕ} (v : aux_sym_3583 n ℤ) : aux_sym_3583 n ℝ := aux_sym_8218 (aux_sym_7755 v)
def auxDef_961 : Prop := ∀ n, ∃ c : ℕ, ∀ (B : ℕ) (R : Set (aux_sym_3583 n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → aux_sym_3583 n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : aux_sym_3583 n ℝ, (∀ r ∈ R, aux_sym_3459 r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => aux_sym_3459 (v j))) ∧ ∀ K : aux_sym_5046 n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : aux_sym_3583 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
def auxDef_4396 : Prop := auxDef_10688 fun c D => ∀ x ∈ D.X, ∀ v, c * aux_decl_452 D x v ≤ 1 → ∃ x' ∈ D.X, aux_decl_452 D x x' ≤ c * aux_decl_452 D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
def auxDef_12449 : Prop := AuxNs1720 → auxDef_4082 → auxDef_961 → auxDef_4396 → auxDef_11465
def aux_decl_950 : Prop := AuxNs1720 → auxDef_4082 → AuxNs539

def sumDef_224 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c₀ : ℕ, ∀ C : ℕ, ∃ e : Fin c₀ → ℕ, ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
def aux_sym_7879 {n : ℕ} (P : aux_sym_5527 n) (a : Fin n → ℤ) (b : ℤ) : aux_sym_5898 n := Submodule.span ℚ ((fun i => aux_sym_7755 (P.1ᵀ i)) '' {i | b ≤ a i})
structure aux_sym_4990 (D : AuxStruct54) (T C : ℕ) (y y₁ h : aux_sym_3583 D.n ℝ) : Prop where
  pt : 2 ≤ T ∧ AuxNs5263 D T y₁ ∧ h ∈ D.pp y₁ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁
  aux_sym_4638 : ∃ (P : aux_sym_5527 D.n) (a : Fin D.n → ℤ) (ψ : ℤ → ℝ), N.aux_sym_6440 D (aux_sym_7879 P a) ∧ (∀ i, aux_sym_8639 D y₁ (aux_sym_3459 (P.1ᵀ i)) ≤ T ∧
    ad D.L ℝ h *ᵥ aux_sym_3459 (P.1ᵀ i) - ψ (a i) • aux_sym_3459 (P.1ᵀ i) ∈ aux_sym_4713 (aux_sym_7879 P a (a i + 1))) ∧ ψ 0 = 0 ∧
    ∀ b ∈ insert 0 (Set.range a), ∀ c ∈ insert 0 (Set.range a), c < b → C * Real.log T ≤ ψ b - ψ c
def finsetCardDef_81 : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, AuxNs1431 fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, aux_sym_4990 D T C y y₁ h
def auxDef_2841 : Prop := AuxNs1720 → sumDef_224 → finsetCardDef_81
def auxDef_11918 : Prop := auxDef_10688 fun c D => ∀ T C y y₁ h t, c ≤ C → aux_sym_4990 D T C y y₁ h → aux_sym_4497 D (aux_sym_1372 t) → matrixDef_334 T t → aux_sym_816 t y = y → aux_sym_816 t h = h
def submoduleLogISupDef : Prop := auxDef_10688 fun c D => ∀ T C y y₁ h s τ κ, 0 < C → aux_sym_4990 D T C y y₁ h → Lie.AuxStruct153 D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (aux_sym_3583 D.n ℤ), (∀ v ∈ S, aux_sym_8639 D y₁ (aux_sym_3459 v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (aux_sym_3459 '' S)) ∧
  (∃ b : D.AuxNs3719, aux_sym_10665.SubmoduleStruct6 b y₁ (∑ j, κ j) ∧ ∀ j, aux_sym_8639 D y₁ (aux_sym_3459 (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → aux_sym_4497 D (aux_sym_1372 t) → t * t = 1 → matrixDef_334 T t →
    aux_sym_816 t y₁ = y₁ → aux_sym_816 t h = h → ∃ (a : D.AuxNs3719) (j : Fin a.m), aux_sym_816 t (aux_sym_3459 (a.N j)) = aux_sym_3459 (a.N j) ∧ T ^ C * aux_sym_8639 D y (aux_sym_3459 (a.N j)) ≤ T ^ c
def auxDef_7007 : Prop := AuxNs1720 → auxDef_961 → submoduleLogISupDef
def auxDef_2898 : Prop := finsetCardDef_81 → auxDef_11918 → submoduleLogISupDef → auxDef_11078
def auxDef_13186 : Prop := AuxNs1720 → finsetCardDef_78 → finsetCardDef_81 → auxDef_4962
def auxDef_5048 : Prop := AuxNs1431 fun c D X => ∀ B l y, D.AuxNs199 D l → matrixDef_334 B l → y ∈ aux_sym_4831 D (aux_sym_1372 l) → ∃ y₁ ∈ aux_sym_4831 D (aux_sym_1372 l),
  AuxNs5263 D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, AuxNs5263 D Z y → aux_decl_452 D y₁ y ≤ (X + B + Z + 2) ^ c
def auxDef_11784 : Prop := AuxNs1720 → finsetCardDef_81 → auxDef_11918 → auxDef_5048

def complexDerivTendstoDef : Prop := ∀ (F : ℂ → ℂ) (s p M : ℝ), 0 < s → 0 < p → DifferentiableOn ℂ F {z | -2 * s < z.im} →
  (∀ z, -2 * s < z.im → F (z + p) = F z) → (∀ z : ℂ, z.im = -s → ‖F z‖ ≤ M) → Tendsto F (comap im atTop) (𝓝 0) →
    ‖F 0‖ ≤ M * Real.exp (-(2 * Real.pi * s / p))
def auxDef_8298 : Prop := auxDef_10688 fun c D => ∀ (a : D.AuxNs3719) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * aux_sym_8639 D y (aux_sym_3459 (a.N j)) ≤ 1 →
  ∃ (β : ℂ → aux_sym_3583 D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.aux_sym_8435 f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.aux_sym_1065 (a.aux_sym_4347 (Pi.single j z)) y (β z) ∧ aux_decl_156 D (β z) * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 (Pi.single j z))) y‖ ^ 2 = p z.im * aux_decl_156 D y
def auxDef_13988 : Prop := aux_sym_8323 → AuxNs1720 → auxDef_11313 → auxDef_8298
def auxDef_9212 : Prop := aux_sym_10769 → finsetCardDef_81 → auxDef_11918 → submoduleLogISupDef → complexDerivTendstoDef → auxDef_8298 → auxDef_650

def auxDef_12685 : Prop := auxDef_10688 fun c D => ∀ T y y₁ h M, aux_sym_4990 D T c y y₁ h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.AuxStruct153 M c E ∧
  1 ≤ aux_sym_2804 D c E y * √(aux_sym_7793 D y y₁ ^ c) ∧ ∀ Z x, AuxNs5263 D Z x → aux_sym_2804 D c E x ≤ (T + Z) ^ c ^ 2
def submoduleNormExpDef : Prop := ∀ (D : AuxStruct54) y h s τ κ (m : ℕ) (W : Submodule ℝ ((Fin m → Fin D.n) → ℝ)) (χ : ℝ), y ∈ D.X →
  Lie.AuxStruct153 D.L y h (s := s) τ κ → (∀ w ∈ W, aux_sym_10665.G.matrixLinearMapRingHomDef_7 (Fin m) (ad D.L ℝ h) *ᵥ w = χ • w ∧ ∀ (ν : ℝ) x, 0 ≤ ν →
    ad D.L ℝ (∑ j, κ j) *ᵥ x = ν • x → aux_sym_10665.G.matrixLinearMapRingHomDef_7 (Fin m) (ad D.L ℝ x) *ᵥ w ∈ W) → ∃ V ≥ W,
    (∀ γ ∈ D.aux_sym_5807 3, ∀ v ∈ V, aux_sym_10665.G.aux_sym_7793 (Fin m) (aux_sym_1372 (aux_sym_3395 γ)) *ᵥ v ∈ V) ∧ ∀ v ∈ V, v ⬝ᵥ aux_sym_10665.G.aux_sym_7793 (Fin m) (D.aux_sym_6532 y) *ᵥ v ≤
      Real.exp (2 * χ) * (v ⬝ᵥ aux_sym_10665.G.aux_sym_7793 (Fin m) (D.aux_sym_6532 (NormedSpace.exp (ad D.L ℝ h) *ᵥ y)) *ᵥ v)
def auxDef_10678 : Prop := auxDef_144 → auxDef_5343 → submoduleNormExpDef
def auxDef_13505 : Prop := aux_sym_8323 → AuxNs1720 → finsetCardDef_78 → auxDef_961 → submoduleLogISupDef → submoduleNormExpDef → auxDef_12685
def auxDef_13533 : Prop := ∀ (D : AuxStruct54) (T M k : ℕ) f, 0 < M → D.AuxStruct153 M k f → ∃ C : ℝ, ∀ y y₁ h, aux_sym_4990 D T 1 y y₁ h →
  aux_sym_2804 D k f y * √(aux_sym_7793 D y y₁ ^ k) ≤ C
def finsetCardDef_38 : Prop := ∀ (r : ℕ) (G : Type) [Fintype G] (A : G → aux_sym_5046 r ℂ), (∀ g, (A g).det ≠ 0) → ∃ (s : Finset (aux_sym_3583 r ℂ)) (C : ℝ),
  ∀ x : aux_sym_3583 r ℂ, ‖x‖ ^ Fintype.card G ≤ C * ∑ b ∈ s, ‖∏ g, b ⬝ᵥ A g *ᵥ x‖
def auxDef_3426 : Prop := AuxNs1720 → finsetCardDef_81 → auxDef_12685 → auxDef_13533 → finsetCardDef_38 → auxDef_6114

def AuxStruct114 {e : ℕ} (Ω : Set (Fin e → ℂ)) (a : ℕ) (f : (Fin e → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ * infDist z Ωᶜ ^ a ≤ C
def convexComplexSumDef : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a f, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → 0 ∈ Ω → 0 < a → AuxStruct114 Ω a f →
  ∃ g : Fin e → _, (∀ j, AuxStruct114 Ω a (g j)) ∧ ∀ z ∈ Ω, f z = f 0 + ∑ j, z j * g j z
def convexComplexAnalyticDef : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a m μ (l : Fin m → (Fin e → ℂ) → ℂ), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
  0 ∈ Ω → 0 < a → (∀ i, AuxStruct114 Ω a (l i)) → (∀ j, ∃ b : Fin m → (Fin e → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
    ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z) → ∃ G, AuxStruct114 Ω (m * a) G ∧ G 0 ≠ 0 ∧ ∀ z ∈ Ω, z ≠ 0 → (∀ i, l i z = 0) → G z = 0
def auxDef_10430 : Prop := convexComplexSumDef → convexComplexAnalyticDef
def auxDef_2474 : Prop := auxDef_10688 fun c D => (∀ M k f, 0 < M → D.AuxStruct153 M k f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (c * k)) ∧
  ∀ β, AuxStruct50 D β → ∃ C : ℝ, ∀ y ∈ D.X, ∀ z : Fin (aux_decl_190 D) → ℂ, D.co D.y₀ y = ∑ i, z i • β i → 0 < aux_decl_190 D →
    let d := infDist z {w | ∑ i, w i • β i ∉ D.co D.y₀ '' D.X}
    (1 + ‖y‖) * d ≤ C ∧ 1 ≤ C * (1 + ‖y‖) * d
def normDef_24 : Prop := auxDef_10688 fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.aux_sym_8435 h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.AuxStruct153 M k (AuxStruct23.aux_sym_5695 D (D.aux_sym_5807 M) k h) ∧ aux_sym_5701 D k (AuxStruct23.aux_sym_5695 D (D.aux_sym_5807 M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.aux_sym_5807 M => aux_decl_266 D v (aux_sym_10665.aux_sym_120 D γ.1 k h) y) (aux_decl_266 D v (AuxStruct23.aux_sym_5695 D (D.aux_sym_5807 M) k h) y)
def auxDef_7482 : Prop := aux_sym_8323 → AuxNs1720 → auxDef_7120 → normDef_24
def auxDef_10888 : Prop := auxDef_369 → convexComplexAnalyticDef → auxDef_2474 → normDef_24 → auxDef_1437

def linearMapDef_26 : Prop := ∀ (D : AuxStruct54) (a : D.AuxNs3719) (j : Fin a.m), auxDef_194 D → aux_sym_6058 D → ∀ φ : aux_sym_5046 D.n ℚ →ₗ[ℚ] ℚ, φ 1 < 0 → ∀ m : ℚ,
  ∃ γ ∈ D.aux_sym_5807 3, ∃ ε ∈ auxDef_2239 D, φ ε < m ∧ ∀ ω ∈ auxDef_2239 D, aux_sym_3395 γ *ᵥ ω *ᵥ aux_sym_7755 (a.N j) = (ε * ω) *ᵥ aux_sym_7755 (a.N j)
def auxDef_2889 : Prop := aux_sym_5566.auxDef_5027 → submoduleDef_31 → linearMapDef_26
def integralNormExpDef : Prop := ∀ (D : AuxStruct54) (a : D.AuxNs3719) (j : Fin a.m) k φ (m : ℕ), auxDef_194 D → aux_sym_6058 D → D.aux_sym_8435 φ → AuxStruct23.aux_sym_4778 D (D.aux_sym_5807 3) k φ →
  let c := fun (r : ℤ) x => ∫ t in (0 : ℝ)..1, aux_sym_9078.ex (-(r * t)) * φ (NormedSpace.exp (ad D.L ℝ ((6 * t) • aux_sym_3459 (a.N j))) *ᵥ x) /
    aux_sym_10170 D (NormedSpace.exp (ad D.L ℝ ((6 * t) • aux_sym_3459 (a.N j)))) x ^ k
  (∀ r < -(m : ℤ), ∀ x ∈ D.X, c r x = 0) → ∀ r < 0, ∀ x ∈ D.X, c r x = 0
def auxDef_9890 : Prop := aux_sym_10769 → submoduleDef_31 → linearMapDef_26 → integralNormExpDef
def auxDef_8965 : Prop := integralNormExpDef → auxDef_8152
def auxDef_8510 : Prop := ∀ D₀ D ι D' ι' N X N' X', auxDef_194 D₀ → auxDef_194 D → auxDef_194 D' → aux_sym_8415 D₀ D ι N X → aux_sym_8415 D₀ D' ι' N' X' → D.n = D'.n →
  ∃ g, aux_sym_10481 D D' g ∧ g * aux_sym_4062 ι = aux_sym_4062 ι' ∧ ∀ ω ∈ auxDef_2239 D, ∃ ω' ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D'), g * aux_sym_1372 ω = ω' * g
def linIndepComplexDef_10 : Prop := ∀ D₀, auxDef_194 D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X k j (f : Fin j → aux_sym_3583 D.n ℝ → ℂ), auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X →
  (∀ i, D.AuxStruct153 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * aux_decl_190 D + 1)
def auxDef_7780 : Prop := aux_sym_10769 → aux_sym_8323 → auxDef_144 → AuxNs1720 → auxDef_11313 → auxDef_8510 → auxDef_5048 → auxDef_650 → aux_sym_3402 → aux_sym_7290 → AuxNs539 → linIndepComplexDef_10
def auxDef_11029 : Prop := ∀ (D : AuxStruct54) M w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.AuxStruct153 M w (z · i)) →
  (∀ k f, D.AuxStruct153 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → Dense {A : Matrix (Fin (aux_decl_190 D + 1)) (Fin r) ℂ |
    AuxNs292 D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x}
def auxDef_6979 : Prop := auxDef_369 → auxDef_6114 → auxDef_11029 → auxDef_1437 → linIndepComplexDef_10 → E.auxDef_6 → auxDef_10271
def compactDef_4 : Prop := ∀ (D : AuxStruct54) M w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) β J, 0 < M → 3 ∣ M → (∀ i, D.AuxStruct153 M w (z · i)) → AuxStruct50 D β →
  D.AuxStruct153 M (w * (aux_decl_190 D + 1) + 1) (aux_decl_357 D β fun x => z x ∘ J) ∧ aux_sym_5701 D (w * (aux_decl_190 D + 1) + 1) (aux_decl_357 D β fun x => z x ∘ J) ∧
    ∀ C : ℝ, 0 < w → (∀ k f, D.AuxStruct153 M (w * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k) → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ aux_sym_1032 (D.aux_sym_5807 M) K, C ≤ ‖z y‖ * √(aux_decl_156 D y ^ w)
def auxDef_6306 : Prop := auxDef_6114 → auxDef_11029 → auxDef_1437 → auxDef_8152 → auxDef_10271 → compactDef_4 → auxDef_4593

end aux_sym_6671.aux_sym_10278
