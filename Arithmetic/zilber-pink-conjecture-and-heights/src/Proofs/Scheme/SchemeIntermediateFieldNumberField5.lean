import Proofs.MvPolynomial.MvpolyMatrixDet48
import Proofs.MvPolynomial.MvpolyMatrixTrace7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix Complex MvPolynomial
open aux_sym_9078 (aux_sym_5591 AuxNs1460 mvpolyComplexDistDef_12 aux_sym_6188 ex)
open AuxStruct54

namespace AuxStruct54
variable (D : AuxStruct54)
def aux_sym_22 (P : aux_sym_5527 D.n) (c : ℝ) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧
  ∃ χ, aux_sym_9078.aux_sym_7418 c ((P.1.map (Int.cast : ℤ → ℝ))ᵀ * D.aux_sym_6532 y * P.1.map (Int.cast : ℤ → ℝ)) χ
def aux_sym_3023 (y : aux_sym_3583 D.n ℝ) : Set (aux_sym_3583 D.n ℝ) := aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 (D.aux_decl_364 y) y)
def auxDef_2384 (S : Set (aux_sym_3583 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.aux_sym_7570 U y ∧ D.AuxNs313 U N ∧ S = aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y)
def AuxStruct232 (y : aux_sym_3583 D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.aux_sym_7570 U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.aux_decl_364 y) ∧ D.AuxNs313 U N
abbrev aux_sym_1043 := AuxNs5216 D.L D.y₀ (D.aux_sym_5807 3)
variable {D} (C : D.AuxNs171)
def AuxNs171.AuxStruct101 (k : IntermediateField ℚ ℂ) (y : aux_sym_3583 D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def AuxNs171.AuxNs211 (k : IntermediateField ℚ ℂ) (y : aux_sym_3583 D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end AuxStruct54
def auxDef_13075 (P : ∀ (D : AuxStruct54) (_ : ℕ) (κ : Type) [Fintype κ], (aux_sym_3583 D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : AuxStruct54) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def auxDef_12687 : Prop := ∀ D : AuxStruct54, ∃ (c : ℝ) (PP : Finset (aux_sym_5527 D.n)), 0 < c ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∃ P ∈ PP, D.aux_sym_22 P c (aux_sym_47 γ y)
def auxDef_2420 : Prop := ∀ (D : AuxStruct54) P (c : ℝ), 0 < c → ∃ 𝒞 : Set D.AuxNs3719, 𝒞.Finite ∧ ∀ y, D.aux_sym_22 P c y → ∃ a ∈ 𝒞, y ∈ a.set
def auxDef_1901 : Prop := ∀ (D : AuxStruct54) P (c : ℝ), 0 < c → ∃ C : ℝ, ∀ U y N, D.aux_sym_22 P c y → D.aux_sym_5787 U y → D.AuxNs313 U N →
  ∃ v : aux_sym_5046 D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, aux_sym_7755 (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • aux_sym_7755 a - aux_sym_7755 (v *ᵥ a)) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0
def auxDef_369 : Prop := ∀ (D : AuxStruct54) (M : ℕ), 0 < M → 3 ∣ M → ∃ (r : ℕ) (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base M θ 𝒯
def auxDef_4396 : Prop := auxDef_13075 fun D M _ _ θ => ∀ W, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) W ↔
  aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W ∧ aux_sym_1032 (D.aux_sym_5807 M) W = W
def aux_sym_5475 : Prop := auxDef_13075 fun D _ _ _ θ => ∀ y c₀, D.AuxNs4853 y → (∀ t ∈ Metric.ball (0 : ℂ) 1, θ (y t) c₀ ≠ 0) →
  ∃ U, D.aux_sym_5787 U (y 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.aux_sym_179 U (y 0)) ∧ ∀ a b,
    mvpolyComplexDistDef_12 a (fun t => D.co D.y₀ (y t)) → mvpolyComplexDistDef_12 b (fun t => aux_sym_9078.F.aux_sym_138 θ c₀ (y t)) → D.aux_sym_5355 U (y 0) + 1 ≤ a + b
def aux_sym_122 : Prop := auxDef_13075 fun D M _ _ θ => ∀ W, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W →
  ∃ (B : Set (aux_sym_3583 D.n ℝ)) (h : aux_sym_3583 D.n ℝ → ℂ) (U : aux_sym_5898 D.n), B ⊆ W ∧ h ∈ aux_sym_9078.F.aux_sym_4243 θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ aux_sym_1032 (D.aux_sym_5807 M) B) ∧
    (∀ f f', D.aux_sym_8435 f → D.aux_sym_8435 f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.AuxNs458 U y ∧ B ⊆ D.aux_sym_179 U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → aux_sym_5527 D.n),
      (∀ i, γ i ∈ D.aux_sym_5807 M ∧ ∀ y ∈ B, aux_sym_47 (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def auxDef_12337 : Prop := auxDef_13075 fun D _ _ _ θ => ∀ (a : D.AuxNs3719) V (ε : ℝ), aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (aux_sym_3583 D.n ℝ)) (v : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ p ∈ a.set ∧ D.AuxNs5301 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → aux_sym_3583 D.n ℝ) (w : ℂ → aux_sym_5046 D.n ℂ),
      D.AuxNs4853 y ∧ aux_sym_9078.aux_sym_8435 (aux_sym_6188 w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ mvpolyComplexDistDef_12 1 (aux_sym_6188 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.AuxNs5301 (w t) (y t)
def auxDef_9491 : Prop := auxDef_13075 fun D M _ _ θ => ∀ U y, D.aux_sym_5787 U y →
  aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y)) ∧
    aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y)) = D.aux_sym_5355 U y
def finrankDef_51 : Prop := ∀ (S : aux_sym_10109) (D : AuxStruct54) σ y y' u, (S.C D).AuxNs1714 σ y y' u → D.sd y' = D.sd y ∧
  AuxNs339 u (D.aux_decl_364 y) (D.aux_decl_364 y') ∧ ∀ U, D.AuxNs458 U y → ∃ U', D.AuxNs458 U' y' ∧ AuxNs339 u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.aux_sym_5355 U' y' = D.aux_sym_5355 U y ∧
    ∀ x ∈ D.aux_sym_179 U y, ∃ x' ∈ D.aux_sym_179 U' y', ∃ v, (S.C D).AuxNs1714 σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.aux_sym_5807 3,
      aux_sym_47 γ '' D.aux_sym_179 U' y' = D.aux_sym_179 U' y' ∧ aux_sym_2711 N (v N) (γ.1 * u N)
def auxDef_5492 : Prop := ∀ (D D' : AuxStruct54) (C : D.AuxNs171) (C' : D'.AuxNs171) σ α y y' y'' u u'', D.Hom D' α → C.AuxNs1714 σ y y' u →
  C'.AuxNs1714 σ (α.map (Rat.cast : ℚ → ℝ) *ᵥ y) y'' u'' →
    ∃ β, D.Hom D' β ∧ aux_sym_5838 u u'' α β ∧ y'' = β.map (Rat.cast : ℚ → ℝ) *ᵥ y'
def Real (D : AuxStruct54) {g : ℕ} (U : aux_sym_5898 D.n) (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ) (y : aux_sym_3583 D.n ℝ) (τ : aux_sym_9078.aux_sym_3628 g) : Prop :=
  D.AuxNs458 U y ∧ τ ∈ aux_sym_9078.aux_sym_5808 g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, aux_sym_9078.aux_sym_2941 (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_9078.AuxNs196 g ℝ, (∀ x, r (aux_sym_8218 x) = aux_sym_9078.toR (ρ x)) ∧
      ∀ x ∈ aux_sym_4713 U, aux_sym_9078.aux_sym_822 τ * r x - r x * aux_sym_9078.aux_sym_822 τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def auxDef_2904 : Prop := ∀ (S : aux_sym_10109) (D : AuxStruct54) (g : ℕ) U ρ σ y y' u (τ τ' : aux_sym_9078.aux_sym_3628 g) v, Real D U ρ y τ →
  (S.C D).AuxNs1714 σ y y' u → aux_sym_9078.AuxNs1714 σ τ τ' v → aux_sym_9078.AuxNs1940 3 (v 3) 1 → ∃ U' ρ', Real D U' ρ' y' τ' ∧ AuxNs339 u U U' ∧
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : aux_sym_9078.AuxNs196 g ℤ), aux_sym_7755 a ∈ U → aux_sym_7755 b ∈ U' →
      (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → aux_sym_9078.aux_sym_345 A = (d : ℚ) • ρ (aux_sym_7755 a) → aux_sym_9078.aux_sym_345 B = (d : ℚ) • ρ' (aux_sym_7755 b) →
        aux_sym_9078.AuxNs1940 N (v N * A) (B * v N)
def auxDef_10135 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y u, C.AuxNs1714 σ y y u → ∀ a, ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0 →
  ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ a - a) i
def auxDef_10148 : Prop := ∀ (S : aux_sym_10109) (D : AuxStruct54), aux_sym_9078.F.Spec D.X ((S.C D).θ 3) D.aux_sym_1043 D.aux_sym_3023 D.auxDef_2384 ((S.C D).ζ 3)
def auxDef_13518 : Prop := ∀ (D : AuxStruct54) (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  aux_sym_9078.F.AuxNs139 D.X θ D.aux_sym_3023 D.auxDef_2384
def aux_sym_220 : Prop := (∀ D : AuxStruct54, ∃ (r : ℕ) (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  aux_sym_9078.F.auxDef_7149 D.X (aux_sym_9078.F.aux_sym_4243 θ) D.aux_sym_1043) → auxDef_11364
def auxDef_37 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y k η, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
  ∃ N, D.AuxStruct232 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def aux_sym_6091 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y k N, (S.C D).AuxStruct101 k y → D.AuxStruct232 y N →
  (S.C D).AuxNs211 k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : aux_sym_5898 D.n) (X : ℕ), U ≠ ⊥ ∧
    D.AuxNs458 U y ∧ U ≤ D.aux_decl_364 y ∧ D.AuxNs313 U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def auxDef_13293 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y k U X, (S.C D).AuxStruct101 k y → D.AuxNs458 U y → U ≤ D.aux_decl_364 y → U ≠ ⊥ →
  D.AuxNs313 U X → ∃ y₁ k₁, (S.C D).AuxStruct101 k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.aux_decl_364 y₁) < Module.finrank ℚ (D.aux_decl_364 y) ∧ ∀ N₁, D.AuxStruct232 y₁ N₁ → ∃ N, D.AuxStruct232 y N ∧ N ≤ (X + N₁ + 2) ^ c
def aux_sym_7375 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, aux_sym_9078.F.subfieldComplexDef_4 D.X ((S.C D).θ 3) D.aux_sym_3023 D.auxDef_2384 ⊥
def auxDef_3359 : Prop := ∀ S, auxDef_37 S → aux_sym_6091 S → auxDef_13293 S → aux_sym_7375 S
def aux_sym_3416 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

theorem top (W : aux_sym_10109 → Prop) (t : aux_sym_9078.F.auxDef_1729) (sys : ∃ S, W S) (spec : auxDef_10148) (aux_sym_1032 : auxDef_13518) (st : aux_sym_220)
    (aux_sym_6827 : ∀ S, W S → auxDef_37 S) (ht : ∀ S, W S → auxDef_37 S → aux_sym_6091 S) (lt : ∀ S, auxDef_13293 S) (aux_sym_822 : auxDef_3359) : auxDef_11364 := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (aux_sym_822 S (aux_sym_6827 S w) (ht S w (aux_sym_6827 S w)) (lt S) D) (aux_sym_1032 D _ _ _ b)⟩

end aux_sym_6671
