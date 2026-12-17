import Proofs.MvPolynomial.MvpolyPolyMatrix230

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6966
open Matrix Complex Filter Topology Asymptotics
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 Eqv AuxNs34 aux_sym_83 AuxNs57)
open W (aux_sym_816 aux_sym_8415 auxDef_194 AuxNs188 aux_sym_1830 AuxNs173 Le AuxNs21 AuxNs79 aux_sym_4529 AuxStruct121)
open aux_sym_10278 (AuxNs363)
open E (AuxStruct297 AuxNs181)
open aux_sym_2639 (aux_sym_3340 complexDef_150 AuxNs5727 AuxNs3832 logDef_29)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4014)

def aux_sym_7729 : Prop := ∀ p (v : AuxNs5604 p) (k : AuxStruct297) (ι κ : Type) [Fintype κ] (s : Finset ι) (a : ι → ℂ) (b : ι → κ → ℂ) (w : ℕ)
  (B H T : ℝ), FiniteDimensional ℚ k → 0 ≤ B → 0 ≤ H → (∀ i ∈ s, a i ≠ 0 ∧ Le B w (a i) (b i) ∧ AuxNs173 H (b i)) →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ k, σ z = z) → ∃ i ∈ s, v.ν (σ (a i)) ≤ (⨆ j, v.ν (σ (b i j))) ^ w * (p : ℝ) ^ (-T)) →
    T ≤ 2 * Module.finrank ℚ k * s.card * (B + w * H)
def ringHomComplexDef_17 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ), W.Int X Set.univ k a b →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ aux_sym_4014, σ z = z) → ∀ x ∈ X, ∃ x' ∈ X, ∃ s : ℂ, σ ∘ b x = s • b x' ∧ σ (a x) = s ^ k * a x') →
    ∃ (d : ℕ) (B : ℝ), 0 < d ∧ AuxNs188 X B k (fun x => d * a x) b
def complexAnalyticDerivDef_15 : Prop := (∀ (D : AuxStruct54) (c : aux_sym_298.AuxStruct68 D) f, ∀ v ∈ c.Ω, ∀ m,
    aux_sym_83 D f (c.pt v) m ↔ (fun w => f (c.pt w)) =O[𝓝 v] fun w => ‖w - v‖ ^ m) ∧
  ∀ N (φ : (Fin N → ℂ) → ℂ) v m, AnalyticAt ℂ φ v → (φ =O[𝓝 v] (fun w => ‖w - v‖ ^ (m + 1)) ↔
    φ v = 0 ∧ ∀ a, (fun w => fderiv ℂ φ w (Pi.single a 1)) =O[𝓝 v] fun w => ‖w - v‖ ^ m)

def aux_sym_8139 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y y' u (N m w : ℕ) (ι : Type) (F F' : ι → aux_sym_3583 D.n ℝ → ℂ), 0 < N → 3 ∣ N →
  σ (C.ζ 3) = C.ζ 3 → C.AuxNs1714 σ y y' u → (∀ i, D.AuxStruct153 N w (F i) ∧ D.AuxStruct153 N w (F' i)) → (∀ x ∈ D.X, ∃ i, F i x ≠ 0) →
  (∀ x x', C.aux_sym_2561 σ u N x x' → aux_sym_5591 (fun i => σ (F i x)) fun i => F' i x') → ∀ i, aux_sym_83 D (F i) y m → aux_sym_83 D (F' i) y' m
def complexDef_552 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) N k, 0 < N → 3 ∣ N → AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k → ∃ r, 0 < r ∧ ∀ σ y y' u κ B f,
  σ (C.ζ 3) = C.ζ 3 → C.AuxNs1714 σ y y' u → D.AuxStruct153 N (k * (r * κ)) f → (∀ x ∈ D.X, Le B (r * κ) (f x) (C.θ 3 x)) →
    ∃ f', D.AuxStruct153 N (k * (r * κ)) f' ∧ ∀ x x', C.aux_sym_2561 σ u N x x' →
      ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ f' x' = s ^ (r * κ) * σ (f x)
def auxDef_10340 : Prop := ∀ (D : AuxStruct54) (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) N k w n B (ψ : Fin n → aux_sym_3583 D.n ℝ → ℂ),
  (∀ i, D.AuxStruct153 N k fun x => θ x i) → (∀ i, D.aux_sym_8435 (ψ i) ∧ AuxNs188 D.X B w (ψ i) θ) → ∀ r, 0 < r → ∃ (e : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ), 0 < e ∧
    D.AuxStruct153 N (k * (r * (e * n * w))) f ∧ ∀ x ∈ D.X, Le (r * (e * n * B)) (r * (e * n * w)) (f x) (θ x) ∧
      (f x = 0 → ∃ γ ∈ D.aux_sym_5807 N, ∃ i, ψ i (aux_sym_47 γ x) = 0) ∧
      ∀ m, (∀ γ ∈ D.aux_sym_5807 N, ∃ i, aux_sym_83 D (ψ i) (aux_sym_47 γ x) m) → aux_sym_83 D f x (r * (e * m))
def aux_sym_995 (D : AuxStruct54) (p E N : ℕ) : Set (aux_sym_5046 D.n ℚ) := {g | D.Hom D g ∧ (∃ j, p ^ j ≤ E ∧ aux_sym_10647 (p ^ j) g) ∧ Eqv p N g 1}
def auxDef_6581 : Prop := ∀ (D : AuxStruct54) (p E N : ℕ), p.Prime → N.Coprime p →
  (∀ g ∈ aux_sym_995 D p E N, ∀ γ ∈ D.aux_sym_5807 3, aux_sym_3395 γ.1 * g * aux_sym_3395 γ⁻¹.1 ∈ aux_sym_995 D p E N ∧ (γ ∈ D.aux_sym_5807 N → aux_sym_3395 γ.1 * g ∈ aux_sym_995 D p E N)) ∧
  ∃ s : Finset (aux_sym_5046 D.n ℚ), s.card ≤ E ^ (2 * D.n ^ 2) ∧ ↑s ⊆ aux_sym_995 D p E N ∧
    ∀ g ∈ aux_sym_995 D p E N, ∃ γ ∈ D.aux_sym_5807 N, ∃ g₀ ∈ s, g = aux_sym_3395 γ.1 * g₀
def auxDef_5913 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y u (p E N : ℕ), p.Prime → AuxNs34 p N → C.AuxNs1714 σ y y u →
  ∀ g' ∈ aux_sym_995 D p E N, ∃ g ∈ aux_sym_995 D p E N, C.aux_sym_2561 σ u N (aux_sym_816 g y) (aux_sym_816 g' y)

variable (S : aux_sym_10109)
def finrankComplexDef_2 : Prop := ∀ D, AuxNs363 D → ∃ c : ℕ, ∀ (X B : ℝ) N k x y p (v : AuxNs5604 p) (E n w m : ℕ) (ψ : Fin n → aux_sym_3583 D.n ℝ → ℂ), AuxNs34 p N →
  (S.C D).AuxStruct101 k x → (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y X → (Module.finrank ℚ k + E : ℝ) ≤ X → 0 ≤ B →
  AuxNs57 (S.C D) v E N x y → (∀ i, D.aux_sym_8435 (ψ i) ∧ AuxNs188 D.X B w (ψ i) ((S.C D).θ 3)) →
  (∀ γ ∈ D.aux_sym_5807 3, ∀ u u₀, AuxNs181 (S.C D) k y u → AuxNs181 (S.C D) k x u₀ → aux_sym_2711 N (u N * γ.1) (u₀ N) →
    ∃ i, aux_sym_83 D (ψ i) (aux_sym_47 γ x) m) → n * (w + B) * (X + 2) ^ c < m → ∃ g ∈ aux_sym_995 D p E N, ∃ i, ψ i (aux_sym_816 g y) = 0
def auxDef_8883 : Prop := aux_sym_7729 → aux_sym_8139 → complexDef_552 → auxDef_10340 → auxDef_6581 → auxDef_5913 → logDef_29 S → finrankComplexDef_2 S

def aux_sym_5800 {D₀ D : AuxStruct54} {aux_sym_6518 κ : Type} [Fintype aux_sym_6518] (θ : aux_sym_3583 D₀.n ℝ → aux_sym_6518 → ℂ) (z : aux_sym_3583 D.n ℝ → κ → ℂ) (α : aux_sym_3340 D₀ D) (w w' : ℕ)
    (B : ℝ) : Prop := D₀.Hom D α ∧ 0 < w ∧ 0 < w' ∧ 0 ≤ B ∧ ∃ j, D₀.aux_sym_8435 j ∧ (∀ x ∈ D₀.X, j x ≠ 0) ∧
  ∀ i, AuxNs188 D₀.X B w' (fun x => j x * z (aux_sym_816 α x) i ^ w) θ
def auxDef_1957 : Prop := ∀ (D₀ D : AuxStruct54) (aux_sym_6518 κ : Type) [Fintype aux_sym_6518] [Fintype κ] (θ : _ → aux_sym_6518 → ℂ) (z : _ → κ → ℂ) (α : aux_sym_3340 D₀ D) w w' B,
  aux_sym_5800 θ z α w w' B → (∀ x ∈ D₀.X, ∀ η, 0 ≤ η → z (aux_sym_816 α x) ≠ 0 → AuxNs173 η (θ x) → AuxNs173 (B + w' * η) (z (aux_sym_816 α x))) ∧
    ∀ k B' F, D.aux_sym_8435 F → AuxNs188 D.X B' k F z → ∃ ψ, D₀.aux_sym_8435 ψ ∧ AuxNs188 D₀.X (w * B' + k * B) (k * w') ψ θ ∧
      ∀ x ∈ D₀.X, (ψ x = 0 → F (aux_sym_816 α x) = 0) ∧ ∀ m, aux_sym_83 D F (aux_sym_816 α x) m → aux_sym_83 D₀ ψ x m
def aux_sym_9507 {D : AuxStruct54} (C : D.AuxNs171) : Prop := ∃ y ∈ D.X, ∃ η, AuxNs173 η (C.θ 3 y)
def auxDef_7219 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) r w (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) Δ, aux_sym_9507 C → AuxNs79 D 3 w z Δ → aux_sym_4529 D 3 w (C.θ 3) z →
  ∃ (ρ : ℂ) (d k : ℕ) (B : ℝ), ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ AuxNs21 D.X B d k w (fun x => ρ • z x) (C.θ 3)
def aux_sym_3252 : Prop := ∀ D₀, AuxNs363 D₀ → aux_sym_9507 (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X →
  ∃ (r w : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxNs79 D 3 w z ((X + 2) ^ c) ∧ aux_sym_4529 D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AuxStruct121 D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, aux_sym_8415 D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      aux_sym_5800 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def auxDef_1947 : Prop := aux_sym_10278.complexDef_477 → auxDef_7219 → auxDef_1957 → aux_sym_10278.complexLogFinsetDef_2 S → aux_sym_3252 S ∧ logDef_29 S

def complexDef_426 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : AuxStruct54) Γ M Z Ξ, D.n ≤ n → AuxNs5727 D Γ M → AuxNs3832 D Γ Z Ξ → ∀ j k : ℕ, (Z + 2) ^ c * (j + 1) ≤ k →
  ∃ f : Fin (Ξ.card * j ^ aux_sym_3558 D.L D.y₀) → aux_sym_3583 D.n ℝ → ℂ, (∀ i, complexDef_150 D Γ k (f i)) ∧
    ∀ a : _ → ℂ, (∀ y ∈ Ξ, aux_sym_83 D (fun x => ∑ i, a i * f i x) y k) → a = 0

end aux_sym_6671.aux_sym_6966
