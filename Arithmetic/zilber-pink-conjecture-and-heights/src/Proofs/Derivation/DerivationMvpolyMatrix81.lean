import Proofs.Galois.GaloisIntermediateFieldDerivation8
import Proofs.Matrix.MatrixFinrankRingHom
import Proofs.Matrix.MatrixFinrankSubmodule41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9728
open Matrix MvPolynomial Classical
open aux_sym_7836 (aux_sym_83 aux_sym_3395 aux_sym_10647 Eqv)
open W (aux_sym_816 aux_sym_8415 auxDef_194 AuxNs79 aux_sym_4529 AuxStruct121 AuxStruct50 aux_decl_357 aux_decl_266 aux_decl_190 AuxNs173 AuxNs188)
open aux_sym_2639 (aux_sym_3340 complexDef_150 AuxNs5727 AuxNs3832 auxDef_150)

section
variable (D : AuxStruct54) (M w : ℕ)
abbrev aux_sym_8644 := Fin (aux_decl_190 D + 1)
def aux_sym_9497 (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) (𝔇 : MvPolynomial (aux_sym_8644 D) ℂ) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (h : aux_sym_3583 D.n ℝ → ℂ) : Prop := AuxStruct50 D β ∧
  (∃ m, D.AuxStruct153 M m h ∧ m + (w * (aux_decl_190 D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * aux_decl_357 D β s y
def hat (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : D.X × ℂ → ℂ := fun p => p.2 ^ k * f p.1
def aux_sym_7723 : Subalgebra ℂ (D.X × ℂ → ℂ) := Algebra.adjoin ℂ {g | ∃ k f, D.AuxStruct153 M (w * k) f ∧ g = hat D k f}
variable {D}
def complexDef_360 (Γ : Subgroup (aux_sym_5527 D.n)) (k : ℕ) : Submodule ℂ (aux_sym_7723 D M w) := .span ℂ {r | ∃ f, complexDef_150 D Γ (w * k) f ∧ r.1 = hat D k f}
variable {M w}
def aux_sym_1812 (y : D.X) (t : ℂ) : aux_sym_7723 D M w →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ (y, t)).comp (aux_sym_7723 D M w).val
def aux_sym_262 (r : aux_sym_7723 D M w) (y : aux_sym_3583 D.n ℝ) : ℂ := if h : y ∈ D.X then r.1 (⟨y, h⟩, 1) else 0
def aux_sym_4312 (y : D.X) (j : ℕ) : Ideal (aux_sym_7723 D M w) := .span {r | aux_sym_83 D (aux_sym_262 r) y j}
def aux_sym_1028 (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) (i : aux_sym_8644 D) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ :=
  ((Matrix.of fun j => (Fin.cons (s y j) fun a => aux_decl_266 D (β a) (s · j) y : aux_sym_8644 D → ℂ)).updateRow i
    (Fin.cons (k * f y) fun a => aux_decl_266 D (β a) f y)).det
end
variable (S : aux_sym_10109)
structure AuxStruct76 (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n)) (M w : ℕ) (Ξ : Finset (aux_sym_3583 D.n ℝ)) (Y : ℝ) (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ)
    (𝔇 : MvPolynomial (aux_sym_8644 D) ℂ) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (h : aux_sym_3583 D.n ℝ → ℂ) : Prop where
  emb : ∃ (r Δ : ℕ) (z : _ → Fin r → ℂ), Δ ≤ Y ∧ AuxNs79 D 3 w z Δ ∧ aux_sym_4529 D 3 w ((S.C D).θ 3) z ∧ AuxStruct121 D z Ξ Y s 𝔇
  aux_sym_3870 : aux_sym_9497 D 3 w s 𝔇 β h
  aux_sym_5807 : AuxNs5727 D Γ M ∧ Real.log M ≤ Y ∧ 2 ≤ Y ∧ ↑Ξ ⊆ D.X ∧ ∃ b ∈ Ξ, AuxNs173 Y (s b)
def aux_sym_4818 {D : AuxStruct54} {M w : ℕ} (s : aux_sym_3583 D.n ℝ → aux_sym_8644 D → ℂ) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (h : aux_sym_3583 D.n ℝ → ℂ) (x : aux_sym_8644 D → aux_sym_7723 D M w)
    (δ : aux_sym_8644 D → Derivation ℂ (aux_sym_7723 D M w) (aux_sym_7723 D M w)) : Prop := ∀ i, (x i).1 = hat D 1 (s · i) ∧
  ∀ k, ∀ r ∈ complexDef_360 M w (D.aux_sym_5807 M) k, ∀ y ∈ D.X, aux_sym_262 (δ i r) y = h y * aux_sym_1028 β s i k (aux_sym_262 r) y
def auxDef_7314 (P : ℕ → ∀ (D : AuxStruct54) (_ : Subgroup (aux_sym_5527 D.n)) (M w : ℕ), ℝ → MvPolynomial (aux_sym_8644 D) ℂ → (aux_sym_8644 D → aux_sym_7723 D M w) →
    (aux_sym_8644 D → Derivation ℂ (aux_sym_7723 D M w) (aux_sym_7723 D M w)) → Prop) : Prop := ∀ n, ∃ c, ∀ (D : AuxStruct54) Γ M w Ξ Y s 𝔇 β h x δ, D.n ≤ n →
  AuxStruct76 S D Γ M w Ξ Y s 𝔇 β h → aux_sym_4818 s β h x δ → aux_sym_3464 (complexDef_360 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) → P c D Γ M w Y 𝔇 x δ

def finsetISupSumDef : Prop := ∀ (D : AuxStruct54) M w, IsDomain (aux_sym_7723 D M w) ∧ (∀ r : aux_sym_7723 D M w, aux_sym_262 r ∈ D.aux_sym_4913) ∧ ⨆ k, complexDef_360 M w (D.aux_sym_5807 M) k = ⊤ ∧
  (∀ (s : Finset ℕ) (v : ℕ → aux_sym_7723 D M w), (∀ k, v k ∈ complexDef_360 M w (D.aux_sym_5807 M) k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0) ∧
  ∀ Γ ≤ D.aux_sym_5807 3, ∀ k r, r ∈ complexDef_360 M w Γ k ↔ complexDef_150 D Γ (w * k) (aux_sym_262 r) ∧ r.1 = hat D k (aux_sym_262 r)
def auxDef_9132 : Prop := ∀ (D : AuxStruct54) β, AuxStruct50 D β → (∀ a f g (c : ℂ), D.aux_sym_8435 f → D.aux_sym_8435 g → D.aux_sym_8435 (aux_decl_266 D (β a) f) ∧ ∀ y ∈ D.X,
    aux_decl_266 D (β a) (f * g) y = f y * aux_decl_266 D (β a) g y + g y * aux_decl_266 D (β a) f y ∧ ∀ u, Set.EqOn u (c • f + g) D.X →
      aux_decl_266 D (β a) u y = c * aux_decl_266 D (β a) f y + aux_decl_266 D (β a) g y) ∧ ∀ Γ ≤ D.aux_sym_5807 3, ∀ w k s f i, (∀ j, complexDef_150 D Γ w (s · j)) →
    complexDef_150 D Γ (w * k) f → complexDef_150 D Γ (w * (k + aux_decl_190 D) + 1) (aux_sym_1028 β s i k f)
def auxDef_4428 : Prop := ∀ (D : AuxStruct54) Γ M w Ξ Y s 𝔇 β h, AuxStruct76 S D Γ M w Ξ Y s 𝔇 β h →
  ∃ x δ, aux_sym_4818 s β h x δ ∧ aux_sym_3464 (complexDef_360 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1)
def auxDef_1462 : Prop := ∀ D : AuxStruct54, (∀ β f, AuxStruct50 D β → D.aux_sym_8435 f → ∀ y ∈ D.X, aux_sym_83 D f y 0 ∧ ∀ j,
    aux_sym_83 D f y (j + 1) ↔ f y = 0 ∧ ∀ a, aux_sym_83 D (aux_decl_266 D (β a) f) y j) ∧ (∀ f, D.aux_sym_8435 f → ∀ y ∈ D.X, (∀ j, aux_sym_83 D f y j) → ∀ x ∈ D.X, f x = 0) ∧
  ∀ Γ ≤ D.aux_sym_5807 3, ∀ k f, complexDef_150 D Γ k f → ∀ γ ∈ Γ, ∀ y ∈ D.X, ∀ j, aux_sym_83 D f (aux_sym_47 γ y) j ↔ aux_sym_83 D f y j
def auxDef_13303 : Prop := auxDef_7314 S fun _ D Γ M w _ 𝔇 x δ => aux_sym_7179 (complexDef_360 M w Γ) x δ 𝔇 aux_sym_1812 aux_sym_4312 ∧ ∀ (r : aux_sym_7723 D M w) y j, r ∈ aux_sym_4312 y j ↔ aux_sym_83 D (aux_sym_262 r) y j
def auxDef_12293 : Prop := auxDef_7314 S fun _ D Γ M w _ 𝔇 x δ => ∀ U y₀, D.aux_sym_5787 U y₀ → (∃ y ∈ D.aux_sym_179 U y₀, aux_sym_262 (aeval x 𝔇) y ≠ 0) →
  ∃ J : Finset (aux_sym_8644 D), J.card + D.aux_sym_5355 U y₀ ≤ aux_decl_190 D ∧ ∀ k, ∀ g ∈ complexDef_360 M w Γ k, (∀ y ∈ D.aux_sym_179 U y₀, aux_sym_262 g y = 0 ∧ ∀ i ∈ J, aux_sym_262 (δ i g) y = 0) →
    ∀ i, ∀ y ∈ D.aux_sym_179 U y₀, aux_sym_262 (δ i g) y = 0
def auxDef_3369 : Prop := auxDef_7314 S fun c D Γ M w Y _ x _ => ∃ Δ : ℕ, Δ ≤ Y ^ c ∧ AuxNs2883 (complexDef_360 M w Γ) x Δ (Δ * M ^ D.n ^ 2)
def auxDef_5261 : Prop := auxDef_7314 S fun _ _ Γ M w _ _ x _ => ∃ q, 0 < q ∧ ∀ k, q ∣ k →
  complexDef_360 M w Γ k ≤ Submodule.span ℂ {r ∈ complexDef_360 M w Γ k | aux_sym_8743 x AuxNs7 r}
def auxDef_1254 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : AuxStruct54) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → AuxStruct76 S D Γ M w Ξ Y s 𝔇 β h → ∀ h_step_54160 ⊆ Ξ, ∀ d : ℕ, auxDef_150 D Γ h_step_54160 d →
  ∀ k j : ℕ, ∃ (ρ : ℕ) (Λ : aux_sym_7723 D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d * (k + j + 1) ^ aux_decl_190 D * Y ^ c ∧
    ∀ r ∈ complexDef_360 M w Γ k, Λ r = 0 → ∀ b ∈ h_step_54160, aux_sym_83 D (aux_sym_262 r) b j

def auxDef_1718 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : AuxStruct54) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → AuxStruct76 S D Γ M w Ξ Y s 𝔇 β h → ∀ h_step_54160 ⊆ Ξ,
  ∀ (h_step_45176 : Finset (aux_sym_3583 D.n ℝ)) (d Z R m k₀ : ℕ), (∀ b ∈ h_step_54160, AuxNs173 Y (s b)) → auxDef_150 D Γ h_step_54160 d → d * (Y + Z + m) ^ c < R → ∃ k : ℕ, k₀ < k ∧ ∃ F,
    complexDef_150 D Γ (w * k) F ∧ (∀ b ∈ h_step_54160, aux_sym_83 D F b (m * k)) ∧
    (∀ h_step_14826 : Finset _, ↑h_step_14826 ⊆ aux_sym_1032 Γ h_step_45176 → R ≤ h_step_14826.card → AuxNs3832 D Γ Z h_step_14826 → ∃ b ∈ h_step_14826, ¬ aux_sym_83 D F b (w * k)) ∧
    (∀ j : ℕ, ∀ T ⊆ Ξ, (∀ b ∈ T, ¬ aux_sym_83 D F b j) → ∃ (k' : ℕ) (G : _), k' ≤ (k + j) * Y ∧ complexDef_150 D Γ (w * k') G ∧
      AuxNs188 D.X ((k + j) * Y ^ c) k' G s ∧ (∀ b ∈ T, G b ≠ 0) ∧ ∀ y ∈ D.X, ∀ i, aux_sym_83 D F y (i + j) → aux_sym_83 D G y i) ∧
    ((∃ y ∈ D.X, F y ≠ 0) → ∃ (j : ℕ) (G : _), j ≤ (Y * M) ^ c ∧ D.AuxStruct153 3 j G ∧ (∃ y ∈ D.X, G y ≠ 0) ∧
      ∀ b ∈ Ξ, aux_sym_83 D F b k → G b = 0)
def auxDef_8993 : Prop := auxDef_10206 → algHomComplexDef_11 → logCoeffDef_2 → auxDef_11804 → auxDef_3595 → mvpolyAlgHomComplexDef_11 → finsetISupSumDef → auxDef_4428 S → auxDef_1462 → auxDef_13303 S → auxDef_3369 S → auxDef_5261 S → auxDef_1254 S → aux_sym_6966.complexDef_426 → auxDef_1718 S
def primeCoprimeFinsetDef : Prop := ∀ (D₀ D : AuxStruct54) n X Γ M (A : Finset (aux_sym_3340 D₀ D)), auxDef_194 D₀ → aux_sym_2639.submoduleLogCardDef Γ M A n X → ∀ α ∈ A,
  (∀ γ₀ ∈ D₀.aux_sym_5807 (M ^ 3), ∃ γ ∈ D.aux_sym_5807 M, α * aux_sym_3395 γ₀.1 = aux_sym_3395 γ.1 * α) ∧
    ∀ p E, p.Prime → M.Coprime p → ∀ g₀ ∈ aux_sym_6966.aux_sym_995 D₀ p E (M ^ 3), ∃ g ∈ aux_sym_6966.aux_sym_995 D p E M, α * g₀ = g * α
def aux_sym_3252 : Prop := ∀ D₀, aux_sym_10278.AuxNs363 D₀ → aux_sym_6966.aux_sym_9507 (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X →
  ∃ (r w : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxNs79 D 3 w z ((X + 2) ^ c) ∧ aux_sym_4529 D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇 β h, AuxStruct121 D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ aux_sym_9497 D 3 w s 𝔇 β h) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, aux_sym_8415 D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      aux_sym_6966.aux_sym_5800 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def auxDef_10420 : Prop := aux_sym_3252 S → auxDef_1718 S → primeCoprimeFinsetDef → auxDef_1462 → aux_sym_6966.auxDef_1957 → aux_sym_6966.finrankComplexDef_2 S → aux_sym_6966.auxDef_6581 → aux_sym_10278.complexDef_477 → aux_sym_2639.auxDef_6592 S
def auxDef_7626 : Prop := aux_sym_3252 S → auxDef_1718 S → primeCoprimeFinsetDef → auxDef_1462 → aux_sym_6966.auxDef_1957 → aux_sym_6966.finrankComplexDef_2 S → aux_sym_6966.auxDef_6581 → aux_sym_10278.complexDef_477 → aux_sym_2639.auxDef_5943 → aux_sym_2639.finrankCoprimeComplexDef S

end aux_sym_6671.aux_sym_9728
