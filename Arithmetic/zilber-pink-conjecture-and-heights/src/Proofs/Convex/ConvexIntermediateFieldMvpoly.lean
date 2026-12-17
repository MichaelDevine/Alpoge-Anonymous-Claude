import Proofs.IntermediateField.IntermediateFieldMvpolySubgroupDefs
import Proofs.Scheme.SchemeIntermediateFieldMvpoly5
import Proofs.MvPolynomial.MvpolyMatrixRingHom40

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6211
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial Filter Topology
open aux_sym_9078 (aux_sym_5591)
open AuxNs6332 (aux_sym_10149)
open AuxStruct23 (aux_sym_4778 aux_sym_7418)

section
variable {κ μ : Type} [Fintype μ] {N : ℕ} (Φ : MvPolynomial (κ ⊕ Option μ) ℂ)
def ev (x : κ → ℂ) (t₀ : ℂ) (t : μ → ℂ) : ℂ := eval (Sum.elim x fun o => o.elim t₀ t) Φ
def aux_sym_7730 (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ t₀ t, ev Φ x t₀ t = ∏ q, (t₀ - t ⬝ᵥ u q)
def aux_sym_3475 (j : ℕ) (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ s : ℂ, s ≠ 0 → aux_sym_7730 Φ (s • x) (s ^ j • u)
variable (D : AuxStruct54) (M k : ℕ) (u : aux_sym_3583 D.n ℝ → Fin N → μ → ℂ)
def aux_sym_8306 (γ : aux_sym_5527 D.n) (q q' : Fin N) : Prop := ∀ y ∈ D.X, u (aux_sym_47 γ y) q = D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ k • u y q'
def AuxStruct242 : Prop := (∀ q a, (u · q a) ∈ D.aux_sym_4913) ∧ ∀ γ ∈ D.aux_sym_5807 M, ∃ e : Equiv.Perm (Fin N), ∀ q, aux_sym_8306 D k u γ q (e q)
def aux_sym_8690 (Γ : Subgroup (aux_sym_5527 D.n)) (o : Fin N) : Prop := AuxStruct242 D M k u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ Γ ≤ D.aux_sym_5807 M ∧
  (∀ γ ∈ D.aux_sym_5807 M, γ ∈ Γ ↔ aux_sym_8306 D k u γ o o) ∧ ∀ q, ∃ γ ∈ D.aux_sym_5807 M, aux_sym_8306 D k u γ o q
variable [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (j : ℕ)
def aux_sym_9773 : Prop := (∀ y ∈ D.X, aux_sym_3475 Φ j (θ y) (u y)) ∧ ∃ C : ℝ, ∀ y ∈ D.X, ‖u y‖ ≤ C * ‖θ y‖ ^ j
end
def aux_sym_529 {κ μ : Type} (𝒯 : Finset (Finset κ)) (j : ℕ) (x : κ → ℂ) (v : μ → ℂ) (c : {p : κ // {p} ∈ 𝒯} × (κ ⊕ μ)) : ℂ :=
  c.2.elim (fun i => x c.1 ^ j * x i) fun a => x c.1 * v a
section
variable (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n)) (w : ℕ) {ι : Type} [Fintype ι] (Z : aux_sym_3583 D.n ℝ → ι → ℂ)
def aux_sym_8954 : Prop := ∀ i φ, φ ∈ D.aux_sym_4913 → aux_sym_4778 D Γ (w * i) φ → ∀ x ∈ D.X, ∃ (e : ℕ) (P Q : MvPolynomial ι ℂ), P.IsHomogeneous (e + i) ∧
  Q.IsHomogeneous e ∧ eval (Z x) Q ≠ 0 ∧ ∀ y ∈ D.X, φ y * eval (Z y) Q = eval (Z y) P
structure aux_sym_7723 (b : ℕ) : Prop where
  aux_sym_4243 : ∀ i, D.aux_sym_8435 (Z · i) ∧ aux_sym_4778 D Γ w (Z · i) ∧ aux_sym_10665.aux_sym_5701 D w (Z · i)
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, aux_sym_5591 (Z x) (Z y) → ∃ γ ∈ Γ, y = aux_sym_47 γ x
  aux_sym_4418 : ∃ S : Set ι, (∀ y ∈ D.X, ∃ p ∈ S, Z y p ≠ 0) ∧ ∀ z : ι → ℂ, (∃ p ∈ S, z p ≠ 0) →
    (∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (Z y) P = 0) → eval z P = 0) → z ∈ aux_sym_10149 D.X Z
  aux_sym_7769 : aux_sym_7604 b (· ∈ aux_sym_10149 D.X Z)
end
def auxDef_9744 (P : ∀ (D : AuxStruct54) (_ _ r : ℕ), (aux_sym_3583 D.n ℝ → Fin r → ℂ) → Finset (Finset (Fin r)) → Prop) : Prop :=
  ∀ (D : AuxStruct54) M k r θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → aux_sym_7418 D M θ k → P D M k r θ 𝒯
def Pair {n : ℕ} (L : MatrixSumStruct n) (J : Fin n → ℝ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r r' : ℕ) (Θ : Fin r' → aux_sym_2504 L J → ℂ) (θ : Fin r → aux_sym_2504 L J → ℂ) (g : Fin r → Fin r') (ζ : ℂ) (Z : (Fin n → ℝ) → Fin r' → ℂ),
    g.Injective ∧ MvpolyComplexCardStruct2 L J Θ Λ R ζ ∧ AuxNs400 L J θ M R ζ ∧
      ∀ y ∈ aux_sym_94 L J, aux_decl_194 L J Θ {y} = aux_sym_10149 {y} Z ∧ aux_decl_194 L J θ {y} = aux_sym_10149 {y} fun x => Z x ∘ g

def auxDef_6410 : Prop := auxDef_9744 fun D M k r _ _ => ∀ Γ ≤ D.aux_sym_5807 M, ∀ b w, aux_sym_6058 b → D.n ≤ b → r ≤ b → k ≤ b → A 1 b ≤ w → ∀ y ∈ D.X,
  ∃ f ∈ D.aux_sym_4913, aux_sym_4778 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.aux_sym_5807 M, β ∉ Γ → f (aux_sym_47 β y) = 0
def complexDef_325 : Prop := ∀ (D : AuxStruct54) M w d, ∀ Γ ≤ D.aux_sym_5807 M, 3 ∣ M → Γ.relIndex (D.aux_sym_5807 M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, aux_sym_10278.aux_sym_4509 D Γ 1 w (f · i)) → aux_sym_6445.aux_sym_7591 D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.aux_sym_4913, aux_sym_4778 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.aux_sym_5807 M, β ∉ Γ → f (aux_sym_47 β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.aux_sym_5807 M)) → Fin m → ℂ), ∃ o, aux_sym_8690 D M w u Γ o
def auxDef_3028 : Prop := ∀ (D : AuxStruct54) M k (κ μ : Type) [Fintype μ] (θ : _ → κ → ℂ) j N (u : _ → Fin N → μ → ℂ), aux_sym_7418 D M θ k → AuxStruct242 D M (k * j) u →
  ∃ Φ : MvPolynomial (κ ⊕ Option μ) ℂ, Φ.totalDegree ≤ N * (j + 1) ∧ ∀ y ∈ D.X, aux_sym_3475 Φ j (θ y) (u y)
def auxDef_13631 : Prop := ∀ (κ μ : Type) [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) x (u : Fin N → μ → ℂ), aux_sym_7730 Φ x u →
  (∀ v, (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = u q) ∧ (u.Injective → (∃ t, Function.Injective fun q => t ⬝ᵥ u q) ∧
    ∀ u' : Fin N → μ → ℂ, aux_sym_7730 Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e) ∧ ∀ t q,
      ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t = ∏ q' ∈ Finset.univ.erase q, (t ⬝ᵥ u q - t ⬝ᵥ u q') ∧
        ∀ a, ev (pderiv (.inr (some a)) Φ) x (t ⬝ᵥ u q) t = -(u q a * ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t)
def aux_sym_672 : Prop := ∀ e (κ μ : Type) [Fintype κ] [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (x : (Fin e → ℂ) → κ → ℂ) w u₀,
  AnalyticAt ℂ x w → aux_sym_7730 Φ (x w) u₀ → u₀.Injective → (∀ᶠ v in 𝓝 w, ∃ u : Fin N → μ → ℂ, aux_sym_7730 Φ (x v) u) →
    ∃ u : _ → Fin N → μ → ℂ, AnalyticAt ℂ u w ∧ u w = u₀ ∧ ∀ᶠ v in 𝓝 w, aux_sym_7730 Φ (x v) (u v)
def auxDef_11167 : Prop := ∀ e (σ I : Type) [Fintype σ] [Finite I] [Nonempty I] (Ω : Set (Fin e → ℂ)) (S : (Fin e → ℂ) → Set (σ → ℂ)), IsOpen Ω →
  Convex ℝ Ω → (∀ w ∈ Ω, ∃ g : I → (Fin e → ℂ) → σ → ℂ, (∀ i, AnalyticAt ℂ (g i) w) ∧ (Function.Injective fun i => g i w) ∧
    ∀ᶠ v in 𝓝 w, S v = Set.range (g · v)) → ∃ g, AnalyticOnNhd ℂ g Ω ∧ ∀ v ∈ Ω, g v ∈ S v
def auxDef_13910 : Prop := ∀ (D : AuxStruct54) M k (κ μ : Type) [Fintype κ] [Fintype μ] (θ : _ → κ → ℂ) j N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ),
  (∀ i, D.AuxStruct153 M k (θ · i)) → (∀ y ∈ D.X, θ y ≠ 0 ∧ ∃ u : Fin N → μ → ℂ, u.Injective ∧ aux_sym_3475 Φ j (θ y) u) →
    ∃ u : _ → Fin N → μ → ℂ, AuxStruct242 D M (k * j) u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ aux_sym_9773 Φ D u θ j
def auxDef_6918 : Prop := ∀ (σ : Type) [Fintype σ] R t (S : (σ → ℂ) → Prop) (E : (σ → ℂ) × (σ → ℂ) → Prop), aux_sym_6058 R → Fintype.card σ ≤ R → t ≤ R →
  aux_sym_7604 R S → aux_sym_7604 R E → (∀ a : Fin (t + 1) → σ → ℂ, (∀ i, S (a i)) → ∃ i l, i ≠ l ∧ E (a i, a l)) →
    ∀ a, S a → ∃ a', S a' ∧ auxDef_6426 ℂ (A 9 R) a' ∧ (E (a, a') ∨ E (a', a))
def auxDef_13116 : Prop := auxDef_9744 fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, aux_sym_6058 b → D.n + r + j + N + m ≤ b → subgroupDef_26 D M b →
  aux_sym_7604 b (· ∈ aux_sym_10149 D.X θ) → aux_sym_8690 D M (k * j) u Γ o → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o', AuxNs30 (A 20 b) Φ ∧ aux_sym_8690 D M (k * j) u' Γ o' ∧ aux_sym_9773 Φ D u' θ j
def aux_sym_8754 : Prop := auxDef_9744 fun D M k r θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, 0 < j → aux_sym_6058 b →
  r + j + m ≤ b → aux_sym_7604 b (· ∈ aux_sym_10149 D.X θ) → AuxNs30 b Φ → aux_sym_8690 D M (k * j) u Γ o → aux_sym_9773 Φ D u θ j →
    aux_sym_7723 D Γ (k * (j + 1)) (fun y => aux_sym_529 𝒯 j (θ y) (u y o)) (A 1 b)
def auxDef_9754 : Prop := auxDef_9744 fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → aux_sym_8690 D M (k * j) u Γ o →
  aux_sym_8954 D Γ (k * (j + 1)) fun y => aux_sym_529 𝒯 j (θ y) (u y o)
def complexDef_479 : Prop := ∀ b, aux_sym_6058 b → ∃ ζ, ∀ (D : AuxStruct54), ∀ Γ ≤ D.aux_sym_5807 1, ∀ w (ι : Type) [Fintype ι] (Z : _ → ι → ℂ) r (e : Fin r ≃ ι), 0 < w →
  w + r ≤ b → aux_sym_7723 D Γ w Z b → aux_sym_8954 D Γ w Z → ∃ Θ : Fin r → aux_sym_2504 D.L D.y₀ → ℂ, MvpolyComplexCardStruct2 D.L D.y₀ Θ Γ (A 20 b) ζ ∧
    ∀ y ∈ D.X, aux_decl_194 D.L D.y₀ Θ {y} = aux_sym_10149 {y} fun x => Z x ∘ e
def AuxNs4361 : Prop := ∀ n (L : MatrixSumStruct n) J r (θ : Fin r → aux_sym_2504 L J → ℂ) Λ R ζ Γ V, MvpolyComplexCardStruct2 L J θ Λ R ζ → Λ ≤ Γ → aux_sym_223 L J Γ V →
  ∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), AuxNs317 D K ∧ ζ ∈ K ∧ mvpolyComplexCoeffDef_13 L J θ K δ V
def auxDef_3002 : Prop := AuxNs366 fun L J M s => ∀ Γ, AuxNs73 L J Γ s → Pair L J (Γ ⊓ aux_sym_5807 L J M) M (aux_sym_10288 s)
def auxDef_14177 : Prop := auxDef_6410 → complexDef_325 → auxDef_13116 → aux_sym_8754 → auxDef_9754 → complexDef_479 → ∀ F, AuxStruct123 F → aux_sym_6445.auxDef_12427 F → auxDef_3002
def auxDef_5734 : Prop := AuxNs4361 → auxDef_3002 → AuxNs896 → complexDef_270

end aux_sym_4729.AuxNs6211
