import Proofs.NumberField.NumberFieldPlaceMvpoly148
import Proofs.Derivation.DerivationMvpolyPoly62

set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open Matrix Complex aux_sym_9078 aux_sym_2832 Filter Topology
open MvPolynomial (aeval)
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht finrankLogDef_3 aux_sym_7418 aux_sym_9930 aux_sym_3795 aux_decl_452 aux_decl_328)
open aux_sym_2832.aux_sym_7288.aux_sym_2880
open AuxNs893.H (aux_sym_6415 aux_sym_135)

def AuxNs4853 {γ ν : Type} [Fintype ν] (Y : ℕ) (κ : γ → ℂ) (x v : ν → ℂ) : Prop := ∃ y : ℂ → ν → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧
  HasDerivAt y v 0 ∧ ∀ f, aux_sym_10453 Y f → aeval (Sum.elim κ x) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim κ (y s)) f = 0
def aux_decl_24 {ι σ F : Type} [Field F] (y : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) (s : σ) (j : ι) : F :=
  -aeval (y ∘ aux_sym_8995 I j) (MvPolynomial.pderiv (some s) (P j)) / aeval (y ∘ aux_sym_8995 I j) (MvPolynomial.pderiv none (P j))
def aux_sym_8992 : Prop := ∀ (ι σ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F] (Y Z : ℕ) (z : ι → F) (I : σ → ι) P,
  AuxStruct76 Y Z z I P → aux_sym_6058 Y → Fintype.card ι ≤ Y → aux_sym_8248 20 Y ≤ Z → ∃ q : Set (MvPolynomial ι ℤ), (∀ f ∈ q, aeval z f = 0) ∧
    (∀ f, aux_sym_10453 Y f → aeval z f = 0 → f ∈ q) ∧ (∀ 𝒟, (∀ j, aux_sym_3308 MvPolynomial.X 𝒟 (MvPolynomial.rename (aux_sym_8995 I j) (P j)) ∈ q) →
      ∀ f ∈ q, aux_sym_3308 MvPolynomial.X 𝒟 f ∈ q) ∧ ∀ s, ∀ f ∈ q, ∃ f' ∈ q, ∀ (K : Type) [Field K] (y : ι → K),
      (∀ j, aeval (y ∘ aux_sym_8995 I j) (MvPolynomial.pderiv none (P j)) ≠ 0) →
        aeval y f' = (∏ j, aeval (y ∘ aux_sym_8995 I j) (MvPolynomial.pderiv none (P j))) * aux_sym_3308 y (aux_decl_24 y I P s) f
def auxDef_8815 : Prop := ∀ (γ ν : Type) [Fintype γ] [Fintype ν] (k : AuxStruct297) (X Y : ℕ) (κ : γ → k) (x : ν → k),
  AuxStruct23 X Y (Sum.elim κ x) → ∀ v ∈ aux_sym_10817 (aux_sym_8248 4 X) κ x, AuxNs4853 Y (aux_sym_135 κ) (aux_sym_135 x) (aux_sym_135 v)
def mvpolyComplexDerivDef_2 : Prop := ∀ (ι : Type) [Fintype ι] (k : AuxStruct297) (X Y : ℕ) (z : ι → k) (𝒟 : ι → MvPolynomial ι ℤ) (c : ℂ), AuxStruct23 X Y z →
  (∀ j, aux_sym_10453 Y (𝒟 j)) → (fun j => aeval z (𝒟 j)) ∈ submoduleFinsetAevalDef (aux_sym_8248 4 X) z → ∀ y : ℂ → ι → ℂ, y 0 = aux_sym_135 z →
  (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt y (fun j => c * aeval (y s) (𝒟 j)) s) →
    ∀ f, aux_sym_10453 Y f → aeval z f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (y s) f = 0
variable {g r M : ℕ}
def complexOptionDef_6 (N : ℕ) (T : aux_sym_3628 (g + r)) (c₀ : aux_sym_6554 r → aux_sym_6119 g M) : Prop := ∀ v : aux_sym_3063 g r M → ℂ,
  AuxNs4853 N (fun o : Option (aux_sym_6119 g M) => o.elim (aux_sym_7288.aux_sym_9820 M) (aux_sym_177 M (c₀ none) (aux_sym_358 T)))
    (fun p => aux_sym_2832.co M T p / aux_sym_2832.co M T (p.1, c₀ p.1)) v →
  ∃ Δ : aux_sym_3628 (g + r), Δ.IsSymm ∧ aux_sym_358 Δ = 0 ∧ ∀ p, v p = aux_decl_452 M (aux_sym_358 T) (c₀ p.1) (aux_sym_2814 T p.1) (aux_sym_2814 Δ p.1) p.2
def auxDef_1285 : Prop := ∀ g M, AuxNs34 7 g M → ∀ r R, aux_sym_9622 g r M R → ∀ T ∈ aux_sym_10858 g r, ∀ c₀ : aux_sym_6554 r → aux_sym_6119 g M,
  (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) → complexOptionDef_6 (E 10 R) T c₀
def aux_sym_1965 {ν : Type} {k : AuxStruct297} [NumberField k] (W : Submodule k (ν → k)) (x : ν → k) (aux_sym_8494 : ValuationSubring ℂ → Prop)
    (Y : ℝ) : Prop := ∀ (τ : Type) [Fintype τ] (ρ a n : ℕ) (d : Fin ρ → ν → k) (aux_sym_6360 : ν → Bool) (t : τ → k) (y y' : k),
  0 < a → ρ = Module.finrank k W → (∀ i, d i ∈ W) → y' ≠ 0 →
  (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, aux_sym_6360 j = true → x j ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
      (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ aux_sym_8494 O → v (x j) = 1) ∧ ∀ E R, AuxNs4682 v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
      aux_sym_10920 v (aux_sym_7274 aux_sym_6360 x d) (aux_sym_9956 v aux_sym_6360 x) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) → aux_sym_9766 (y / y') ≤ a * Y + n * (ht t + 1)

abbrev aux_sym_2711 (M : ℕ) (T : aux_sym_3628 (g + r)) := {c : aux_sym_6554 r → aux_sym_6119 g M // ∀ o, aux_sym_2832.co M T (o, c o) ≠ 0}
instance (T : aux_sym_3628 (g + r)) : Fintype (aux_sym_2711 M T) := Fintype.ofFinite _
structure AuxStruct232 (g r M : ℕ) (k : AuxStruct297) (X α : Type) where
  T : aux_sym_3628 (g + r)
  c₀ : aux_sym_2711 M T
  e : X → aux_sym_6554 r → ℤ
  𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_8800 g M
  W : aux_sym_6119 g M → aux_sym_8800 g M
  a : α → k
  ζ : k
  u : aux_sym_6119 g M → k
  x : aux_sym_2711 M T × (aux_sym_3063 g r M ⊕ X) → k
  A : aux_sym_6554 r → aux_sym_6119 g M → aux_sym_6119 g M → k
  aux_sym_8494 : ValuationSubring ℂ → Prop
namespace AuxStruct232
variable {k : AuxStruct297} {X α : Type} [Fintype X] [Fintype α] (D : AuxStruct232 g r M k X α)
abbrev aux_sym_7350 := aux_sym_2711 M D.T × (aux_sym_3063 g r M ⊕ X)
abbrev Φ := aux_sym_2711 M D.T × X
def auxDef_206 : α ⊕ Option (Fin 4 × aux_sym_6119 g M) → k := Sum.elim D.a (aux_sym_5827 D.ζ D.u 0 0)
def aux_sym_1797 (v : D.aux_sym_7350 → k) (p : aux_sym_3063 g r M) : k := ∑ c, D.A p.1 p.2 c * v (D.c₀, .inl (p.1, c))
def aux_sym_5926 (v : D.aux_sym_7350 → k) (j : D.Φ) : k := (D.x (j.1, .inr j.2))⁻¹ * v (j.1, .inr j.2)
def aux_decl_181 (δ : D.aux_sym_7350 → k) (φ : D.Φ → k) (c : aux_sym_2711 M D.T) (χ : X) : k := φ (c, χ) - ∑ o, D.e χ o *
  aeval (aux_sym_5827 D.ζ D.u (fun b => D.aux_sym_1797 δ (o, b)) fun b => D.x (c, .inl (o, b))) (D.W (c.1 o))
def aux_sym_6854 (v : D.aux_sym_7350 → k) (Δ : aux_sym_3628 (g + r)) : Prop := Δ.IsSymm ∧ aux_sym_358 Δ = 0 ∧ ∀ c : aux_sym_2711 M D.T,
  (∀ p, (v (c, .inl p) : ℂ) = aux_decl_452 M (aux_sym_358 D.T) (c.1 p.1) (aux_sym_2814 D.T p.1) (aux_sym_2814 Δ p.1) p.2) ∧
  ∀ χ, (D.aux_sym_5926 v (c, χ) : ℂ) = ∑ o, D.e χ o * aux_sym_2217 M D.T Δ (c.1 o) o 0 0
def auxDef_10927 (v : AbsoluteValue k ℝ) (c : aux_sym_2711 M D.T) : Prop := ∀ p, v (D.x (c, .inl p)) ≤ 1
structure AuxNs149 (N : ℕ) : Prop where
  aux_sym_7269 : aux_sym_6058 N
  card : 2 * Fintype.card D.aux_sym_7350 + Fintype.card (α ⊕ AuxNs4034 g r M X) ≤ N
  mem : D.T ∈ aux_sym_10858 g r
  ζ : (D.ζ : ℂ) = aux_sym_7288.aux_sym_9820 M
  u : ∀ c, (D.u c : ℂ) = aux_sym_177 M (D.c₀.1 none) (aux_sym_358 D.T) c
  x : ∀ c j, (D.x (c, j) : ℂ) = aux_sym_10007 c.1 D.e D.T j
  aux_sym_7230 : aux_sym_7179 (aux_sym_358 D.T) (D.c₀.1 none) D.𝒟 D.W
  sq : ∀ c, aux_sym_6415 N (D.W c) ∧ ∀ a b, aux_sym_6415 N (D.𝒟 c a b)
  e : ∀ χ, ∑ o, D.e χ o = 0 ∧ ∀ o, (D.e χ o).natAbs ≤ N
  cons : ∃ (n : ℤ) (s : Finset (aux_sym_9930 r)) (b : aux_sym_9930 r → X), n ≠ 0 ∧ n.natAbs ≤ N ∧
    ∀ χ o, n * D.e χ o = ∑ μ ∈ s, D.e χ (some μ) * D.e (b μ) o
  A : ∀ o w b, aux_decl_452 M (aux_sym_358 D.T) (D.c₀.1 none) 0 w b = ∑ c, D.A o b c * aux_decl_452 M (aux_sym_358 D.T) (D.c₀.1 o) (aux_sym_2814 D.T o) w c
  tan : complexOptionDef_6 N D.T D.c₀.1
  om : ∀ (v : AbsoluteValue k ℝ) E c o, AuxNs4682 v E → v 2⁻¹ ≤ E → (∀ b, v (D.u b) ≤ E ∧ v (D.u b)⁻¹ ≤ E) → D.auxDef_10927 v c →
    ∃ A : aux_sym_6119 g M → aux_sym_6119 g M → k, (∀ a b, v (A a b) ≤ E ^ N) ∧
      ∀ w b, aux_decl_452 M (aux_sym_358 D.T) (D.c₀.1 none) 0 w b = ∑ a, A b a * aux_decl_452 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) w a
  tor : ∀ (v : AbsoluteValue k ℝ) c χ (O : ValuationSubring ℂ), D.auxDef_10927 v c → (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ D.aux_sym_8494 O →
    v (D.x (c, .inr χ)) = 1
  par : ∀ (Δ : aux_sym_3628 (g + r)) (S : aux_sym_3628 r), Δ.IsSymm → aux_sym_358 Δ = 0 → S.IsSymm →
    (∀ f, aux_sym_10453 N f → aeval (Sum.elim (aux_sym_135 D.a) (aux_sym_10007 D.c₀.1 D.e D.T)) f = 0 →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (aux_sym_135 D.a) (aux_sym_10007 D.c₀.1 D.e (aux_sym_8474 D.T Δ S s))) f = 0) →
    ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_10007 D.c₀.1 D.e (aux_sym_8474 D.T Δ S s) j = aux_sym_10007 D.c₀.1 D.e D.T j
end AuxStruct232
def aux_sym_7508 (P : ∀ {g r M : ℕ} {k : AuxStruct297} [NumberField k] {X α γ : Type} [Fintype X] [Fintype α] [Fintype γ],
    AuxStruct232 g r M k X α → ℕ → (γ → k) → Prop) : Prop := ∀ g r M (k : AuxStruct297) [NumberField k] (X α γ : Type) [Fintype X] [Fintype α]
  [Fintype γ] (D : AuxStruct232 g r M k X α) N (κ : γ → k), D.AuxNs149 N → Set.range D.auxDef_206 ⊆ Set.range κ → P D N κ
def auxDef_10400 : Prop := aux_sym_7508 fun D N κ => ∀ X Y, N ≤ X → AuxStruct23 X Y (Sum.elim κ D.x) → ∀ v ∈ aux_sym_10817 (aux_sym_8248 4 X) κ D.x, ∃ Δ, D.aux_sym_6854 v Δ
def cardDef_59 : Prop := aux_sym_7508 fun {_ _ _ k} _ {_ _ γ} _ _ _ D N κ => ∀ (γ' : Type) [Fintype γ'] (κ' : γ' → k) Y δ Δ φ, N ≤ Y →
  Fintype.card γ ≤ Y → δ ∈ aux_sym_10817 Y κ D.x → D.aux_sym_6854 δ Δ → Set.range κ ∪ Set.range (D.aux_sym_1797 δ) ⊆ Set.range κ' →
  Sum.elim (0 : D.aux_sym_7350 → k) φ ∈ aux_sym_10817 (aux_sym_8248 9 Y) κ' (Sum.elim D.x (D.aux_sym_5926 δ)) →
    (fun j : D.aux_sym_7350 => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2) ∈ aux_sym_10817 Y κ D.x
def complexSumDef_10 : Prop := aux_sym_7508 fun {_ r M _} _ {_ _ _} _ _ _ D N κ => ∀ δ Δ φ, D.aux_sym_6854 δ Δ → Set.range (D.aux_sym_1797 δ) ⊆ Set.range κ →
  Sum.elim δ φ ∈ aux_sym_10817 (aux_sym_8248 9 N) κ (Sum.elim D.x (D.aux_sym_5926 δ)) → ∃ S : aux_sym_3628 r, S.IsSymm ∧ ∀ c χ, (D.aux_decl_181 δ φ c χ : ℂ) =
    ∑ o, D.e χ o * (aux_decl_328 M (aux_sym_358 D.T) (D.c₀.1 none) 0 (aux_sym_2814 Δ o) + 2 * Real.pi * I * (2 * aux_sym_154 S o))
def auxDef_11421 : Prop := aux_sym_7508 fun D N κ => ∀ X Y δ Δ φ, aux_sym_8248 9 N ≤ X → AuxStruct23 X Y (Sum.elim κ (Sum.elim D.x (D.aux_sym_5926 δ))) → D.aux_sym_6854 δ Δ →
  Set.range (D.aux_sym_1797 δ) ∪ Set.range (D.aux_decl_181 δ φ D.c₀) ⊆ Set.range κ →
  Sum.elim δ φ ∈ aux_sym_10817 (aux_sym_8248 4 X) κ (Sum.elim D.x (D.aux_sym_5926 δ)) → δ = 0
def AuxStruct232.AuxNs2654 {k : AuxStruct297} {X α : Type} (D : AuxStruct232 g r M k X α) {ρ : ℕ} (d : Fin ρ → D.aux_sym_7350 → k) : Prop :=
  ∃ I : Fin ρ → aux_sym_3063 g r M, (Matrix.of fun j i => D.aux_sym_1797 (d i) (I j)) = 1
def aux_sym_10207 : Prop := aux_sym_7508 fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.aux_sym_7350 → k)) (Y : ℝ), W ≠ ⊥ →
  (∀ v ∈ W, ∃ Δ, D.aux_sym_6854 v Δ) → aux_sym_1965 W D.x D.aux_sym_8494 Y → ht κ + 1 ≤ Y →
  (∃ δ ∈ W, δ ≠ 0 ∧ D.aux_sym_1797 δ = 0 ∧ D.aux_decl_181 δ 0 D.c₀ = 0 ∧ ht (D.aux_sym_5926 δ) ≤ aux_sym_8248 9 N * Y) ∨ ∃ (ρ : ℕ) (d : Fin (ρ + 1) → D.aux_sym_7350 → k),
    ρ + 1 = Module.finrank k W ∧ (∀ i, d i ∈ W) ∧ D.AuxNs2654 d ∧ ht (D.aux_sym_1797 (d 0)) ≤ aux_sym_8248 9 N * Y
def auxDef_4493 : Prop := aux_sym_7508 fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.aux_sym_7350 ⊕ D.Φ → k)) (Y : ℝ) ρ
  (d : Fin (ρ + 1) → D.aux_sym_7350 → k) (φ : Fin (ρ + 1) → D.Φ → k), ρ + 1 = Module.finrank k W →
  (∀ i, Sum.elim (d i) (φ i) ∈ W ∧ ∃ Δ, D.aux_sym_6854 (d i) Δ) → D.AuxNs2654 d → Set.range (D.aux_sym_1797 (d 0)) ⊆ Set.range κ →
  (∀ c, D.aux_decl_181 (d 0) (φ 0) c = D.aux_decl_181 (d 0) (φ 0) D.c₀) → aux_sym_1965 W (Sum.elim D.x (D.aux_sym_5926 (d 0))) D.aux_sym_8494 Y → ht κ + 1 ≤ Y →
    ht (D.aux_decl_181 (d 0) (φ 0) D.c₀) ≤ aux_sym_8248 9 N * Y
def auxDef_11668 : Prop := aux_sym_7508 fun {_ _ _ k} _ {_ _ _} _ _ _ D N _ => ∀ t, aux_sym_7418 k D.aux_sym_8494 t →
  ht D.x ≤ E 3 N * (ht D.auxDef_206 + (finrankLogDef_3 k + t + Module.finrank ℚ k))
def auxDef_6280 : Prop := auxDef_11668 → auxDef_2190

end AuxNs893.AuxNs643
