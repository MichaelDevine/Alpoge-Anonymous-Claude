import Proofs.NumberField.NumberFieldMvpolyMatrix135
import Proofs.MvPolynomial.MvpolyMatrixSubmonoid

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
variable {g : AuxStruct92} {D : AuxStruct54}
structure aux_sym_10005 (g : AuxStruct92) where
  c : ℂ
  R : ℝ
  β : ℂ → complexDef_360 g
def aux_sym_10005.aux_decl_7 (a : aux_sym_10005 g) : Prop := 0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) g.X
def aux_sym_10005.aux_sym_192 (γ : aux_sym_5458 g) (a : aux_sym_10005 g) : aux_sym_10005 g := ⟨a.c, a.R, auxDef_2809 γ ∘ a.β⟩
def AuxStruct17 (a b : aux_sym_10005 g) : Prop := a.aux_decl_7 ∧ b.aux_decl_7 ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def mvpolySubgroupSubmonoidDef_4 : Prop := ∃ C : ℕ, ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h Δ : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)) (b o : d → ℂ) (ρ Y : ℝ), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → (∀ o, eval o Δ ≠ 0 → AuxNs6603 h b o) → eval o Δ ≠ 0 →
  (aux_sym_1389 h b o).Finite → (aux_sym_1389 h b o).Nonempty → complexNormDef_29 (aux_sym_1389 h b o) ρ → 1 ≤ Y → ((aux_sym_1389 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  subgroupFinsetCardDef Y S Γ → (∃ q, (b, q) ∈ S) → ∃ (a : aux_sym_10005 g) (k : ℕ), a.aux_decl_7 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧ Submonoid.closure {γ : Γ | AuxNs1675 AuxStruct17 k a (a.aux_sym_192 γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', AuxNs1675 AuxStruct17 k a a' ∧ a'.β a'.c = auxDef_2809 γ q.1
def aux_sym_5368 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (aux_sym_953 g (Option d) e))
  (Γ : Subgroup (aux_sym_5458 g)) (X r : ℝ) (y : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → subgroupFinsetCardDef X S Γ → (∀ u ∈ AuxNs14, eval (aux_sym_7026 r y u) h ≠ 0) →
  (∀ u ∈ AuxNs14, ∀ q, (aux_sym_7026 r y u, q) ∈ S → ∃ β, AuxNs364 S r y β ∧ β u = q) ∧
    ∀ β, AuxNs364 S r y β → (∀ β', AuxNs364 S r y β' → ∀ γ ∈ Γ, β' I = aux_sym_5466 γ (β I) → ∀ u ∈ AuxNs14, β' u = aux_sym_5466 γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β (u + m) = aux_sym_5466 T (β u)
def aux_sym_2883 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y ∈ D.X, (D.aux_sym_6532 y).PosDef ∧ ∀ y' ∈ D.X, (ad D.L ℝ y *ᵥ y' = 0 → y = y') ∧
  ∀ κ, Eqv D κ y y' → (∀ γ ∈ D.aux_sym_5807 3, Eqv D κ (aux_sym_47 γ y) (aux_sym_47 γ y')) ∧ ∀ B, 2 ≤ B → κ ≤ B → ‖y‖ ≤ B → ‖y'‖ ≤ B ^ c ∧
    ∀ γ ∈ D.aux_sym_5807 3, y' = aux_sym_47 γ y → aux_sym_5701 (B ^ c) γ.1 ∧ aux_sym_5701 (B ^ c) (γ⁻¹).1
def auxDef_10752 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ) (c : ℕ), aux_sym_4569 4 (T - 1) →
  (∀ n : ℕ, aux_sym_5701 (C * (n + 1) ^ c) (T ^ n)) → IsNilpotent (T - 1) ∧ (c = 0 → T = 1)
def complexDef_431 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ (m : ℕ) (β : ℂ → aux_sym_3583 D.n ℝ) (T : D.aux_sym_5807 3), Set.MapsTo β AuxNs14 D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) AuxNs14 → 0 < m → aux_sym_2711 4 T.1.1 1 → (∀ u ∈ AuxNs14, β (u + m) = aux_sym_47 T.1 (β u)) →
  IsNilpotent (T.1.1 - 1) ∧ (T = 1 → ∃ b, AuxNs6770 D β b) ∧ (AuxNs3567 D β → T = 1) ∧ Eqv D ((m + 2) ^ c) (β I) (aux_sym_47 T.1 (β I)) ∧
    ∀ b, AuxNs6770 D β b → Eqv D ((m + 2) ^ c) (β I) b
def auxDef_5406 : Prop := F.aux_sym_3085 → aux_sym_298.auxDef_11976 → auxDef_8825 → aux_sym_2883 → auxDef_10752 → complexDef_431
def aux_sym_7674 {n : ℕ} (y : aux_sym_5046 n ℤ) : aux_sym_5046 n ℝ := y.map Int.cast
def submoduleDef_133 {n : ℕ} (Λ : Set (aux_sym_5046 n ℤ)) : Submodule ℝ (aux_sym_5046 n ℝ) := Submodule.span ℝ (aux_sym_7674 '' Λ)
def aux_sym_4596 (a b : aux_sym_3583 D.n ℝ) : Module.End ℝ (aux_sym_5046 D.n ℝ) := LinearMap.mulLeft ℝ (ad D.L ℝ a) - LinearMap.mulRight ℝ (ad D.L ℝ b)
def Stab {n : ℕ} (φ : Module.End ℝ (aux_sym_5046 n ℝ)) (Λ : Set (aux_sym_5046 n ℤ)) : Prop := ∀ y ∈ submoduleDef_133 Λ, φ y ∈ submoduleDef_133 Λ
section
variable {G : Type} [Group G]
def AuxNs262 (σ σ' : G →* D.aux_sym_5807 3) (Λ : Set (aux_sym_5046 D.n ℤ)) : Prop := ∀ γ, ∀ y ∈ Λ, (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 ∈ Λ
structure AuxStruct302 (ρ : Bool → G →* D.aux_sym_5807 3) (𝒯 : Set (Bool → aux_sym_3583 D.n ℝ)) : Prop where
  mem : ∀ τ ∈ 𝒯, (∀ j, τ j ∈ D.X) ∧ ∀ γ, (fun j => aux_sym_47 (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, aux_sym_2711 4 (ρ j γ).1.1 1
  key : ∀ i j Λ, AuxNs262 (ρ j) (ρ i) Λ → ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (aux_sym_4596 (τ j - τ' j) (τ i - τ' i)) Λ
  split : ∃ Z, (∀ γ, aux_sym_47 (ρ false γ).1 Z = Z) ∧ ∀ Λ, AuxNs262 (ρ false) (ρ false) Λ → ∀ τ ∈ 𝒯, Stab (aux_sym_4596 (τ false - Z) (τ false - Z)) Λ
def Core (σ : G →* D.aux_sym_5807 3) (v : aux_sym_5046 D.n ℤ) (y : aux_sym_3583 D.n ℝ) : Prop :=
  ∃ x, (∀ γ, aux_sym_4596 (aux_sym_47 (σ γ).1 x) (aux_sym_47 (σ γ).1 x) (aux_sym_7674 v) = 0) ∧ ad D.L ℝ y *ᵥ x ≠ 0
def AuxStruct242 (σ : G →* D.aux_sym_5807 3) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, aux_sym_5701 B (σ a).1.1 ∧ aux_sym_5701 B (σ a)⁻¹.1.1
end
def aux_sym_9687 {d e : Type} (R : aux_sym_7730 D g) (S : Set (aux_sym_953 g d e)) : Set (Bool → aux_sym_3583 D.n ℝ) :=
  closure ((fun p j => R.pt j p.2.1) '' S) ∩ {τ | ∀ j, τ j ∈ D.X}
def aux_sym_74 (R : aux_sym_7730 D g) (Γ : Subgroup (aux_sym_5458 g)) (j : Bool) : Γ →* D.aux_sym_5807 3 := (R.ρ j).comp Γ.subtype
def auxDef_4949 : Prop := ∀ (D : AuxStruct54) (g : AuxStruct92) (R : aux_sym_7730 D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e)) Γ,
  MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, aux_sym_2711 4 (R.ρ j γ).1.1 1) → AuxStruct302 (aux_sym_74 R Γ) (aux_sym_9687 R S)
def auxDef_1000 : Prop := F.aux_sym_3085 → F.aux_sym_3740 → F.AuxNs5713 → F.aux_sym_11004 → F.aux_sym_2246 → aux_sym_298.auxDef_11976 → aux_sym_10665.complexNormDef_28 → aux_sym_298.aux_sym_4376 → mvpolyComplexDef_25 → auxDef_4949
def submonoidDef_9 (P : ∀ (D : AuxStruct54) (_ : ℕ) (G : Type) [Group G], (Bool → G →* D.aux_sym_5807 3) → Set (Bool → aux_sym_3583 D.n ℝ) → Set G → ℝ → Prop) : Prop :=
  ∀ D : AuxStruct54, ∃ c : ℕ, ∀ (G : Type) [Group G] ρ 𝒯 A B, AuxStruct302 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → P D c G ρ 𝒯 A B
def auxDef_144 : Prop := ∀ n, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → aux_sym_5046 n ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → auxDef_8998 y → 2 ≤ B → (∀ k γ, AuxNs457 A k γ → aux_sym_5701 (B ^ (k + 1)) (y γ)) →
  ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∀ φ : aux_sym_5046 n ℤ →+ aux_sym_5046 n (ZMod l),
    (∀ γ, φ (y γ) = 0) ∨ aux_sym_907 K c fun γ => φ (y γ) = 0
def auxDef_12405 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.aux_sym_5807 3) (A : Set G) (y : aux_sym_5046 D.n ℤ) (B : ℝ), 2 ≤ B →
  aux_sym_5701 B y → AuxStruct242 σ A B → AuxStruct242 σ' A B → let o := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1
  (∀ k γ, AuxNs457 A k γ → aux_sym_5701 ((B ^ c) ^ (k + 1)) (o γ) ∧ AuxStruct242 σ {γ} ((B ^ c) ^ (k + 1))) ∧ ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧
    (∀ i, AuxNs457 A c (w i)) ∧ LinearIndependent ℝ (fun i => aux_sym_7674 (o (w i))) ∧ ∀ γ ∈ Submonoid.closure A, aux_sym_7674 (o γ) ∈ submoduleDef_133 (Set.range (o ∘ w))
def auxDef_3040 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ U y N v, D.aux_sym_5787 U y → D.AuxNs244 U N v → (∀ B, 2 ≤ B → ‖y‖ ≤ B → aux_sym_5701 (N * B ^ c) v) ∧
  (∀ x, aux_sym_4596 x x (aux_sym_7674 v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ aux_sym_8218 a ∈ aux_sym_4713 U) ∧
  ∀ γ ∈ D.aux_sym_5807 3, D.AuxNs244 (U.map (aux_sym_5088 γ).mulVecLin) N (γ.1 * v * (γ⁻¹).1)
def linIndepDef_5 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → aux_sym_5046 D.n ℤ) (B : ℝ), D.aux_sym_5787 U y → D.AuxNs244 U N v → 2 ≤ B →
  (N : ℝ) ≤ B → (∀ i, aux_sym_5701 B (x i)) → LinearIndependent ℝ (fun i => aux_sym_7674 (x i)) → Stab (aux_sym_4596 y y) (Set.range x) →
  (∀ z ∈ submoduleDef_133 (Set.range x), Commute z (aux_sym_7674 v)) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Commute (aux_sym_3555 l (x i)) (aux_sym_3555 l v)) → l ∣ m
def AuxNs2308 : Prop := submonoidDef_9 fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.aux_sym_5787 U (s false) → D.AuxNs244 U N v → (N : ℝ) ≤ B → AuxStruct242 (ρ false) A B →
  (AuxStruct242 (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l v', (∀ γ, aux_sym_3555 l (ρ true γ * (ρ false γ)⁻¹).1.1 * aux_sym_3555 l v = v' * aux_sym_3555 l (ρ true γ * (ρ false γ)⁻¹).1.1) → l ∣ m) ∧
  ∀ T, aux_sym_5701 B (ρ false T).1.1 → ρ false T ≠ 1 → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l, (∀ γ, Commute (aux_sym_3555 l (ρ false (γ * T * γ⁻¹)).1.1) (aux_sym_3555 l v)) → l ∣ m
def auxDef_4591 : Prop := F.aux_sym_3085 → aux_sym_2883 → auxDef_10752 → auxDef_12405 → linIndepDef_5 → AuxNs2308
def auxDef_11421 : Prop := submonoidDef_9 fun D c _ _ ρ 𝒯 _ B => ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯, ∀ U N v U' (N' : ℕ), auxDef_4041 D U (s false) → D.AuxNs244 U N v →
  Core (ρ false) v (s false) → auxDef_4041 D U' (τ false) → D.AuxNs313 U' N' → (N' : ℝ) ≤ B → D.aux_sym_5787 U' (s false) → aux_sym_270 D (s false) (B ^ c)
def auxDef_1234 : Prop := F.aux_sym_3085 → F.aux_sym_3740 → F.aux_sym_10759 → F.AuxNs5713 → F.AuxNs5361 → auxDef_3040 → auxDef_9569 → auxDef_11421
def aux_sym_4364 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ z : aux_sym_5046 D.n ℝ, ∃ F : Bool → aux_sym_5046 D.n (MvPolynomial (Fin D.n) ℂ), ∀ y ∈ D.X,
  let f := fun b => (F b).map (eval (D.co D.y₀ y))
  (aux_sym_4596 y y z = 0 → f = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → (aux_sym_5701 μ z → ∀ b, aux_sym_5701 (B ^ c * μ) (f b)) ∧
    (‖y‖ ≤ B → (∀ b, aux_sym_5701 μ (f b)) → aux_sym_5701 (B ^ c * μ) (aux_sym_4596 y y z))
def auxDef_11669 : Prop := submonoidDef_9 fun _ c _ _ ρ 𝒯 A B => ∀ (η : ℝ) v, AuxStruct242 (ρ false) A B → aux_sym_5701 B v → ∀ τ ∈ 𝒯, ‖τ false‖ ≤ B →
  aux_sym_4596 (τ false) (τ false) (aux_sym_7674 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, AuxNs457 A c γ →
    aux_sym_5701 η (aux_sym_4596 (aux_sym_47 (ρ false γ).1 (τ false)) (aux_sym_47 (ρ false γ).1 (τ false)) (aux_sym_7674 v))) → ∀ τ' ∈ 𝒯, aux_sym_4596 (τ' false) (τ' false) (aux_sym_7674 v) = 0
def auxDef_2963 : Prop := F.aux_sym_3085 → aux_sym_9078.aux_sym_6091.submoduleLinIndepSumDef → auxDef_12405 → auxDef_11669
structure AuxStruct77 (c₀ : ℕ) (R : aux_sym_7730 D g) (Γ : Subgroup (aux_sym_5458 g)) (𝒯 : Set (Bool → aux_sym_3583 D.n ℝ)) (A : Set Γ) (a : aux_sym_10005 g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  aux_sym_425 : AuxStruct302 (aux_sym_74 R Γ) 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.aux_decl_7 ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, (R.pt · (a.β t)) ∈ 𝒯
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, AuxNs1675 AuxStruct17 k a (a.aux_sym_192 γ.1)
  aux_sym_6827 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.AuxStruct232 (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def aux_sym_8136 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ (g : AuxStruct92) (R : aux_sym_7730 D g) k (a : aux_sym_10005 g), a.aux_decl_7 →
  (∀ b, AuxNs1675 AuxStruct17 k a b → b.aux_decl_7 ∧ ∀ t ∈ closedBall b.c (b.R / 2), ∀ j, Eqv D (2 ^ (c * (k + 1))) (R.pt j (a.β a.c)) (R.pt j (b.β t))) ∧
  ∀ (Γ : Subgroup (aux_sym_5458 g)) (A : Set Γ) m γ, (∀ δ ∈ A, AuxNs1675 AuxStruct17 k a (a.aux_sym_192 δ.1)) → AuxNs457 A m γ → AuxNs1675 AuxStruct17 (m * (k + 1) + 1) a (a.aux_sym_192 γ.1)
def auxDef_5087 : Prop := auxDef_8825 → aux_sym_2883 → aux_sym_8136
def aux_sym_7279 : Prop := ∀ (D : AuxStruct54) c₀, ∃ c : ℕ, ∀ (g : AuxStruct92) (R : aux_sym_7730 D g) Γ 𝒯 A a (Y : ℝ), AuxStruct77 c₀ R Γ 𝒯 A a Y →
  ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∃ τ ∈ 𝒯, ∃ (U : _) (N : ℕ), auxDef_4041 D U (τ false) ∧ D.AuxNs313 U N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, D.aux_sym_5787 U (τ' false)
def auxDef_10841 : Prop := F.aux_sym_3740 → aux_sym_9078.aux_sym_6091.aux_sym_8464 → aux_sym_2883 → aux_sym_8136 → auxDef_3040 → aux_sym_4364 → auxDef_11669 → aux_sym_7279
def auxDef_2002 : Prop := F.aux_sym_3085 → F.aux_sym_3740 → F.aux_sym_11004 → aux_sym_298.auxDef_1825 → aux_sym_9078.aux_sym_6091.aux_sym_4503 → aux_sym_9078.aux_sym_6091.auxDef_3543 → auxDef_8825 → mvpolySubgroupSubmonoidDef_4 → aux_sym_5368 → aux_sym_2883 → complexDef_431 → auxDef_4949 → auxDef_144 → auxDef_12405 → auxDef_3040 →
  AuxNs2308 → auxDef_11421 → aux_sym_8136 → aux_sym_7279 → auxDef_11478
theorem aux_sym_4785 (ht : auxDef_3133) (sz : ∀ S, aux_sym_7072 S) (aux_sym_6549 : auxDef_3294) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853) (cls : auxDef_6581) (s1 : AuxNs2056 true) (s2 : AuxNs2056 false)
    (aux_sym_1814 : auxDef_3158) (aux_sym_4629 : finrankDef_51) (aux_sym_5630 : auxDef_10135) (aux_sym_10448 : ∀ S, auxDef_1514 S) (S : aux_sym_10109) (e : auxDef_37 S) : aux_sym_6091 S :=
  ht S (sz S) (aux_sym_6549 aux_sym_10256 aux_sym_5212 cls s1 s2 S (aux_sym_1814 aux_sym_10256 aux_sym_4629 aux_sym_5630 S) (aux_sym_10448 S) e)
end aux_sym_6671.aux_sym_4730
