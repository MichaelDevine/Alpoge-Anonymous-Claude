import Proofs.Galois.GaloisIntermediateFieldNumberField62

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology Metric
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 IC AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 complexExpDef_3 aux_sym_7026 aux_sym_907 aux_sym_81 auxDef_9977 aux_sym_4323 mvpolyOptionDef AuxNs3849)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 AuxStruct68 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
variable (D : AuxStruct54)
def Eqv (κ : ℝ) (y y' : aux_sym_3583 D.n ℝ) : Prop := ∀ x, x ⬝ᵥ D.aux_sym_6532 y' *ᵥ x ≤ κ * (x ⬝ᵥ D.aux_sym_6532 y *ᵥ x) ∧ x ⬝ᵥ D.aux_sym_6532 y *ᵥ x ≤ κ * (x ⬝ᵥ D.aux_sym_6532 y' *ᵥ x)
def auxDef_4041 (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) : Prop := D.aux_sym_7570 U y ∧ ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.aux_decl_364 y
def aux_sym_270 (y : aux_sym_3583 D.n ℝ) (Y : ℝ) : Prop := ∃ (U : aux_sym_5898 D.n) (X : ℕ), U ≠ ⊥ ∧ D.AuxNs458 U y ∧ U ≤ D.aux_decl_364 y ∧ D.AuxNs313 U X ∧ (X : ℝ) ≤ Y
def AuxNs6770 (β : ℂ → aux_sym_3583 D.n ℝ) (b : aux_sym_3583 D.n ℝ) : Prop := b ∈ D.X ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def AuxNs3567 (β : ℂ → aux_sym_3583 D.n ℝ) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ ∈ D.aux_sym_5807 3, ‖aux_sym_47 γ (β (y * I))‖ ≤ B
structure aux_sym_7730 (g : AuxStruct92) where
  pt : Bool → complexDef_360 g → aux_sym_3583 D.n ℝ
  ρ : Bool → aux_sym_5458 g →* D.aux_sym_5807 3
  mem : ∀ j, ∀ v ∈ g.X, pt j v ∈ D.X ∧ ∀ γ, pt j (auxDef_2809 γ v) = aux_sym_47 (ρ j γ).1 (pt j v)
  aux_sym_5420 : ∀ j, AnalyticOnNhd ℂ (fun v => D.co D.y₀ (pt j v)) g.X
variable {D} {g : AuxStruct92}
def subgroupFinsetCardDef {d e : Type} (X : ℝ) (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)) : Prop :=
  ∀ w, ∃ T : Finset (AuxNs473 g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧ ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, aux_sym_5466 γ q ∈ T
def AuxNs364 {d e : Type} [Fintype e] (S : Set (aux_sym_953 g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → AuxNs473 g e) : Prop :=
  AnalyticOnNhd ℂ β AuxNs14 ∧ ∀ u ∈ AuxNs14, (aux_sym_7026 r y u, β u) ∈ S
def expDef_74 {d e : Type} (R : aux_sym_7730 D g) (c₀ : ℕ) (X : ℝ) (S : Set (aux_sym_953 g d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, complexExpDef_3 Z p.1 →
  (∃ N, D.AuxStruct232 (R.pt false p.2.1) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧ ∃ γ ∈ D.aux_sym_5807 3, ‖aux_sym_47 γ (R.pt false p.2.1)‖ ≤ Real.exp ((X + Z) ^ c₀)
structure MvpolySubgroupComplexStruct3 {d e : Type} [Fintype e] (R : aux_sym_7730 D g) (h : MvPolynomial (Option d) ℂ) (S : Set (aux_sym_953 g (Option d) e))
    (Γ : Subgroup (aux_sym_5458 g)) (X r : ℝ) (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → AuxNs473 g e) (aux_sym_5201 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ AuxNs14, eval (aux_sym_7026 r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  aux_sym_1028 : ∀ i, AuxNs364 S r y (β i)
  all : ∀ β', AuxNs364 S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ AuxNs14, β' u = aux_sym_5466 γ (β i u)
  aux_sym_7575 : ∀ u ∈ AuxNs14, ∀ q, (aux_sym_7026 r y u, q) ∈ S → ∃ β', AuxNs364 S r y β' ∧ β' u = q
  aux_sym_5201 : ∀ i, 0 < aux_sym_5201 i ∧ (aux_sym_5201 i : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β i (u + aux_sym_5201 i) = aux_sym_5466 (T i).1 (β i u)
  aux_sym_3790 : ∀ i j, IsNilpotent ((R.ρ j (T i)).1.1 - 1)
  lim : ∀ i j, R.ρ j (T i) = 1 → ∃ b, AuxNs6770 D (fun u => R.pt j (β i u).1) b
  aux_sym_6435 : ∀ i j, AuxNs3567 D (fun u => R.pt j (β i u).1) → R.ρ j (T i) = 1
def lam (R : aux_sym_7730 D g) (l : ℕ) (v v' : aux_sym_5046 D.n (ZMod l)) (κ : D.aux_sym_5807 3) (T γ : aux_sym_5458 g) : Bool → Prop
  | true => aux_sym_3555 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1 * v = v' * aux_sym_3555 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1
  | false => Commute (aux_sym_3555 l (R.ρ false (γ * T * γ⁻¹)).1.1) v
def auxDef_11478 : Prop := ∀ (D : AuxStruct54) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : AuxStruct92) (R : aux_sym_7730 D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 g (Option d) e)) (Γ : Subgroup (aux_sym_5458 g)), 2 ≤ X → AuxNs32 X h →
  MvPolynomial.X none ∣ h → MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, aux_sym_2711 4 (R.ρ j γ).1.1 1) → subgroupFinsetCardDef X S Γ →
  expDef_74 R c₀ X S → ∃ r y n β aux_sym_5201 T, MvpolySubgroupComplexStruct3 R (mvpolyComplexDef_27 h) S Γ X r y n β aux_sym_5201 T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.aux_sym_5807 3), auxDef_4041 D U (R.pt false s.2.1) → D.AuxNs244 U N v → (N : ℝ) ≤ Real.exp X →
      aux_sym_270 D (R.pt false s.2.1) (X ^ c) ∨ ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∀ i v',
          ((∃ b, AuxNs6770 D (fun u => R.pt false (β i u).1) b ∧ AuxNs6770 D (fun u => R.pt true (β i u).1) (aux_sym_47 (κ i).1 b)) →
            R.pt true s.2.1 ≠ aux_sym_47 (κ i).1 (R.pt false s.2.1) → aux_sym_907 K c fun γ : Γ => lam R l (aux_sym_3555 l v) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → aux_sym_907 K c fun γ : Γ => lam R l (aux_sym_3555 l v) v' (κ i) (T i) γ false)

variable (C : D.AuxNs171) {m n : ℕ}
structure AuxStruct7 (m : ℕ) where
  (z ζ : Fin m)
  χ : Bool → Fin m
  u : Bool → Fin (C.r 3) → Fin m
  ρ : Fin (C.r 3) → Fin m
  μ : Finset (Fin (C.r 3)) → Fin m
  c₀ : Fin (C.r 3)
  t : Bool
variable {C} (I : AuxStruct7 C m)
def Is {F : Type} [CommRing F] (X : ℕ) (ξ : Fin m → F) : Prop :=
  (∃ T ∈ C.𝒯 3, ∃ A ≤ X, (I.t → A = 0) ∧ ∀ j, ξ (I.χ j) * ∏ c ∈ T, ξ (I.u j c) = ξ I.z ^ A) ∧
  (I.t → (∃ c, ξ I.z = ξ (I.u false c) - ξ (I.u true c)) ∧ ∀ c, ξ (I.u false c) - ξ (I.u true c) = ξ I.z * ξ (I.ρ c)) ∧
  (¬ I.t → ∀ T ∈ C.𝒯 3, ∏ c ∈ T, ξ (I.u false c) = ξ I.z * ξ (I.μ T))
def aux_sym_6738 (ζ : ℂ) (x : Bool → aux_sym_3583 D.n ℝ) (ξ : Fin m → ℂ) : Prop := ξ I.ζ = ζ ∧
  ∀ j, x j ∈ D.X ∧ C.θ 3 (x j) I.c₀ ≠ 0 ∧ ∀ c, ξ (I.u j c) = aux_sym_138 (C.θ 3) I.c₀ (x j) c
section
variable {ζ : ℂ} {m₀ l Y : ℕ} (Λ : aux_sym_899 C ζ m₀ l Y) (v v' : aux_sym_5046 D.n (ZMod l)) {F : Type} [Field F]
abbrev aux_sym_899.A := Fin m₀ × Fin Λ.k
def AuxNs297 (U : Bool → Λ.A → F) (O : ValuationSubring F) (g : Λ.G) : Prop := ∀ a, O.valuation (U false a - Λ.aux_sym_8248 g (U true) a) < 1
def aux_sym_1951 (g : Λ.G) : Prop := ∃ E, ¬ l ∣ E ∧ Commute (Λ.red g ^ E) v
def mvpolyAevalDef_14 {A : Type} (ξ : Fin m → F) (U U' : A → F) (O : ValuationSubring F) : Prop := ∀ P Q : MvPolynomial (Fin m ⊕ A) ℤ,
  (aeval (Sum.elim ξ U) P = 0 ↔ aeval (Sum.elim ξ U') P = 0) ∧ (aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q ∈ O →
    O.valuation (aeval (Sum.elim ξ U') P / aeval (Sum.elim ξ U') Q - aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q) < 1)
def AuxStruct26 (ξ : Fin m → F) (U : Bool → Λ.A → F) (O : ValuationSubring F) : Bool → Prop
  | true => ∃ g, AuxNs297 Λ U O g ∧ Λ.red g * v = v' * Λ.red g
  | false => ∀ g, mvpolyAevalDef_14 ξ (U false) (Λ.aux_sym_8248 g (U false)) O → aux_sym_1951 Λ v g
structure aux_sym_9917 (L : Type) [Field L] where
  U : Bool → Λ.A → L
  j : L →+* ℂ
  x : Bool → aux_sym_3583 D.n ℝ
variable {Λ} {L : Type} [Field L] [CharZero L]
def aux_sym_9917.aux_sym_2406 (G : aux_sym_9917 Λ L) (φ : L → ℂ) (x : Bool → aux_sym_3583 D.n ℝ) : Prop := ∀ j a, φ (G.U j a) = Λ.U I.c₀ (x j) a
def aux_sym_9917.AuxNs149 (G : aux_sym_9917 Λ L) (ξ : Fin m → L) : Prop := aux_sym_6738 I ζ G.x (fun i => G.j (ξ i)) ∧ G.aux_sym_2406 I G.j G.x
def aux_sym_9917.K (G : aux_sym_9917 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (AuxNs187 T) L :=
  IntermediateField.adjoin (AuxNs187 T) (Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true))
variable (Λ)
def aux_sym_10006 (P : ℕ) (x : Bool → aux_sym_3583 D.n ℝ) (S : Fin m → ℂ) (w : ValuationSubring ℂ) : Bool → Prop
  | true => ∀ g, AuxNs297 Λ (fun j => Λ.U I.c₀ (x j)) w g → Λ.red g * v = v' * Λ.red g
  | false => ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (ξ : Fin m → L) (G : aux_sym_9917 Λ L) (ev : IC (Set.range ξ) →+* ℂ),
      G.AuxNs149 I ξ → G.aux_sym_2406 I (val ev) x → (∀ i, val ev (ξ i) = S i) →
      (∀ f : MvPolynomial (Fin m) ℤ, aux_sym_4958 f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) → ∃ s : Finset (IC (Set.range ξ)),
        ∀ (τ : L ≃+* L) g, (∀ i, τ (ξ i) = ξ i) → (∀ a ∈ s, w.valuation (val ev (τ a - a)) < 1) →
          (∀ a, τ (G.U false a) = Λ.aux_sym_8248 g (G.U false) a) → aux_sym_1951 Λ v g
structure AuxStruct249 (ζ : ℂ) (x : Bool → aux_sym_3583 D.n ℝ) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : aux_sym_4464 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : AuxNs400 S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, aux_sym_4958 Q X (2 ^ X) ∧ T 0 = ξ I.z * aeval ξ Q
  loc : aux_sym_6738 I ζ x S
  ty : Is I X ξ
end
def AuxNs6837 (C : D.AuxNs171) : Prop := ∃ c : ℕ, ∀ y k η, C.AuxStruct101 k y → C.AuxNs211 k y η →
  ∃ N, D.AuxStruct232 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def aux_sym_3085 : Prop := auxDef_8836 fun D C ζ => ∀ m n, AuxNs6837 C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : AuxStruct7 C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), AuxStruct249 I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  auxDef_4041 D U (x false) → D.AuxNs244 U N₀ v → N₀ ≤ 2 ^ X →
  aux_sym_270 D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (aux_sym_2733 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < aux_sym_2733 ∧ aux_sym_2733 ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : aux_sym_899 C ζ m₀ l Y), l.Prime → ¬ l ∣ aux_sym_2733 → 2 ≤ Y →
    ∃ (G : aux_sym_9917 Λ L) (aux_sym_6025 : aux_sym_4464 T →+* ℂ) (O : ValuationSubring L), AuxStruct249 I ζ x S X Z T ξ aux_sym_6025 N ∧ G.AuxNs149 I ξ ∧ G.aux_sym_2406 I (val aux_sym_6025) x ∧
      AuxNs163 T (G.K T ξ) (T 0 * aeval T J) ∧ aux_sym_9078.aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[AuxNs187 T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, AuxNs297 Λ G.U (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[AuxNs187 T] L), B.card * K ≤ c * Module.finrank (AuxNs187 T) (G.K T ξ) ∧ aux_sym_305 O B ∧
        ∀ σ : L ≃ₐ[AuxNs187 T] L, O.valuation (σ (ξ I.z)) < 1 → AuxStruct26 Λ (aux_sym_3555 l v) v' ξ G.U (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) I.t → aux_sym_81 (G.K T ξ) σ ∈ B
def algHomPrimeComplexDef (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → aux_sym_3583 D.n ℝ) {k : AuxStruct297} (y : Fin m → k) (v : aux_sym_5046 D.n ℤ) (𝒬 : Finset ℕ)
    (w : ℕ → ValuationSubring k) : Prop :=
  (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧ (w p).valuation (y I.z) < 1) ∧
  ∀ l Y (Λ : aux_sym_899 C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ (N₁ : ℕ) (v' : _), 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ p ∈ 𝒬, ¬ p ∣ N₁ →
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w p → aux_sym_10006 I Λ (aux_sym_3555 l v) v' P x (fun i => y i) O I.t
def auxDef_6581 : Prop := auxDef_8836 fun D C ζ => ∀ m₀ m c₁, AuxNs6837 C → auxDef_11379 C ζ m₀ → ∃ c : ℕ, ∀ (I : AuxStruct7 C m) x (k : AuxStruct297) [NumberField k]
  (y : Fin m → k) U (N P : ℕ) v 𝒬 w, aux_sym_6738 I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → auxDef_4041 D U (x false) → D.AuxNs244 U N v →
  2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P → algHomPrimeComplexDef I ζ m₀ c₁ P x y v 𝒬 w →
  aux_sym_270 D (x false) (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
end aux_sym_6671.H
