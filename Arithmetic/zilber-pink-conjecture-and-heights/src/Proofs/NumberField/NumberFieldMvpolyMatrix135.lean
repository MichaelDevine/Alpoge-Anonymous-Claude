import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly152

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology Metric NumberField
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 auxDef_9977 aux_sym_4323 mvpolyOptionDef AuxNs3849 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 aux_sym_5458)
def auxDef_8825 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ (β : ℂ → aux_sym_3583 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, Eqv D ((R / (R - ‖t - z‖)) ^ c) (β z) (β t)
def mvpolyComplexDef_25 : Prop := ∀ (D : AuxStruct54) (g : AuxStruct92) (R : aux_sym_7730 D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) Γ j, MvpolySubgroupComplexStruct6 h S Γ → IsConnected S →
    ∃ U, aux_sym_298.aux_sym_87 D ((fun p => R.pt j p.2.1) '' S) ((fun γ => (R.ρ j γ).1) '' Γ) U
def auxDef_9569 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ U V y N, D.aux_sym_5787 U y → D.aux_sym_5787 V y → V ≤ U → (∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ V) →
  D.aux_sym_1508 V = V → D.AuxNs313 U N → ∃ N' ≤ (N + 2) ^ c, D.AuxNs313 V N'
variable {D : AuxStruct54} {C : D.AuxNs171} {m n : ℕ} (I : AuxStruct7 C m) {L : Type} [Field L] [CharZero L] {g : AuxStruct92}
abbrev aux_sym_4230 (g : AuxStruct92) (n m : ℕ) := aux_sym_953 g (Option (Fin n)) (Fin m)
structure AuxNs2555 (ζ : ℂ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (R : aux_sym_7730 D g)
    (S : Set (aux_sym_4230 g n m)) (Γ : Subgroup (aux_sym_5458 g)) : Prop where
  bas : IsTranscendenceBasis ℚ T ∧ ∀ i, ξ i ∈ aux_sym_4464 T
  nd : ¬ X 0 ∣ J ∧ AuxNs32 Y (mvpolyOptionDef J) ∧ J.totalDegree ≤ Y
  aux_sym_5928 : MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 (mvpolyOptionDef J)) S Γ ∧ IsConnected S ∧ subgroupFinsetCardDef Y S Γ ∧ ∀ γ ∈ Γ, ∀ j, aux_sym_2711 4 (R.ρ j γ).1.1 1
  aux_sym_8060 : ∀ p ∈ S, aux_sym_6738 I ζ (R.pt · p.2.1) p.2.2 ∧ ∃ φ : aux_sym_4464 T →+* ℂ, p.1 = aux_sym_4323 (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[AuxNs187 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ aux_sym_4464 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * aux_sym_1037 T J) ^ k
def complexDef_312 {ζ m₀ l Y} {Λ : aux_sym_899 C ζ m₀ l Y} (G : aux_sym_9917 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) (R : aux_sym_7730 D g) (φ : L → ℂ) (p : aux_sym_4230 g n m) :
    Prop := p.1 = aux_sym_4323 (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.aux_sym_2406 I φ (R.pt · p.2.1)
def auxDef_4276 (P : ∀ (D : AuxStruct54) (C : D.AuxNs171) (_ : ℂ) (m n : ℕ) (L : Type) [Field L] [CharZero L],
    AuxStruct7 C m → (Fin (n + 1) → L) → (Fin m → L) → ℕ → Prop) : Prop := auxDef_8836 fun D C ζ => ∀ m n, AuxNs6837 C → ∃ c : ℕ,
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] I T ξ, P D C ζ m n L I T ξ c
def aux_sym_9774 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), ∃ c : ℝ, ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) y →
  ∃ γ ∈ D.aux_sym_5807 3, ‖aux_sym_47 γ y‖ ≤ c * (1 + Y)
def auxDef_5028 : Prop := auxDef_8836 fun D C ζ => ∀ (σ : ℂ ≃+* ℂ) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, C.θ 3 x c₀ ≠ 0 → σ ζ = ζ →
  (∀ c, σ (aux_sym_138 (C.θ 3) c₀ x c) = aux_sym_138 (C.θ 3) c₀ x' c) → ∃ u, C.AuxNs1714 σ x x' u
def auxDef_10081 : Prop := auxDef_4276 fun D _ ζ _ _ _ _ _ I T ξ c => ∀ x S X Z ev N, AuxStruct249 I ζ x S X Z T ξ ev N → X ^ c ≤ Z → ∃ (g : AuxStruct92) (R : aux_sym_7730 D g),
  ∃ J 𝒮 Γ, AuxNs2555 I ζ T ξ (X ^ c) J R 𝒮 Γ ∧ ∃ p ∈ 𝒮, p.1 = aux_sym_4323 (fun i => val ev (T i)) ∧ (R.pt · p.2.1) = x ∧ p.2.2 = S
def auxDef_12049 : Prop := auxDef_4276 fun D _ ζ _ _ _ _ _ I T ξ c => ∀ S X Z ev N Y J g (R : aux_sym_7730 D g) 𝒮 Γ,
  AuxNs400 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → AuxNs2555 I ζ T ξ Y J R 𝒮 Γ → expDef_74 R c Y 𝒮
def finrankComplexDef_7 : Prop := auxDef_4276 fun _ C ζ _ _ L _ _ I T ξ c => ∀ S X Z ev N m₀ l Y (Λ : aux_sym_899 C ζ m₀ l Y) (G : aux_sym_9917 Λ L),
  AuxNs400 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → G.AuxNs149 I ξ → (∀ j a, aux_sym_4240 T (N ^ Y * G.U j a) ((X + Y) ^ c) (2 ^ (X + Y) ^ c)) ∧
    FiniteDimensional (AuxNs187 T) (G.K T ξ) ∧ Module.finrank (AuxNs187 T) (G.K T ξ) ≤ X * Y ^ 2
def auxDef_12418 : Prop := auxDef_4276 fun D C ζ _ _ L _ _ I T ξ _ => ∀ Y J g (R : aux_sym_7730 D g) 𝒮 Γ m₀ l Y' (Λ : aux_sym_899 C ζ m₀ l Y'), AuxNs2555 I ζ T ξ Y J R 𝒮 Γ →
  ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ G : aux_sym_9917 Λ L, G.AuxNs149 I ξ ∧ complexDef_312 I G T ξ R G.j p₀ ∧
    (∀ p ∈ 𝒮, ∃ φ : aux_sym_4464 T →+* ℂ, complexDef_312 I G T ξ R (val φ) p) ∧
    (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[AuxNs187 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ complexDef_312 I G T ξ R (fun a => G.j (σ a)) p) ∧
    ∀ σ : L ≃ₐ[AuxNs187 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, complexDef_312 I G T ξ R (fun a => G.j (σ a)) p
def aevalDef_7 : Prop := auxDef_4276 fun D C ζ _ _ L _ _ I T ξ _ => ∀ x S X Z ev N Y J g (R : aux_sym_7730 D g) 𝒮 Γ m₀ l Y' (Λ : aux_sym_899 C ζ m₀ l Y') (G : aux_sym_9917 Λ L),
  AuxStruct249 I ζ x S X Z T ξ ev N → AuxNs2555 I ζ T ξ Y J R 𝒮 Γ → 2 ≤ Y' → G.AuxNs149 I ξ → AuxNs163 T (G.K T ξ) (T 0 * aeval T J)
def complexDef_152 (R : aux_sym_7730 D g) (β : ℂ → AuxNs473 g (Fin m)) (κ : D.aux_sym_5807 3) : Prop := ∃ b, C.θ 3 b I.c₀ ≠ 0 ∧
  AuxNs6770 D (fun u => R.pt false (β u).1) b ∧ AuxNs6770 D (fun u => R.pt true (β u).1) (aux_sym_47 κ.1 b)
def AuxNs5132 : Prop := auxDef_4276 fun D _ ζ _ _ _ _ _ I T ξ _ => ∀ X (Y : ℕ) J g (R : aux_sym_7730 D g) 𝒮 Γ r y k β aux_sym_5201 M, Is I X ξ →
  AuxNs2555 I ζ T ξ Y J R 𝒮 Γ → MvpolySubgroupComplexStruct3 R (mvpolyComplexDef_27 (mvpolyOptionDef J)) 𝒮 Γ Y r y k β aux_sym_5201 M → ∀ i, aux_sym_9484 r y (fun u => (β i u).2 I.z) ∧
    ((∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s) → (I.t → ∃ κ, complexDef_152 I R (β i) κ) ∧ (¬ I.t → R.ρ false (M i) ≠ 1))
def subgroupPrimeDef_4 : Prop := auxDef_4276 fun D C ζ _ _ _ _ _ I T ξ _ => ∀ Y J g (R : aux_sym_7730 D g) 𝒮 (Γ : Subgroup (aux_sym_5458 g)) r y β (e : ℕ) (M γ : Γ) κ u₀ O
  m₀ l Y' (Λ : aux_sym_899 C ζ m₀ l Y') v v', AuxNs2555 I ζ T ξ Y J R 𝒮 Γ → AuxNs364 𝒮 r y β → aux_sym_83 r y u₀ O → l.Prime →
  (∀ u ∈ AuxNs14, β (u + e) = aux_sym_5466 M.1 (β u)) → IsNilpotent ((R.ρ false M).1.1 - 1) → (I.t → complexDef_152 I R β κ) →
  let U := fun j => Λ.U I.c₀ (R.pt j (aux_sym_5466 γ.1 (β u₀)).1)
  (I.t → ∃ g, AuxNs297 Λ U O g) ∧ (AuxStruct26 Λ v v' (β u₀).2 U O I.t → lam R l v v' κ M γ I.t)
def auxDef_11581 : Prop := auxDef_11478 → auxDef_10081 → auxDef_12049 → finrankComplexDef_7 → auxDef_12418 → aevalDef_7 → AuxNs5132 → subgroupPrimeDef_4 → aux_sym_9078.aux_sym_6091.mvpolyCardDef_18 → aux_sym_9078.aux_sym_6091.complexDef_549 → aux_sym_9078.aux_sym_6091.mvpolyComplexDef_15 → aux_sym_9078.aux_sym_6091.subgroupDef_57 →
  aux_sym_9078.aux_sym_6091.iUnionDef_8 → aux_sym_298.auxDef_1825 → aux_sym_3085
def auxDef_12563 : Prop := aux_sym_9078.aux_sym_3096.mvpolyRingHomAevalDef → aux_sym_9078.aux_sym_3096.algHomCardDef_3 → aux_sym_9078.aux_sym_3096.auxDef_13006 → aux_sym_9078.aux_sym_6091.auxDef_3761 → aux_sym_9078.aux_sym_6091.auxDef_9282 → aux_sym_9078.aux_sym_6091.auxDef_663 → aux_sym_9078.aux_sym_6091.numberFieldFinrankRingHomDef_47 → intermediateFieldRingHomAlgHomDef_4 → finrankComplexDef_7 → aux_sym_3085 → auxDef_6581
def auxDef_2716 (C : D.AuxNs171) : Prop := ∀ σ y u U N v, C.AuxNs1714 σ y y u → auxDef_4041 D U y → D.AuxNs244 U N v → ∀ M, 0 < M → aux_sym_2711 M (u M * v) (v * u M)
def auxDef_3158 : Prop := F.aux_sym_3740 → finrankDef_51 → auxDef_10135 → ∀ (S : aux_sym_10109) D, auxDef_2716 (S.C D)
open Classical in
def AuxNs488 : Prop := auxDef_8836 fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, auxDef_2716 C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (aux_sym_138 (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : AuxStruct7 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : AuxStruct297) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), AuxNs1472 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → aux_sym_6738 I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    auxDef_4041 D U (x false) → D.AuxNs244 U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → algHomPrimeComplexDef I ζ m₀ c P x y v 𝒬 w
def auxDef_3863 : Prop := auxDef_5028 → mvpolyOptionAevalDef_5 → auxDef_595 → intermediateFieldRingHomAlgHomDef_4 → auxDef_3080 → mvpolyPolyAlgHomDef_34 → N.auxDef_9151 → AuxNs488
def AuxNs2056 (t : Bool) : Prop := auxDef_8836 fun D C ζ => ∀ m₀, auxDef_2716 C → ∃ m c : ℕ, ∀ y (k : AuxStruct297) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.AuxStruct101 k y →
  C.AuxNs211 k y η → auxDef_4041 D U y → D.AuxNs244 U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (aux_sym_9380 C y O ↔ ¬ t) ∧ (t → ∃ σ, AuxNs3849 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ AuxStruct27 C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ h_step_29881 ∈ ℱ,
    ∃ (I : AuxStruct7 C m) (x : _) (k' : AuxStruct297) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ aux_sym_6738 I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ algHomPrimeComplexDef I ζ m₀ c P' x y' v h_step_29881 w
def auxDef_1050 : Prop := auxDef_5028 → auxDef_595 → aux_sym_9078.aux_sym_6091.complexDef_83 → aux_sym_9078.aux_sym_6091.finrankDef_7 → AuxNs2056 true
def auxDef_12165 : Prop := auxDef_4192 → mvpolyFinsetOptionDef_7 → finsetDef_258 → AuxNs488 → aux_sym_9078.aux_sym_6091.auxDef_10264 → aux_sym_9078.aux_sym_6091.finrankDef_7 → AuxNs2056 false
def auxDef_3294 : Prop := F.aux_sym_3740 → aux_sym_9078.aux_sym_6091.auxDef_3853 → auxDef_6581 → AuxNs2056 true → AuxNs2056 false → ∀ S : aux_sym_10109, (∀ D, auxDef_2716 (S.C D)) → auxDef_1514 S → auxDef_37 S → numberFieldFinrankLogDef_56 S
end aux_sym_6671.H
