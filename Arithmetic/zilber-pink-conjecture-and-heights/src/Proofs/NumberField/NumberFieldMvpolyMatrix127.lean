import Proofs.General.AuxLemmas1551
import Proofs.NumberField.NumberFieldMvpolyMatrix118

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.R
open Matrix Complex MvPolynomial aux_sym_6671 aux_sym_6671.H aux_sym_6671.AuxStruct54 NumberField
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_907 aux_sym_81)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 MvpolySubgroupComplexStruct6 aux_sym_5458)
open aux_sym_2832.aux_sym_7288 (aux_sym_638 ht aux_sym_7418 complexDef_221)
abbrev aux_sym_360 := ValuationSubring ℂ → Prop
def aux_sym_8737 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (v : aux_sym_5046 D.n ℤ) : Submodule ℤ (aux_sym_5046 D.n ℤ) := Submodule.span ℤ {w | sumDef_94 D y v w}
def auxDef_11478 : Prop := ∀ (D : AuxStruct54) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : AuxStruct92) (R : aux_sym_7730 D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 g (Option d) e)) (Γ : Subgroup (aux_sym_5458 g)), 2 ≤ X → AuxNs32 X h →
  MvPolynomial.X none ∣ h → MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, aux_sym_2711 4 (R.ρ j γ).1.1 1) → subgroupFinsetCardDef X S Γ →
  expDef_74 R c₀ X S → ∃ r y n β aux_sym_5201 T, MvpolySubgroupComplexStruct3 R (mvpolyComplexDef_27 h) S Γ X r y n β aux_sym_5201 T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.aux_sym_5807 3), auxDef_4041 D U (R.pt false s.2.1) → D.AuxNs244 U N v →
      aux_sym_270 D (R.pt false s.2.1) (X ^ c) ∨ ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∃ w ∈ aux_sym_8737 D (R.pt false s.2.1) v, ∀ i v',
          ((∃ b, AuxNs6770 D (fun u => R.pt false (β i u).1) b ∧ AuxNs6770 D (fun u => R.pt true (β i u).1) (aux_sym_47 (κ i).1 b)) →
            R.pt true s.2.1 ≠ aux_sym_47 (κ i).1 (R.pt false s.2.1) → aux_sym_907 K c fun γ : Γ => lam R l (aux_sym_3555 l w) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → aux_sym_907 K c fun γ : Γ => lam R l (aux_sym_3555 l w) v' (κ i) (T i) γ false)
def aux_sym_3085 : Prop := auxDef_8836 fun D C ζ => ∀ m n, AuxNs6837 C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : AuxStruct7 C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), AuxStruct249 I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  auxDef_4041 D U (x false) → D.AuxNs244 U N₀ v →
  aux_sym_270 D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (aux_sym_2733 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < aux_sym_2733 ∧ aux_sym_2733 ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : aux_sym_899 C ζ m₀ l Y), l.Prime → ¬ l ∣ aux_sym_2733 → 2 ≤ Y → ∃ w ∈ aux_sym_8737 D (x false) v,
    ∃ (G : aux_sym_9917 Λ L) (aux_sym_6025 : aux_sym_4464 T →+* ℂ) (O : ValuationSubring L), AuxStruct249 I ζ x S X Z T ξ aux_sym_6025 N ∧ G.AuxNs149 I ξ ∧ G.aux_sym_2406 I (val aux_sym_6025) x ∧
      AuxNs163 T (G.K T ξ) (T 0 * aeval T J) ∧ aux_sym_9078.aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[AuxNs187 T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, AuxNs297 Λ G.U (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[AuxNs187 T] L), B.card * K ≤ c * Module.finrank (AuxNs187 T) (G.K T ξ) ∧ aux_sym_305 O B ∧
        ∀ σ : L ≃ₐ[AuxNs187 T] L, O.valuation (σ (ξ I.z)) < 1 → AuxStruct26 Λ (aux_sym_3555 l w) v' ξ G.U (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) I.t → aux_sym_81 (G.K T ξ) σ ∈ B
def algHomPrimeComplexDef {D : AuxStruct54} {C : D.AuxNs171} {m : ℕ} (I : AuxStruct7 C m) (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → aux_sym_3583 D.n ℝ) {k : AuxStruct297} (y : Fin m → k) (𝒬 : aux_sym_360) : Prop :=
  (∀ O, 𝒬 O → (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1) ∧
  ∀ l Y (Λ : aux_sym_899 C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ N₁ : ℕ, 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ v, aux_sym_7490 C (x false) v → ∃ v',
    ∀ O O' : ValuationSubring ℂ, 𝒬 O → (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → O.valuation (N₁ : ℂ) = 1 →
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → aux_sym_10006 I Λ (aux_sym_3555 l v) v' P x (fun i => y i) O' I.t
def auxDef_6581 : Prop := auxDef_8836 fun D C ζ => ∀ m₀ m c₁, AuxNs6837 C → auxDef_11379 C ζ m₀ → auxDef_2716 C → ∃ c : ℕ, ∀ (I : AuxStruct7 C m) x (k : AuxStruct297) [NumberField k]
  (y : Fin m → k) (P : ℕ) 𝒬, aux_sym_6738 I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → 2 ≤ P → algHomPrimeComplexDef I ζ m₀ c₁ P x y 𝒬 →
  aux_sym_270 D (x false) (P ^ c) ∨ aux_sym_7418 k 𝒬 (ht y / P + P ^ c)
open Classical in
def AuxNs488 : Prop := auxDef_8836 fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (aux_sym_138 (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : AuxStruct7 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : AuxStruct297) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : aux_sym_360),
    AuxNs1472 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → aux_sym_6738 I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    algHomPrimeComplexDef I ζ m₀ c P x y 𝒬
def AuxNs2056 (t : Bool) : Prop := auxDef_8836 fun D C ζ => ∀ m₀, ∃ m c : ℕ, ∀ y y' (k : AuxStruct297) [NumberField k] ξ (P : ℕ), complexDef_542 C y k ξ → C.AuxStruct101 k y' → 2 ≤ P →
  ∃ ℱ : Finset aux_sym_360, ℱ.card ≤ P ^ c ∧ aux_sym_7418 k (fun O => (aux_sym_9380 C y O ↔ ¬ t) ∧
      (t → complexDef_221 (aux_sym_638 (C.θ 3 y)) (aux_sym_638 (C.θ 3 y')) O ∧ y' ∉ aux_sym_1032 (D.aux_sym_5807 3) {y}) ∧ ∀ 𝒬 ∈ ℱ, ¬ 𝒬 O) (ht ξ / P + P ^ c) ∧
    ∀ 𝒬 ∈ ℱ, ∃ (I : AuxStruct7 C m) (x : _) (k' : AuxStruct297) (_ : NumberField k') (η : Fin m → k'), k ≤ k' ∧ x false = y ∧ aux_sym_6738 I ζ x (fun i => η i) ∧
      η I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c * Module.finrank ℚ k ∧ ht η ≤ P ^ c * (ht ξ + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' η ∧ algHomPrimeComplexDef I ζ m₀ c P' x η 𝒬
def auxDef_11621 : Prop := primeDef_188 → auxDef_11478
def auxDef_11581 : Prop := auxDef_11478 → aux_sym_3085
def auxDef_12563 : Prop := aux_sym_2832.aux_sym_7288.aux_sym_10314 → aux_sym_2832.aux_sym_7288.numberFieldRingHomAlgHomDef_14 → auxDef_12089 → aux_sym_3085 → auxDef_6581
def auxDef_12165 : Prop := aux_sym_2832.aux_sym_7288.aux_sym_10314 → aux_sym_2832.aux_sym_7288.auxDef_6 → AuxNs488 → AuxNs2056 false
def auxDef_11616 : Prop := aux_sym_2832.aux_sym_7288.aux_sym_10314 → auxDef_6581 → AuxNs2056 true → AuxNs2056 false → ∀ S : aux_sym_10109, (∀ D, auxDef_2716 (S.C D)) → auxDef_1514 S → auxDef_37 S → numberFieldDef_88 S
end AuxNs1671.R
