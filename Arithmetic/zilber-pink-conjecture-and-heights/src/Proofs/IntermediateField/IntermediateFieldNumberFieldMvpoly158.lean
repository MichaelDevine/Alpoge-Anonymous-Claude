import Proofs.Finset.ExpFinsetCardEq2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs8
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 complexExpDef_3 aux_sym_907 aux_sym_81 AuxStruct302 AuxNs457 auxDef_9977 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
open aux_sym_3620 (E aux_sym_6058)

def numberFieldComplexDef_5 (j b : ℕ) (g r M : ℕ) (P : aux_sym_3628 (g + r) → aux_sym_3628 (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, c ≤ b ∧ ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, B ≤ E j (b + ⌈A⌉₊) ∧
  ∀ (𝔲 : Sub r) (T T' : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y y', aux_sym_9860 𝔲 →
    aux_sym_7939 M T k y → aux_sym_7939 M T' k y' →
    (aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ auxDef_11161 𝔲 (A ^ c) T T') ∧
    (aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧ P T T' O ∧
      (T' ∉ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T) ∨ AuxNs104 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ auxDef_12950 𝔲 B T')
def AuxNs2428 (g r M b : ℕ) : Prop := ∀ m n, ∀ R₀ : ℕ, aux_sym_6058 R₀ → b ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 10 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  AuxStruct54 I C t S X Z T ξ ev N → aux_sym_6738 I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, aux_sym_4159 I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = aux_sym_4323 (fun i => val ev (T i)) ∧ aux_sym_2646 false p.2.1 = T₁ ∧ aux_sym_2646 true p.2.1 = T₂ ∧ p.2.2 = S
def auxDef_2241 : Prop := ∀ g r M (Y : ℕ), ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → Y ≤ R₀ → ∃ B : ℕ, B ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : aux_sym_5458 (g + r)) (N : ℕ) t, ComplexSumStruct ρ π 𝒯 → aux_sym_9860 𝔲 → AuxNs3229 κ → aux_sym_5701 Y κ.1 → b ∈ aux_sym_10858 g r →
  (fun j => cond j (aux_sym_47 κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) N →
  AuxNs4273 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) (aux_sym_2836 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, aux_sym_9078.aux_sym_8668 (aux_sym_345 (ρ true γ * κ * (ρ false γ)⁻¹).1) (aux_sym_10014 𝔲 (s false)) (aux_sym_10014 𝔲 (s true))) →
    ∀ α : Bool → aux_sym_5458 (g + r), (∀ j, AuxNs3229 (α j)) → (α true)⁻¹ * κ * α false ∈ aux_sym_5353 g r M →
      AuxStruct21 (M := M) 𝔲 N B (aux_sym_47 (α false)⁻¹.1 (s false)) (aux_sym_47 (α true)⁻¹.1 (s true)) (.inl t)
def submonoidPrimeCardDef : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, aux_sym_6058 R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → aux_sym_9078.aux_sym_6091.auxDef_8998 y → 2 ≤ B → (∀ k γ, AuxNs457 A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, aux_sym_907 K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
def auxDef_1224 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) π 𝒯 (R : G) (N : ℕ), ComplexSumStruct ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → aux_sym_2941 ((ρ true R).1 - 1) → aux_sym_8626 (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) N → (∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) (aux_sym_2836 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, aux_sym_345 ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (aux_sym_10014 (submoduleDef_146 r) (s true)).normalizer) → auxDef_13032 ((N + 2) ^ c) (s true)
def mvpolySubmonoidCardDef : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 40 R₀ ∧
  ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 (aux_sym_4202 g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  aux_sym_8690 c₀ X h S Γ ρ → ∃ s y n β aux_sym_5201 T π, ∃ (A : Set Γ) (α : Bool → aux_sym_5458 (g + r)), aux_sym_4373 (mvpolyComplexDef_27 h) S Γ ρ X s y n β aux_sym_5201 T ∧
    ComplexSumStruct ρ π (aux_sym_9431 S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, AuxNs3229 (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      aux_sym_5701 (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ aux_sym_5701 (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : aux_sym_5458 (g + r)) b, AuxNs3229 κ → complexTendstoNhdsDef (fun u => aux_sym_2646 false (β i u).1) b → complexTendstoNhdsDef (fun u => aux_sym_2646 true (β i u).1) (aux_sym_47 κ.1 b) →
      aux_sym_5701 (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ aux_sym_9431 S, aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) (X ^ c) ∧
      AuxNs4273 (aux_sym_10014 ⊥ (aux_sym_2836 (aux_sym_47 (α false).1 (a false)) (aux_sym_47 (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ aux_sym_9431 S, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) (aux_sym_2836 (P false) (P true))
def auxDef_1689 : Prop := ∀ g r, ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 2 R₀ ∧
  ∀ (X : ℝ) (𝔲 : Sub r), aux_sym_9860 𝔲 → ∀ T ∈ aux_sym_10858 g r, auxDef_13032 X T → auxDef_12950 𝔲 (⌊(X + 2) ^ c⌋₊) T
def mvpolyFinrankPrimeDef : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 42 R₀ ∧
  ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, B ≤ E 21 (E 42 R₀ + X) ∧ ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 (aux_sym_4202 g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → aux_sym_8690 c₀ X h S Γ ρ →
  ∃ s y n β aux_sym_5201 T, aux_sym_4373 (mvpolyComplexDef_27 h) S Γ ρ X s y n β aux_sym_5201 T ∧ ∀ (K : ℕ) (κ : Fin n → aux_sym_5458 (g + r)) (t : aux_sym_7292 g r M), ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧
    (aux_sym_2733 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, aux_sym_9860 𝔲 →
      Module.finrank ℚ (aux_sym_10014 𝔲 (aux_sym_2646 false p.2.1)) = Module.finrank ℚ (aux_sym_10014 𝔲 (aux_sym_2646 true p.2.1)) →
      AuxStruct21 𝔲 (X ^ c) B (aux_sym_2646 false p.2.1) (aux_sym_2646 true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        aux_sym_10325 ρ (fun u => (β i u).1) (κ i) (T i) t → aux_sym_907 K c fun γ : Γ => ∃ γ', AuxNs2139 l t.isLeft (aux_sym_7835 ρ (κ i) (T i) γ t)
          (aux_sym_7835 ρ (κ i) (T i) γ' t) ∧ aux_decl_241 (l ^ n₀) 𝔲 (aux_sym_2646 false p.2.1) (aux_sym_2646 true p.2.1) t (aux_sym_7835 ρ (κ i) (T i) γ' t)
def intermediateFieldFinrankCardDef : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : aux_sym_9917 g r 𝕃) (L : ℕ), AuxStruct54 I C t S X Z T ξ ev N → Odd L → G.AuxNs149 I c₀ ξ → (∀ k, G.ζ L k ∈ aux_decl_700 T) ∧
  (∀ a, aux_sym_8115 L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ aux_decl_700 T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ aux_decl_700 T) ∧ FiniteDimensional (AuxNs187 T) (G.K L T ξ) ∧
  Module.finrank (AuxNs187 T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (AuxNs187 T) (Set.range x) ∧ ∀ i, aux_sym_4240 T (x i) (X ^ c) (2 ^ X ^ c)
def mvpolyFinrankRingHomDef_2 : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → AuxNs2428 g r M R₀ →
  ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 54 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ E 22 (E 54 R₀ + X) ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), AuxStruct54 I C t S X Z T ξ ev N → aux_sym_6738 I c₀ T₁ T₂ S → X ^ c ≤ Z → aux_sym_9860 𝔲 →
  Module.finrank ℚ (aux_sym_10014 𝔲 T₁) = Module.finrank ℚ (aux_sym_10014 𝔲 T₂) → AuxStruct21 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (aux_sym_2733 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < aux_sym_2733 ∧
    aux_sym_2733 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → X ^ c < l → ∃ (n₀ e : ℕ) (G : aux_sym_9917 g r 𝕃) (aux_sym_6025 : aux_sym_4464 T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[AuxNs187 T] 𝕃)), 0 < n₀ ∧ AuxStruct54 I C t S X Z T ξ aux_sym_6025 N ∧ G.AuxNs149 I c₀ ξ ∧
      G.aux_sym_2406 c₀ (T 0) e (l ^ n₀) (val aux_sym_6025) T₁ T₂ ∧
      (∀ a, aux_sym_8115 (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ aux_sym_4464 T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ aux_sym_4464 T) ∧
      AuxNs163 T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (AuxNs187 T) (G.K l T ξ) ∧ aux_sym_305 O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[AuxNs187 T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → aux_sym_9697 (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) M) ∧
        (AuxStruct26 (l ^ n₀) (aux_decl_241 (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) t → aux_sym_81 (G.K l T ξ) σ ∈ 𝓑)
def numberFieldFinrankAlgHomDef : Prop := ∀ g r M m, Lw g M → ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → AuxNs2428 g r M R₀ →
  ∃ C c : ℕ, C ≤ E 11 R₀ ∧ c ≤ E 66 R₀ ∧ ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, B ≤ E 25 (E 66 R₀ + P) ∧
  ∀ (I : aux_sym_6957 g r M m) (c₀ : aux_sym_6119 g M) t
  (T T' : aux_sym_3628 (g + r)) (𝔲 : Sub r) (k : AuxStruct297) [NumberField k] (y : Fin m → k), aux_sym_6738 I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → aux_sym_9860 𝔲 → Module.finrank ℚ (aux_sym_10014 𝔲 T) = Module.finrank ℚ (aux_sym_10014 𝔲 T') → AuxStruct21 𝔲 (P ^ c) B T T' t ∨
    aux_sym_7418 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → aux_sym_10006 (l ^ n) (aux_decl_241 (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (aux_sym_2578 (l ^ n) c₀ T)
          (aux_sym_2578 (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)
def numberFieldDef_92 : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → AuxNs2428 g r M R₀ → ∃ c : ℕ, c ≤ E 70 R₀ ∧
  ∀ A : ℝ, 2 ≤ A → ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y,
  aux_sym_7939 M T k y → aux_sym_7418 k (fun O => ¬ complexDef_463 M T O) (ht y / A + A ^ c) ∨ auxDef_13032 (A ^ c) T
def auxDef_5105 : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → AuxNs2428 g r M R₀ →
  numberFieldComplexDef_5 27 (E 70 R₀) g r M fun _ T' O => complexDef_463 M T' O ∧ ¬ AuxNs104 M ⊥ T' O
end aux_sym_2832.aux_sym_7288
