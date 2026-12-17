module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_4157 Finset

structure Base (σ : Type) : Type 1 where
  k : Type
  [field : Field k]
  [charZero : CharZero k]
  b : σ → k
  adjoin_eq : adjoin ℚ (Set.range b) = ⊤

attribute [instance] Base.field Base.charZero

section Defs
variable {k F : Type} [Field k] [Field F]

def auxDef_6647 (z : AuxStruct13 k F) (Γ : Finset k) : Prop := (∀ g ∈ Γ, g ∈ z.A) ∧ ∀ q : ℚ, (q : k) ∈ z.A

def polyCoeffSumDef_6 (z : AuxStruct13 k F) (B : k[X]) : F[X] := ∑ j ∈ B.support, monomial j (z.val (B.coeff j))

def spec (z : AuxStruct13 k F) (G : k[X][X]) : F[X][X] := ∑ i ∈ G.support, monomial i (polyCoeffSumDef_6 z (G.coeff i))

def Over {L : Type} [Field L] [Algebra k L] (z : AuxStruct13 L F) (z₀ : AuxStruct13 k F) : Prop :=
  ∀ c ∈ z₀.A, algebraMap k L c ∈ z.A ∧ z.val (algebraMap k L c) = z₀.val c

def AuxNs164 (G G' : k[X][X]) : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y t' y' : K),
  AuxNs6188 G t y ∧ AuxNs6188 G' t' y'

def auxDef_4924 (w : AbsoluteValue F ℝ) (N : ℕ) (x : F) (B : ℝ) : Prop := w x ≤ N * B ∧ (IsNonarchimedean w → w x ≤ B)

def aux_decl_767 [NumberField F] (a : InfinitePlace F → F) (b : FinitePlace F → F) : ℝ :=
  (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b w))) / finrank ℚ F

def aux_sym_270 {L M : Type} [Field L] [Algebra k L] [Fintype M] [NumberField F] (D : M → Derivation k L L) (z : AuxStruct13 L F)
    (S : Finset L) (Ξ : M → Finset L) (E : ℝ) : Prop :=
  ∀ (a : M → InfinitePlace F → L) (b : M → FinitePlace F → L), (∀ i v, a i v ∈ Ξ i) → (∀ i w, b i w ∈ Ξ i) →
    (∀ w : FinitePlace F, (∀ c ∈ S, w (z.val c) = 1) → ∀ i, w (z.val (b i w)) = 1) →
      ∑ i, aux_decl_767 (fun v => z.val (D i (a i v) / a i v)) (fun w => z.val (D i (b i w) / b i w)) ≤ E

def AuxNs6727 {L M : Type} [Field L] [Algebra k L] (D : M → Derivation k L L) (Ξ : M → Finset L) : Prop :=
  ∃ r : M → ℕ, Function.Injective r ∧ ∀ i, ∀ u ∈ Ξ i, D i u ≠ 0 ∧ ∀ j, r i < r j → D j u = 0

variable {K : Type} [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {M : Type} [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M)

def matrixDef_7 (a b : 𝓑.AuxNs73) : P.L := (Matrix.of fun b' c => aux_sym_317 P (.inr (j c)) b')⁻¹ a b

def aux_sym_5765 (a : 𝓑.AuxNs73) (i : M) : P.L := ∑ b, matrixDef_7 P j a b * aux_sym_317 P (.inr i) b

def aux_sym_177 (o : M) (a₀ a : 𝓑.AuxNs73) (i : M) : P.L :=
  aux_sym_5765 P j a i / aux_sym_5765 P j a o / (aux_sym_5765 P j a₀ i / aux_sym_5765 P j a₀ o)

def AuxNs336 (o : M) (a₀ a₁ : 𝓑.AuxNs73) (i : M) : P.L := P.pd (.inr i) (aux_sym_177 P j o a₀ a₁ i) / aux_sym_5765 P j a₀ i
end Defs

def AuxNs96 : Prop := ∀ (σ : Type) [Finite σ] (Γ : (X : Base σ) → Finset X.k), ∃ (n : ℕ) (X : Fin n → Base σ),
  ∀ (F : Type) [Field F] [CharZero F] (b : σ → F), ∃ (i : Fin n) (z : AuxStruct13 (X i).k F), auxDef_6647 z (Γ (X i)) ∧
    ∀ s, (X i).b s ∈ z.A ∧ z.val ((X i).b s) = b s

def AuxNs57 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), AuxNs6188 G t y → ∀ Γ : Finset K, ∃ (Γ₀ : Finset k) (B : k[X]), B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : AuxStruct13 k F), auxDef_6647 z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (polyCoeffSumDef_6 z₀ B).eval t' ≠ 0 → ∃ z : AuxStruct13 K F, auxDef_6647 z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y' ∧ ∀ D' : Derivation ℤ F F, D t = 1 → (∀ c, D' (z₀.val c) = 0) →
          ∀ g ∈ Γ, D' (z.val g) = z.val (D g) * D' t'

def auxDef_7069 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), AuxNs6188 G t y → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : AuxNs216 D ι)
    (Γ : Finset P.L), ∃ (Γ₀ : Finset k) (N : ℕ), ∀ (F : Type) [Field F] (z₀ : AuxStruct13 k F), auxDef_6647 z₀ Γ₀ →
      ∀ T : Set (F × F), (∀ p ∈ T, (spec z₀ G).evalEval p.1 p.2 = 0) → N < (Prod.fst '' T).encard →
        ∃ z : AuxStruct13 P.L F, auxDef_6647 z Γ ∧ Over z z₀ ∧ ∀ i, (z.val (P.x i t), z.val (P.x i y)) ∈ T

def polyFinsetDef_6 : Prop := ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]),
  (∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), AuxNs699 k K ∧ AuxNs6188 G t y) ∨
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : AuxStruct13 k F), auxDef_6647 z Γ →
      ∀ (K : Type) [Field K] [Algebra F K] (t y : K), AuxNs699 F K → ¬ AuxNs6188 (spec z G) t y

def polyFinsetDef_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  AuxNs699 k K → AuxNs6188 G t y → ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : AuxStruct13 k F), auxDef_6647 z Γ →
    ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), AuxNs6188 (spec z G) t' y' → aux_sym_2928 F K' = aux_sym_2928 k K

def polyFinsetDef : Prop := ∀ (k : Type) [Field k] [CharZero k] (G G' : k[X][X]), AuxNs164 G G' → ∃ Γ : Finset k,
  ∀ (F : Type) [Field F] (z : AuxStruct13 k F), auxDef_6647 z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K),
    AuxNs6188 (spec z G) t y → ∃ t' y' : K, AuxNs6188 (spec z G') t' y'

def numberFieldFinsetDef : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (f : K),
  IsAlgebraic (adjoin ℚ (Set.range y)) f → ∃ (Γ : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K F), auxDef_6647 z Γ → ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def AuxNs2421 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K) (n : ℕ),
  AuxNs6188 G t y → G.IsPrimitive → auxDef_682 G n → ∀ (k₀ : Subfield k) (p : Fin (2 * n ^ 2 + 1) → k × k),
    Function.Injective (Prod.fst ∘ p) → (∀ i, (p i).1 ∈ k₀ ∧ (p i).2 ∈ k₀ ∧ G.evalEval (p i).1 (p i).2 = 0) →
      ∃ c : k, c ≠ 0 ∧ ∀ i j, c * (G.coeff i).coeff j ∈ k₀

def polyDef_103 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), AuxNs699 k K → AuxNs6188 G t y → auxDef_682 G n →
    (aux_decl_252 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (aux_decl_252 k K).encard + c) ∧ aux_sym_2928 k K ≤ c

def auxDef_520 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  2 ≤ aux_sym_2928 k K → ∃ (G : k[X][X]) (t y : K), AuxNs6188 G t y ∧ auxDef_682 G (n (aux_sym_2928 k K))

def AuxStruct14 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ), ∃ T : Finset X.k, 0 ∉ T ∧
  ∀ (K : Type) [Field K] [Algebra X.k K] (G : X.k[X][X]) (t y : K) (D : Derivation X.k K K), AuxNs6188 G t y → D t = 1 →
    ∀ (A M : Type) [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M] (P : AuxNs216 D (A ⊕ M)) (S : Finset P.L)
      (Ξ : M → Finset P.L), 0 ∉ S → (∀ c ∈ T, algebraMap X.k P.L c ∈ S) → (∀ a, P.x (.inl a) t ∈ S) →
      AuxNs6727 (P.pd ∘ Sum.inr) Ξ → ∀ ε > (0 : ℝ), ∃ Γ : Finset P.L, ∀ d ∈ 𝒟, ∃ C : ℝ,
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : AuxStruct13 P.L F) (H : ℝ), auxDef_6647 z Γ → 0 ≤ H →
          (∀ s, ht (z.val (algebraMap X.k P.L (X.b s))) ≤ H) → (∀ i, ht (z.val (P.x i t)) + ht (z.val (P.x i y)) ≤ H) →
            aux_sym_270 (P.pd ∘ Sum.inr) z S Ξ (2 * ∑ c ∈ S, ht (z.val c) + ε * H + err C (Real.log |(discr F : ℝ)|) / d)

def AuxNs337 : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ) (K : Type) [Field K] [Algebra X.k K]
  (𝓑 : AuxNs143 X.k K) (y : K), AuxNs699 X.k K → 2 ≤ aux_sym_2928 X.k K →
    ∃ (Ξ Γ : Finset K) (S : Finset X.k) (C : ℝ), (∀ u ∈ Ξ, 𝓑.D u ≠ 0) ∧ 0 ∉ S ∧ 0 ≤ C ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K F) (E : ℝ) (S' : Finset K), auxDef_6647 z Γ → 0 ≤ E →
        (∀ c ∈ S, algebraMap X.k K c ∈ S') → aux_sym_270 (fun _ : Unit => 𝓑.D) z S' (fun _ => Ξ) E →
          ht (z.val 𝓑.t) + ht (z.val y) ≤ C * (1 + ∑ s, ht (z.val (algebraMap X.k K (X.b s))) + E)

def auxDef_5929 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ (𝓑 : AuxNs143 k K) (M : Type) [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M),
    (∀ a, ∀ i ∉ Set.range j, aux_sym_5765 P j a i ≠ 0) ∧ ∀ o ∉ Set.range j, ∀ a₀ a₁, a₀ ≠ a₁ →
      ∀ i ∉ insert o (Set.range j), AuxNs336 P j o a₀ a₁ i ≠ 0 ∧
        ∀ i' ∉ insert o (Set.range j), i' ≠ i → P.pd (.inr i') (aux_sym_177 P j o a₀ a₁ i) = 0

def finsetCardProdDef_6 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ 𝓑 : AuxNs143 k K, 𝓑.auxDef_101 → Nonempty 𝓑.AuxNs73 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M), ∃ Γ₁ : Finset P.L, ∀ η > (0 : ℝ),
      ∃ (S Γ : Finset P.L) (Ξ : M → Finset P.L) (c : 𝓑.AuxNs73 → P.L) (h : M → P.L) (m : 𝓑.AuxNs73 → ℕ)
        (e : 𝓑.AuxNs73 → 𝓑.AuxNs73 → ℕ) (n N : ℕ), (∀ g ∈ S, g ∈ P.aux_sym_60 (Set.range Sum.inl)) ∧
        (∀ i, ∀ u ∈ Ξ i, u ∈ P.aux_sym_60 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) ∧
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.AuxNs73 * m a) ∧ (∀ i, h i ≠ 0) ∧ 0 < n ∧
        ∀ (F : Type) [Field F] (z : AuxStruct13 P.L F), auxDef_6647 z Γ → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ g ∈ Γ₁, w (z.val g) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, auxDef_4924 w N (z.val (h i)) (μ i ^ n * ν ^ (η * n))) ∧
            ((∀ i l, w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)⁻¹) ≤ μ i) → ∀ a i,
              auxDef_4924 w N (z.val (c a * aux_sym_5765 P j a i ^ m a))
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ (η * m a)))) ∧
          (IsNonarchimedean w → (∀ g ∈ S, w (z.val g) ≤ 1) → (∀ i a, w (z.val (aux_sym_317 P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ n) ∧
              ∀ a b, w (z.val (c a * matrixDef_7 P j a b ^ m a)) ≤ ∏ b', μ (j b') ^ e a b')

def numberFieldFinsetDef_11 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ 𝓑 : AuxNs143 k K, 𝓑.auxDef_101 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M))
    (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73), o ∉ Set.range j → a₀ ≠ a₁ → ∃ (Γ₁ : Finset P.L) (C₁ : ℝ), 0 ≤ C₁ ∧
      ∀ η > (0 : ℝ), ∀ h_step_25781 : Finset K, (∀ u ∈ h_step_25781, 𝓑.D u ≠ 0) → ∃ (S₀ Γ : Finset P.L) (Ξ h_step_14826 : M → Finset P.L) (C : ℝ),
        0 ∉ S₀ ∧ (∀ g ∈ S₀, g ∈ P.aux_sym_60 (Set.range Sum.inl)) ∧ AuxNs6727 (P.pd ∘ Sum.inr) Ξ ∧
        AuxNs6727 (P.pd ∘ Sum.inr) h_step_14826 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.L F) (S : Finset P.L)
          (E H : ℝ), auxDef_6647 z Γ → S₀ ⊆ S → 0 ≤ E → 0 ≤ H → (∀ g ∈ Γ₁, ht (z.val g) ≤ H) →
          aux_sym_270 (P.pd ∘ Sum.inr) z S Ξ E → aux_sym_270 (P.pd ∘ Sum.inr) z S h_step_14826 E →
            (∀ i, aux_sym_270 (fun _ : Unit => P.pd (.inr i)) z S (fun _ => h_step_25781.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
              (C₁ * (E + η * H) + C)) ∧
            ∀ i i', i ∉ insert o (Set.range j) → i' ∉ insert o (Set.range j) →
              (∀ a, ht (z.val (aux_sym_177 P j o a₀ a i)) ≤ C₁ * (E + η * H) + C) ∧
                ht (z.val (AuxNs336 P j o a₀ a₁ i / AuxNs336 P j o a₀ a₁ i')) ≤ C₁ * (E + η * H) + C

def polyAlgHomCardDef (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ (𝓑 : AuxNs143 k K) (G : k[X][X]) (y : K), 𝓑.auxDef_101 → AuxNs6188 G 𝓑.t y → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73), o ∉ Set.range j → a₀ ≠ a₁ →
    aux_sym_2928 k K + 2 * n (aux_sym_2928 k K) ^ 2 + 2 ≤ Fintype.card M →
      ∃ G' : P.L[X][X], AuxNs164 (G.map (mapRingHom (algebraMap k P.L))) G' ∧ auxDef_682 G' (n (aux_sym_2928 k K)) ∧
        ∀ l l', (G'.coeff l).coeff l' ∈ adjoin ℚ {g | ∃ i i' a, i ∉ insert o (Set.range j) ∧
          i' ∉ insert o (Set.range j) ∧ (g = aux_sym_177 P j o a₀ a i ∨ g = AuxNs336 P j o a₀ a₁ i / AuxNs336 P j o a₀ a₁ i')}

def AuxNs6177 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → AuxNs699 F K → 2 ≤ aux_sym_2928 F K → AuxNs6188 (G.map (mapRingHom (algebraMap F₀ F))) t y →
    auxDef_682 G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + aux_decl_136 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def AuxNs411 (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∀ η > (0 : ℝ), ∃ (C₁ : ℝ) (N : ℕ),
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → AuxNs699 F K → aux_sym_2928 F K = g →
    AuxNs6188 (G.map (mapRingHom (algebraMap F₀ F))) t y → auxDef_682 G (n g) → aux_decl_136 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), AuxNs6188 (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ auxDef_682 G' (n g) ∧
        aux_decl_136 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * aux_decl_136 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def AuxNs4628 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def auxDef_13391 : Prop := AuxNs296.intermediateFieldMvpolyFinsetDef_2 → AuxNs96
def auxDef_12891 : Prop := AuxNs57 → auxDef_7069
def AuxNs4560 : Prop := derivationLinIndepAlgHomDef → polyFinsetDef_6
def auxDef_3724 : Prop := auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → aux_sym_280 → AuxNs57 → polyFinsetDef_5
def auxDef_1598 : Prop := AuxNs57 → polyFinsetDef
def AuxNs551 : Prop := AuxNs296.numberFieldDef_66 → numberFieldFinsetDef
def auxDef_9865 : Prop := AuxNs1765 → polyDef_103
def AuxNs691 : Prop := auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → ∀ n, aux_decl_755 n → auxDef_520 n
def auxDef_3401 : Prop := auxDef_12438 → ∀ 𝒟 err, numberFieldFinrankFinsetDef_17 𝒟 err → AuxStruct14 𝒟 err
def AuxNs3336 : Prop := kaehlerSubmoduleLinIndepDef_2 → aux_sym_280 → numberFieldFinsetDef → AuxNs337
def AuxNs3357 : Prop := kaehlerSubmoduleLinIndepDef_2 → derivationMatrixDetDef_22 → auxDef_5929
def auxDef_10567 : Prop := kaehlerSubmoduleLinIndepDef_2 → derivationMatrixDetDef_22 → AuxNs5988 → mvpolyCardAevalDef_8 → finsetCardDef_47 → aux_decl_931 →
  mvpolyFinsetAevalDef_12 → AuxNs3896 → auxDef_4072 → finsetCardProdDef_6
def auxDef_6527 : Prop := auxDef_5929 → aux_sym_280 → finsetCardProdDef_6 → numberFieldFinsetDef_11
def auxDef_13153 : Prop := derivationLinIndepAlgHomDef → kaehlerSubmoduleLinIndepDef_2 → derivationMatrixDetDef_22 → auxDef_5929 → polyFinsetDef_5 → AuxNs2421 →
  ∀ n, aux_decl_755 n → polyAlgHomCardDef n
def auxDef_1878 : Prop := AuxNs96 → polyFinsetDef_6 → polyFinsetDef_5 → auxDef_5886 → AuxNs57 → AuxNs337 → AuxNs296.numberFieldDef_66 →
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → AuxStruct14 𝒟 err → AuxNs6177 𝒟 err
def auxDef_1047 : Prop := AuxNs96 → polyFinsetDef_6 → polyFinsetDef_5 → auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → derivationDef_99 → AuxNs6083 →
  auxDef_7069 → polyFinsetDef → AuxNs337 → numberFieldFinsetDef_11 → AuxNs296.numberFieldDef_66 → ∀ n, polyAlgHomCardDef n →
    ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → AuxStruct14 𝒟 err → AuxNs411 n 𝒟 err
def auxDef_2771 : Prop := polyDef_103 → AuxNs4628 → ∀ n, auxDef_520 n →
  (∀ d, AuxNs6177 {d} fun C L => C * (1 + L)) → (∀ d, AuxNs411 n {d} fun C L => C * (1 + L)) → numberFieldDef_7
def auxDef_13135 : Prop := polyDef_103 → ∀ n, auxDef_520 n →
  (AuxNs6177 Set.univ fun C L => C * (1 + L)) → (AuxNs411 n Set.univ fun C L => C * (1 + L)) → numberFieldPolyFinrankDef_18
def auxDef_11904 : Prop := AuxNs4628 → numberFieldPolyFinrankDef_18 → numberFieldAlgHomDef_24
def AuxNs5774 : Prop := polyDef_103 → AuxNs4628 → ∀ n, auxDef_520 n →
  (∀ d, AuxNs6177 {d} fun C L => L + C) → (∀ d, AuxNs411 n {d} fun C L => L + C) → auxDef_4572
def AuxNs527 : Prop := polyDef_103 → auxDef_4572 → numberFieldPolyFinrankDef_62

theorem aux_lem_6172 {n : ℕ → ℕ} (compare : polyDef_103) (facts : AuxNs4628) (model : auxDef_520 n)
    (aux_sym_8097 : ∀ 𝒟 err, numberFieldFinrankFinsetDef_17 𝒟 err → AuxStruct14 𝒟 err)
    (aux_sym_9646 : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → AuxStruct14 𝒟 err → AuxNs6177 𝒟 err)
    (key : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → AuxStruct14 𝒟 err → AuxNs411 n 𝒟 err)
    (field : auxDef_2771) (aux_sym_9212 : auxDef_13135) (aux_sym_9164 : auxDef_11904) (degree : AuxNs5774)
    (aux_sym_3472 : AuxNs527) : auxDef_255 := by
  have weak : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => C * (1 + L) := fun L hL _ _ h =>
    mul_le_mul_of_nonneg_right h (by linarith)
  have aux_sym_8652 : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => L + C := fun L _ _ _ h => by simpa using h
  refine ⟨fun h => field compare facts n model (fun d => aux_sym_9646 _ _ weak (aux_sym_8097 _ _ (h d)))
    fun d => key _ _ weak (aux_sym_8097 _ _ (h d)), fun h => ?_, fun h => ?_⟩
  · have hs := aux_sym_9212 compare n model (aux_sym_9646 _ _ weak (aux_sym_8097 _ _ h)) (key _ _ weak (aux_sym_8097 _ _ h))
    exact ⟨hs, aux_sym_9164 facts hs⟩
  · have hd := degree compare facts n model (fun d => aux_sym_9646 _ _ aux_sym_8652 (aux_sym_8097 _ _ (h d)))
      fun d => key _ _ aux_sym_8652 (aux_sym_8097 _ _ (h d))
    exact ⟨hd, aux_sym_3472 compare hd⟩

end AuxNs3019.AuxNs6255
