module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation58
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly64

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset

section h_step_11780
variable (G : ℕ → ℕ)

def numberFieldPolyFinsetDef_4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M), AuxNs302 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, AuxNs5089 𝓑 y H (q b)) →
    AuxNs2745 𝓑 q → Nonempty 𝓑.AuxNs73 → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (Λ : Finset K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L)
      (h : M → P.L) (r N : ℕ) (B : Set (aux_decl_252 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, aux_sym_96 F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      Λ.card ≤ G g ∧ (∀ f ∈ Λ, (∃ f', Φ f' = f) ∧ aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ AuxNs6360 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.aux_sym_60 {.inr i}) ∧
      (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F), (∀ i, x i ∉ B ∧ AuxNs5089 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationAlgHomStruct2 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        ∃ (c : 𝓑.AuxNs73 → F) (m : 𝓑.AuxNs73 → ℕ) (e : 𝓑.AuxNs73 → 𝓑.AuxNs73 → ℕ),
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.AuxNs73 * m a) ∧ ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ f ∈ Λ, w (aux_sym_42 (x i) f) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (aux_sym_5765 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (aux_sym_317 P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrixDef_7 P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

end h_step_11780

def auxDef_2310 : Prop := prodDef_57 → aux_sym_5167.AuxNs4620.Frame.aux_sym_141.numberFieldPlaceFinrankDef_17 → auxDef_9374 → derivationDef_99 → numberFieldDerivationDef_4 →
  AuxNs5988 → kaehlerSubmoduleLinIndepDef_2 → derivationMatrixDetDef_22 → matrixDetFinsetDef_3 → mvpolyCardCoeffDef_3 → ∀ G G', Lift G G' → auxDef_8623 G →
    numberFieldPolyFinsetDef_6 G → numberFieldMvpolyPolyDef_4 G → numberFieldPolyCardDef_3 G → numberFieldPolyFinsetDef_9 G → mvpolyFinsetCardDef_5 G → numberFieldPolyFinsetDef_4 G'

def auxDef_3274 : Prop := aux_sym_5167.AuxNs4620.Frame.aux_sym_141.numberFieldPlaceLogDef_8 →
  aux_sym_5167.AuxNs4620.Frame.aux_sym_141.numberFieldPlaceFinrankDef_17 → aux_sym_5167.aux_sym_9420.aux_sym_5258.AuxNs655 → aux_sym_5167.aux_sym_9420.aux_sym_5258.AuxNs6843 →
  aux_sym_5167.aux_sym_9420.aux_sym_5258.AuxNs4453 → aux_sym_5167.aux_sym_9420.aux_sym_5258.sumDef_142 → aux_sym_5167.aux_sym_9420.aux_sym_5258.numberFieldPlaceDerivationDef → AuxNs6393 → prodDef_57 → auxDef_10130 → auxDef_2310 →
    auxDef_12193 → auxDef_6846


section h_step_48741
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K}

open Classical in
def mvpolyFinsetCardDef_12 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (z : AuxStruct13 P.L F) (D₀ D₁ : ℕ) :
    Finset (MvPolynomial 𝓑.AuxNs73 F) :=
  ((Finset.range (Fintype.card 𝓑.AuxNs73 + 1)) ×ˢ (Finset.Icc D₀ D₁)).image fun p =>
    auxDef_13650 z (mvpolyDef_171 P p.1 p.2) ^ (D₁.factorial ^ 2 / p.2 ^ 2)
end h_step_48741

def numberFieldPolyDef (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K)
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (z : AuxStruct13 P.L F), AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) →
    AuxNs2745 𝓑 q → DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) → 1 ≤ D₀ →
      AuxNs3886 ⊥ ((G (g + D₀)).factorial ^ 2) (mvpolyFinsetCardDef_12 P z D₀ (G (g + D₀)))

def auxDef_9529 : Prop := AuxNs5988 → ∀ G : ℕ → ℕ, numberFieldMvpolyPolyDef_4 G → numberFieldPolyDef G

def mvpolyCardCoeffDef_6 : Prop := matrixDetFinsetDef_3 → mvpolyCardCoeffDef_3 → ∀ (F M J A : Type) [Field F] [CharZero F]
  [Fintype J] (L : ℕ) (S : AuxStruct2 F M L) (wt : J → M → ℤ) (u : J → A → F) (H : MvPolynomial A F) (ρ : ℝ)
  (l n p : ℕ), (aux_sym_6637 u H).support.card ≤ 2 ^ n →
    (∀ β, (aux_sym_6637 u H).coeff β ∈ S.V (β.sum fun j k => k • wt j) ρ l) →
      ∀ β, (aux_sym_6637 u (H ^ p)).coeff β ∈ S.V (β.sum fun j k => k • wt j) (p * ρ) (p * (l + n))

def numberFieldFinsetCardDef_9 : Prop := AuxNs1781 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [DecidableEq M] [Fintype M] (x : M → aux_decl_252 F K)
  (Γ : Finset K) (L : ℕ) (S : AuxStruct2 F M L) (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν θ : ℝ),
    (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) →
    (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (aux_sym_42 (x i) f) ≤ ν ∧ ∀ m < L, 𝓑.D^[m] f ≠ 0 →
      aux_sym_42 (x i) (𝓑.D^[m] f) ≠ 0 ∧ w (aux_sym_42 (x i) (𝓑.D^[m + 1] f) / aux_sym_42 (x i) (𝓑.D^[m] f)) ≤ μ i) →
    (∀ i (c : F), (∃ l ≠ i, c = aux_sym_42 (x l) 𝓑.t) ∨ (∃ j, c = aux_sym_42 (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.AuxNs73, c = (e : ℕ)) → aux_sym_42 (x i) 𝓑.t ≠ c ∧ w (aux_sym_42 (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
      DerivFinsetCardStruct 𝓑 q x Γ S

def auxDef_2816 : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (L l : ℕ),
  (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → ∃ θ : ℝ, 1 ≤ θ ∧ (IsNonarchimedean w ∨ 2 ≤ θ) ∧
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) ∧
      θ ^ l ≤ max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)) * max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)⁻¹)

def numberFieldMatrixDetDef_15 : Prop := AuxNs1781 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (y : K) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F),
    (∀ i, AuxNs5089 𝓑 y H (x i)) → DerivationAlgHomStruct2 P z (Sum.elim q x) →
    (Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b)).det ≠ 0 →
      ∃ v : Basis 𝓑.AuxNs73 F (𝓑.AuxNs73 → F), (∀ b, v b = fun a => aux_sym_42 (x (j b)) (𝓑.s a)) ∧
        (∀ a b, matrixDef_7 P j a b ∈ z.A ∧ z.val (matrixDef_7 P j a b) = v.repr (Pi.single b 1) a) ∧
        ∀ a i, aux_sym_5765 P j a i ∈ z.A ∧ z.val (aux_sym_5765 P j a i) = v.repr (fun b => aux_sym_42 (x i) (𝓑.s b)) a

def numberFieldMvpolyPolyDef_6 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type)
  [Fintype M] [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (i : M), AuxNs302 𝓑 P₀ y g H →
    (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q → Nonempty 𝓑.AuxNs73 → 1 ≤ D₀ → ∃ e ≤ Fintype.card 𝓑.AuxNs73, ∃ D, D₀ ≤ D ∧
      D ≤ G (g + D₀) ∧ MvPolynomial.aeval (fun a => aux_sym_317 P (.inr i) a) (mvpolyDef_171 P e D) ≠ 0

def auxDef_8972 : Prop := AuxNs1781 → AuxNs5988 → numberFieldDerivationDef_4 → derivationDef_99 → AuxNs6083 →
  numberFieldCoeffDef_2 → ∀ G : ℕ → ℕ, numberFieldMvpolyPolyDef_4 G → numberFieldMvpolyPolyDef_6 G

def numberFieldMvpolyPolyDef_5 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K)
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (z : AuxStruct13 P.L F), AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) →
    AuxNs2745 𝓑 q → DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) → Nonempty 𝓑.AuxNs73 → 1 ≤ D₀ →
      ∃ e ≤ Fintype.card 𝓑.AuxNs73, ∃ D, D₀ ≤ D ∧ D ≤ G (g + D₀) ∧
        MvPolynomial.aeval 𝓑.s (auxDef_13650 z (mvpolyDef_171 P e D)) ≠ 0

def auxDef_12367 : Prop := AuxNs1781 → AuxNs5988 → ∀ G : ℕ → ℕ, numberFieldMvpolyPolyDef_4 G →
  numberFieldMvpolyPolyDef_5 G

def numberFieldPolyFinsetDef (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K)
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (z : AuxStruct13 P.L F), AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) →
    AuxNs2745 𝓑 q → DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ (w : AbsoluteValue F ℝ) (L : ℕ), IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          w (L.factorial : F) = 1 → ∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ (D : ℕ) β, 4 * D ≤ L →
            w ((auxDef_13650 z (mvpolyDef_171 P e D)).coeff β) ≤ 1

def auxDef_577 : Prop := AuxNs1781 → AuxNs5988 → ∀ G G' : ℕ → ℕ, Lift G G' → auxDef_8623 G →
  numberFieldPolyFinsetDef G'

def auxDef_9056 : Prop := AuxNs1781 → AuxNs6083 → numberFieldCoeffDef_2 → auxDef_9529 →
  mvpolyCardCoeffDef_6 → numberFieldFinsetCardDef_9 → auxDef_2816 → numberFieldMatrixDetDef_15 → auxDef_8972 →
    auxDef_577 → auxDef_2310

end AuxNs3019.AuxNs6255
