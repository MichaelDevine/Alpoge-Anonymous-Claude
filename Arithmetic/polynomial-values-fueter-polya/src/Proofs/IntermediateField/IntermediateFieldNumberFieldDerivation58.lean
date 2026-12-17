module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
public import Proofs.General.Sum9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace85
public import Proofs.NumberField.NumberFieldPlacePoly35

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset

open Classical in
def AuxNs6393 : Prop := auxDef_5929 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  AuxNs699 k K → ∀ 𝓑 : AuxNs143 k K, 𝓑.auxDef_101 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73), o ∉ Set.range j → a₀ ≠ a₁ →
    ∀ (h_step_5891 : M → Finset P.L) (h_step_25781 h_step_54160 : Finset K),
    (∀ i, ∀ u ∈ h_step_5891 i, u ∈ P.aux_sym_60 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ h_step_25781, 𝓑.D u ≠ 0) → (∀ u ∈ h_step_54160, 𝓑.D u ≠ 0) → ∃ Ξ h_step_14826 : M → Finset P.L,
      AuxNs6727 (P.pd ∘ Sum.inr) Ξ ∧ AuxNs6727 (P.pd ∘ Sum.inr) h_step_14826 ∧
      (∀ i, h_step_5891 i ∪ (h_step_25781 ∪ h_step_54160).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ h_step_14826 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_step_14826 i) ∧
      (∀ i ∉ insert o (Set.range j), aux_sym_177 P j o a₀ a₁ i ∈ Ξ i) ∧
      ∀ i, ∀ u ∈ Ξ i ∪ h_step_14826 i, u ∈ h_step_5891 i ∨ (∃ f ∈ h_step_25781 ∪ h_step_54160, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨
          (i ∉ insert o (Set.range j) ∧ u = aux_sym_177 P j o a₀ a₁ i)

def prodDef_57 : Prop := ∀ (F M : Type) [Field F] [CharZero F] [Fintype M] (L : ℕ) (w : AbsoluteValue F ℝ)
  (μ : M → ℝ) (ν θ : ℝ), (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (IsNonarchimedean w ∨ 2 ≤ θ) →
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) →
      ∃ S : AuxStruct2 F M L, ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ

variable (G : ℕ → ℕ)

def numberFieldPolyMatrixDef_3 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73), AuxNs302 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, AuxNs5089 𝓑 y H (q b)) → AuxNs2745 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (B : Set (aux_decl_252 F K)),
      n + 𝒰.card ≤ G g ∧ (∀ f, aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ AuxNs6360 (G g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧ B.encard ≤ G g ∧
      ∀ (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F), (∀ i, x i ∉ B ∧ AuxNs5089 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationAlgHomStruct2 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (aux_sym_5765 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (aux_sym_5765 P j a₀ i) ≠ 0 ∧ z.val (AuxNs336 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (aux_sym_177 P j o a₀ a₁ i) ≠ z.val (aux_sym_177 P j o a₀ a₁ i')

def numberFieldPolyFinsetDef_11 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M), AuxNs302 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, AuxNs5089 𝓑 y H (q b)) →
    AuxNs2745 𝓑 q → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L) (c : 𝓑.AuxNs73 → F)
      (h : M → P.L) (m : 𝓑.AuxNs73 → ℕ) (e : 𝓑.AuxNs73 → 𝓑.AuxNs73 → ℕ) (r N : ℕ) (B : Set (aux_decl_252 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, aux_sym_96 F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ AuxNs6360 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.aux_sym_60 {.inr i}) ∧
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.AuxNs73 * m a) ∧ (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F), (∀ i, x i ∉ B ∧ AuxNs5089 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationAlgHomStruct2 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (aux_sym_5765 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (aux_sym_317 P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrixDef_7 P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

def numberFieldDerivationPolyDef_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ : ℝ), AuxNs302 𝓑 P₀ y g H₀ → 2 ≤ aux_sym_2928 F K →
    ∃ (h_step_25781 : Finset K) (S₀ : Finset F) (B : Set (aux_decl_252 F K)), h_step_25781.card + S₀.card ≤ G g ∧
      (∀ u ∈ h_step_25781, 𝓑.D u ≠ 0 ∧ aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H₀)) u) ∧ (∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G g * (1 + H₀)) ∧
      B.encard ≤ G g ∧ ∀ (L : Type) [Field L] [Algebra F L] (D : Derivation F L L) (ι : K →ₐ[F] L)
        (z : AuxStruct13 L F) (O : aux_decl_252 F K) (S : Finset L) (E : ℝ), O ∉ B →
        (∀ f ∈ O.1, ι f ∈ z.A ∧ z.val (ι f) = aux_sym_42 O f) →
        (∀ s : F, algebraMap F L s ∈ z.A ∧ z.val (algebraMap F L s) = s) → (∀ f, D (ι f) = ι (𝓑.D f)) →
        (∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) → (∀ u ∈ h_step_25781, u ∈ O.1 ∧ 𝓑.D u ∈ O.1 ∧ aux_sym_42 O u ≠ 0) →
        (∀ s ∈ S₀, algebraMap F L s ∈ S) → 0 ≤ E →
        aux_sym_270 (fun _ : Unit => D) z S (fun _ => h_step_25781.map ⟨ι, ι.injective⟩) E →
          ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y) ≤ G g * (1 + H₀ + E)

def auxDef_10130 : Prop := auxDef_9374 → AuxNs3435 → AuxNs1781 → derivationMatrixDetDef_22 → auxDef_5929 →
  ∀ G G', Lift G G' → auxDef_8623 G → numberFieldPolyMatrixDef_3 G'

def auxDef_9469 : Prop := prodDef_57 → aux_sym_5167.AuxNs4620.Frame.aux_sym_141.numberFieldPlaceFinrankDef_17 → auxDef_9374 → derivationDef_99 → numberFieldDerivationDef_4 →
  AuxNs5988 → kaehlerSubmoduleLinIndepDef_2 → derivationMatrixDetDef_22 → matrixDetFinsetDef_3 → mvpolyCardCoeffDef_3 → ∀ G G', Lift G G' → auxDef_8623 G →
    numberFieldPolyFinsetDef_6 G → numberFieldMvpolyPolyDef_4 G → numberFieldPolyCardDef_3 G → numberFieldPolyFinsetDef_9 G → mvpolyFinsetCardDef_5 G → numberFieldPolyFinsetDef_11 G'

def auxDef_12193 : Prop := auxDef_9374 → AuxNs1781 → kaehlerSubmoduleLinIndepDef_2 → ∀ G G', Lift G G' → auxDef_8623 G → numberFieldPolyFinsetDef_6 G →
  numberFieldDerivationPolyDef_6 G'

def auxDef_3182 : Prop := aux_sym_5167.AuxNs4620.Frame.aux_sym_141.numberFieldPlaceLogDef_8 →
  aux_sym_5167.AuxNs4620.Frame.aux_sym_141.numberFieldPlaceFinrankDef_17 → aux_sym_5167.aux_sym_9420.aux_sym_5258.AuxNs655 → aux_sym_5167.aux_sym_9420.aux_sym_5258.AuxNs6843 →
  aux_sym_5167.aux_sym_9420.aux_sym_5258.AuxNs4453 → aux_sym_5167.aux_sym_9420.aux_sym_5258.sumDef_142 → aux_sym_5167.aux_sym_9420.aux_sym_5258.numberFieldPlaceDerivationDef → AuxNs6393 → prodDef_57 → auxDef_10130 → auxDef_9469 →
    auxDef_12193 → auxDef_6846

end AuxNs3019.AuxNs6255
