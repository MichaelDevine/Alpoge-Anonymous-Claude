module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

def derivationMatrixDetDef_8 : Prop := ∀ (k L F M : Type) [Field k] [Field L] [Algebra k L] [Field F] [Fintype M]
  [DecidableEq M] (D : M → Derivation k L L) (Ξ : M → Finset L) (z : AuxStruct13 L F) (a : M → L), AuxNs6727 D Ξ →
  (∀ i, a i ∈ Ξ i) → (∀ i, a i ∈ z.A ∧ (a i)⁻¹ ∈ z.A ∧ ∀ s, D s (a i) ∈ z.A) →
    (Matrix.of fun s i => z.val (D s (a i)) / z.val (a i)).det = ∏ i, z.val (D i (a i) / a i)

def numberFieldDerivationFinrankDef_2 : Prop := ∀ (k F L Z M ν : Type) [Field k] [Field F] [NumberField F] [Field L] [Algebra k L]
  [Fintype M] [DecidableEq M] [Fintype ν] [DecidableEq ν] (D : M → Derivation k L L) (z : AuxStruct13 L F)
  (𝒰 : Finset L) (co : L → ν) (S : Finset L) (Ξ : M → Finset L) (c : Z → F) (p : M ⊕ ν → F)
  (v : M → M ⊕ ν → F) (E : ℝ),
  (∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
    ∀ s, D s u ∈ z.A ∧ v s (.inr (co u)) = z.val (D s u)) →
  (∀ b ∈ S, z.val b ≠ 0 ∧ ∃ j, c j = z.val b) → AuxNs6727 D Ξ → (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ D i u ∈ 𝒰) →
    numberFieldDef_32 c p v E → aux_sym_270 D z S Ξ (E / finrank ℚ F)

def auxDef_12171 : Prop := derivationMatrixDetDef_8 → numberFieldDerivationFinrankDef_2

def numberFieldMvpolyAevalDef_4 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (g : ℕ) (a : MvPolynomial σ ℤ)
  (x : σ → F), aux_sym_388 g a → ht (MvPolynomial.aeval x a) ≤ g * (1 + ∑ s, ht (x s))

def numberFieldDerivationMvpolyDef_6 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M]
  [Fintype φ] [DecidableEq A] [DecidableEq M] (P : AuxNs216 D (A ⊕ M)) (q : A → aux_decl_252 F K) (Φ : φ → K)
  (𝒰 : Finset P.L) (S : Finset F), AuxNs6188 P₀ t y → D t = 1 → auxDef_682 P₀ g → aux_decl_136 P₀ ≤ H →
  Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, aux_sym_96 F t y g H (Φ f)) →
  (∀ u ∈ 𝒰, u ≠ 0 ∧ AuxNs6360 g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    ∃ (Z ν : Type) (_ : Fintype Z) (_ : Fintype ν) (_ : DecidableEq ν) (ρ : ν → MvPolynomial (Z ⊕ M ⊕ ν) ℤ)
      (c : Z → F) (co : P.L → ν) (𝒲 : Finset (MvPolynomial (M × φ) F)) (B : Set (aux_decl_252 F K)),
      Fintype.card (Z ⊕ M ⊕ ν) ≤ G g ∧ (∀ i, aux_sym_388 (G g) (ρ i)) ∧ (∀ b ∈ S, ∃ j, c j = b) ∧
      ∑ j, ht (c j) ≤ G g * (1 + H) ∧ 𝒲.card ≤ G g ∧
      (∀ h ∈ 𝒲, h.totalDegree ≤ G g ∧ MvPolynomial.aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) h ≠ 0) ∧
      B.encard ≤ G g ∧ (∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f, Φ f ∈ O.1) ∧ ∀ f ∈ O.1, D f ∈ O.1) ∧
      ∀ (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F), (∀ i, x i ∉ B) → DerivationAlgHomStruct2 P z (Sum.elim q x) →
        (∀ h ∈ 𝒲, MvPolynomial.eval (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) h ≠ 0) →
        (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧ ∃ (p : M ⊕ ν → F) (v : M → M ⊕ ν → F), auxDef_11051 ρ c p v ∧
          (∀ i, p (.inl i) = aux_sym_42 (x i) t) ∧
          (∀ u ∈ 𝒰, p (.inr (co u)) = z.val u ∧ ∀ s, v s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
          ∑ l, ht (p l) ≤ G g * (1 + H + ∑ i, (ht (aux_sym_42 (x i) t) + ht (aux_sym_42 (x i) y)))

def numberFieldDerivationMvpolyDef_3 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (D : Derivation F K K) (g N : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M]
  [Fintype φ] [DecidableEq A] [DecidableEq M] (P : AuxNs216 D (A ⊕ M)) (Φ : φ → K)
  (𝒲 : Finset (MvPolynomial (M × φ) F)) (R : MvPolynomial M F) (T : Set (aux_decl_252 F K)), AuxNs6188 P₀ t y →
  auxDef_682 P₀ g → Fintype.card M + Fintype.card φ + 𝒲.card ≤ g → (∀ f, aux_sym_96 F t y g H (Φ f)) →
  (∀ O ∈ T, t ∈ O.1 ∧ ∀ f, Φ f ∈ O.1) →
  (∀ h ∈ 𝒲, h.totalDegree ≤ g ∧ MvPolynomial.aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) h ≠ 0) →
  R ≠ 0 → R.totalDegree ≤ N → G (g + N) < T.encard →
    ∃ x : M → aux_decl_252 F K, (∀ i, x i ∈ T) ∧
      (∀ h ∈ 𝒲, MvPolynomial.eval (fun p : M × φ => aux_sym_42 (x p.1) (Φ p.2)) h ≠ 0) ∧
      MvPolynomial.eval (fun i => aux_sym_42 (x i) t) R ≠ 0

def auxDef_9721 : Prop := AuxNs1781 → auxDef_9374 → AuxNs3435 → numberFieldMvpolyAevalDef_4 →
  ∀ G, aux_sym_8606 G → auxDef_8623 G → numberFieldDerivationMvpolyDef_6 G^[40]

def auxDef_11892 : Prop := AuxNs1781 → auxDef_9374 → ∀ G, aux_sym_8606 G → auxDef_8623 G → numberFieldDerivationMvpolyDef_3 G^[40]

def auxDef_11306 : Prop := auxDef_9374 → derivationMatrixDetDef_8 → auxDef_12171 → numberFieldMvpolyAevalDef_4 → auxDef_9721 →
  auxDef_11892 → auxDef_9647

end AuxNs3019.AuxNs6255
