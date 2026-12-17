module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly71
public import Proofs.MvPolynomial.MvpolyPolyPowerSeriesDefs2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace86
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly112

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

open Classical in
def aux_sym_42 (O : aux_decl_252 F K) (f : K) : F := if h : f ∈ O.1 then (O.2.2 f h).choose else 0

def aux_sym_96 (F : Type) [Field F] [NumberField F] [Algebra F K] (t y : K) (g : ℕ) (H : ℝ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ auxDef_682 A g ∧ B.natDegree ≤ g ∧ (∀ i j, ht ((A.coeff i).coeff j) ≤ H) ∧
    (∀ j, ht (B.coeff j) ≤ H) ∧ aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

structure AuxNs302 (𝓑 : AuxNs143 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ) : Prop where
  aux_sym_5632 : AuxNs699 F K
  model : AuxNs6188 P 𝓑.t y
  degree : auxDef_682 P g
  height_le : aux_decl_136 P ≤ H
  smooth : 𝓑.auxDef_101
  integral : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l
  integral_inv : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)
  card_le : Fintype.card 𝓑.AuxNs73 ≤ g
  aux_sym_1636 : ∀ l, 𝓑.d l ≤ g
  basis : ∀ l, aux_sym_96 F 𝓑.t y g H (𝓑.ω l) ∧ aux_sym_96 F 𝓑.t y g H (𝓑.dual l)
  table : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H

def AuxNs5089 (𝓑 : AuxNs143 F K) (y : K) (H : ℝ) (O : aux_decl_252 F K) : Prop := (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (aux_sym_42 O 𝓑.t) ≠ 0 ∧
  ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1 ∧ ht (aux_sym_42 O f) ≤ H

def AuxNs2745 (𝓑 : AuxNs143 F K) (q : 𝓑.AuxNs73 → aux_decl_252 F K) : Prop :=
  Function.Injective (fun j => aux_sym_42 (q j) 𝓑.t) ∧ (∀ j, ∀ e ≤ Fintype.card 𝓑.AuxNs73, aux_sym_42 (q j) 𝓑.t ≠ (e : ℕ)) ∧
    (Matrix.of fun j b => aux_sym_42 (q j) (𝓑.s b)).det ≠ 0

structure DerivationAlgHomStruct2 {D : Derivation F K K} {ι : Type} [DecidableEq ι] (P : AuxNs216 D ι) (z : AuxStruct13 P.L F)
    (O : ι → aux_decl_252 F K) : Prop where
  mem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ z.A ∧ z.val (P.x i f) = aux_sym_42 (O i) f
  const : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c
  aux_sym_940 : ∀ i, ∀ a ∈ z.A, P.pd i a ∈ z.A
  inv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A

def auxDef_13650 {L A : Type} [Field L] (z : AuxStruct13 L F) (H : MvPolynomial A L) : MvPolynomial A F :=
  ∑ β ∈ H.support, MvPolynomial.monomial β (z.val (H.coeff β))

structure DerivFinsetCardStruct (𝓑 : AuxNs143 F K) (q : 𝓑.AuxNs73 → aux_decl_252 F K) {M : Type} [DecidableEq M] (x : M → aux_decl_252 F K)
    (Γ : Finset K) {L : ℕ} (S : AuxStruct2 F M L) : Prop where
  deriv : ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ ∀ j : ℕ, j ≤ L → aux_sym_42 (x i) (𝓑.D^[j] f) ∈ S.V (Pi.single i (j : ℤ)) 1 0
  diff : ∀ i (c : F), (∃ l ≠ i, c = aux_sym_42 (x l) 𝓑.t) ∨ (∃ j, c = aux_sym_42 (q j) 𝓑.t) ∨
    (∃ e ≤ Fintype.card 𝓑.AuxNs73, c = (e : ℕ)) → aux_sym_42 (x i) 𝓑.t ≠ c ∧ (aux_sym_42 (x i) 𝓑.t - c)⁻¹ ∈ S.V (Pi.single i 1) 0 0
end Defs

variable (G : ℕ → ℕ)

def aux_decl_521 (g : ℕ) : ℕ := 12 * g ^ 3

def auxDef_8623 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K)
  (D : Derivation F K K) (g : ℕ) (H : ℝ), AuxNs6188 P t y → D t = 1 → auxDef_682 P g → aux_decl_136 P ≤ H →
    {O : aux_decl_252 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G g ∧
    ∀ a b, aux_sym_96 F t y g H a → aux_sym_96 F t y g H b →
      (∀ f, f = a + b ∨ f = a * b ∨ f = a⁻¹ ∨ f = D a → aux_sym_96 F t y (G g) (G g * (1 + H)) f) ∧
      (a ≠ 0 → {O : aux_decl_252 F K | aux_sym_42 O a = 0 ∨
        G g * (1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y)) < ht (aux_sym_42 O a)}.encard ≤ G g) ∧
      (D a ≠ 0 → {O : aux_decl_252 F K | G g * (1 + H + ht (aux_sym_42 O a)) < ht (aux_sym_42 O b)}.encard ≤ G g) ∧
      ∀ O : aux_decl_252 F K, t ∈ O.1 → ht (aux_sym_42 O a) ≤ G g * (1 + H + ht (aux_sym_42 O t))

def numberFieldPolyDef_5 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K)
  (g : ℕ) (H : ℝ), AuxNs699 F K → AuxNs6188 P₀ t₀ y₀ → auxDef_682 P₀ g → aux_decl_136 P₀ ≤ H →
    ∃ (𝓑 : AuxNs143 F K) (P : F[X][X]) (y : K), AuxNs302 𝓑 P y (G g) (G g * (1 + H)) ∧
      aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) t₀ ∧ aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) y₀

def numberFieldPolyFinsetDef_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), AuxNs302 𝓑 P y g H → ∃ (Ξ : Finset K) (S : Finset F), Ξ.card + S.card ≤ G g ∧
    (∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) u) ∧ (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G g * (1 + H)) ∧
    ∀ (O : aux_decl_252 F K) (H' : ℝ), AuxNs5089 𝓑 y H' O → (∀ u ∈ Ξ, aux_sym_42 O u ≠ 0) → ∀ w : AbsoluteValue F ℝ,
      (∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ u ∈ Ξ, ∀ a,
        auxDef_4924 w (G g) (aux_sym_42 O (𝓑.s a)) (ν ^ G g * w (aux_sym_42 O (𝓑.D u / u)))) ∧
      (IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ u ∈ Ξ, w (aux_sym_42 O u) = 1 ∧ ∀ a b,
        w (aux_sym_42 O (𝓑.s a)) ≤ w (aux_sym_42 O (𝓑.D u)) ∧
          w (aux_sym_42 O (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a))) ≤ w (aux_sym_42 O (𝓑.D u)) ^ 3)

def numberFieldDerivationDef_4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (D : Derivation F K K)
  (ι : Type) [Fintype ι] [DecidableEq ι] (P : AuxNs216 D ι) (O : ι → aux_decl_252 F K), (∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) →
    ∃ z, DerivationAlgHomStruct2 P z O

def numberFieldMvpolyPolyDef_4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty))
  (z : AuxStruct13 P.L F), AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q → DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.AuxNs73 → AlgebraicClosure F, (∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ D, D₀ ≤ D → D ≤ G (g + D₀) →
      MvPolynomial.aeval v (auxDef_13650 z (mvpolyDef_171 P e D)) = 0) → v = 0

def numberFieldPolyCardDef_3 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty))
  (z : AuxStruct13 P.L F), AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q → DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) →
    ∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ D β, ht ((auxDef_13650 z (mvpolyDef_171 P e D)).coeff β) ≤ G (g + D) * (1 + H)

def numberFieldPolyFinsetDef_9 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty))
  (z : AuxStruct13 P.L F), AuxNs302 𝓑 P₀ y g H → (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q → DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) →
    ∃ Γ : Finset K, Γ.card ≤ G g ∧ (∀ f ∈ Γ, aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → aux_decl_252 F K) (k D L : ℕ) (S : AuxStruct2 F M L),
        Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D → 4 * D ≤ L → DerivFinsetCardStruct 𝓑 q x Γ S →
          ∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ β : M →₀ ℕ,
            (aux_sym_6637 (fun i a => aux_sym_42 (x i) (𝓑.s a)) (auxDef_13650 z (mvpolyDef_171 P e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D))

def numberFieldDerivationPolyDef_3 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), cardDef_46 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t y : K) (D : Derivation F K K)
    (g g' : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M] [Fintype φ] [DecidableEq A] [DecidableEq M]
    (P : AuxNs216 D (A ⊕ M)) (q : A → aux_decl_252 F K) (Φ : φ → K) (𝒰 : Finset P.L) (S : Finset F) (T : Set (aux_decl_252 F K)),
    AuxNs6188 P₀ t y → D t = 1 → auxDef_682 P₀ g → aux_decl_136 P₀ ≤ H → (∀ j, ∀ f ∈ (q j).1, D f ∈ (q j).1) →
    Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, aux_sym_96 F t y g H (Φ f)) →
    (∀ u ∈ 𝒰, u ≠ 0 ∧ AuxNs6360 g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    G g ≤ g' → Q g' (finrank ℚ F) → G (g + N g') < T.encard →
      ∃ (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F), (∀ i, x i ∈ T ∧ (∀ f, Φ f ∈ (x i).1) ∧ ∀ f ∈ (x i).1, D f ∈ (x i).1) ∧
        DerivationAlgHomStruct2 P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, z.val u ≠ 0) ∧ ∀ Ξ : M → Finset P.L, AuxNs6727 (P.pd ∘ Sum.inr) Ξ →
          (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) →
            aux_sym_270 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ
              (G g * (1 + H + ∑ i, (ht (aux_sym_42 (x i) t) + ht (aux_sym_42 (x i) y))) / (g' + 1) +
                max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)))

def numberFieldPolyMatrixDef_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73), AuxNs302 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, AuxNs5089 𝓑 y H (q b)) → AuxNs2745 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ h_step_14826 : M → Finset P.L) (B : Set (aux_decl_252 F K)),
      n + 𝒰.card + S.card ≤ G (g + k) ∧ (∀ f, aux_sym_96 F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ AuxNs6360 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G (g + k) * (1 + H)) ∧ AuxNs6727 (P.pd ∘ Sum.inr) Ξ ∧ AuxNs6727 (P.pd ∘ Sum.inr) h_step_14826 ∧
      (∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ h_step_14826 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) ∧ B.encard ≤ G g ∧
      ∀ (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F) (E : ℝ), 0 ≤ E → (∀ i, x i ∉ B ∧ AuxNs5089 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationAlgHomStruct2 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        aux_sym_270 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E →
        aux_sym_270 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) h_step_14826 E →
          (∀ i, ht (aux_sym_42 (x i) 𝓑.t) ≤ G g * (1 + H₀ + E + H / (k + 1)) + G (g + k)) ∧
          (Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (aux_sym_5765 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (aux_sym_5765 P j a₀ i) ≠ 0 ∧ z.val (AuxNs336 P j o a₀ a₁ i) ≠ 0 ∧
            (∀ a, ht (z.val (aux_sym_177 P j o a₀ a i)) ≤ G g * (E + H / (k + 1)) + G (g + k)) ∧
            ∀ i' ∉ insert o (Set.range j), (i ≠ i' → z.val (aux_sym_177 P j o a₀ a₁ i) ≠ z.val (aux_sym_177 P j o a₀ a₁ i')) ∧
              ht (z.val (AuxNs336 P j o a₀ a₁ i) / z.val (AuxNs336 P j o a₀ a₁ i')) ≤ G g * (E + H / (k + 1)) + G (g + k)

def numberFieldPolyMatrixDef : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K) (y : K)
  (H B : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [Fintype M] [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M))
  (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73) (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F), AuxNs699 F K → 𝓑.auxDef_101 →
    o ∉ Set.range j → aux_sym_2928 F K + 2 * aux_decl_521 (aux_sym_2928 F K) ^ 2 + 2 ≤ Fintype.card M → (∀ i, AuxNs5089 𝓑 y H (x i)) →
    DerivationAlgHomStruct2 P z (Sum.elim q x) → (Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b)).det ≠ 0 →
    (∀ a, z.val (aux_sym_5765 P j a o) ≠ 0) →
    (∀ i ∉ insert o (Set.range j), z.val (aux_sym_5765 P j a₀ i) ≠ 0 ∧ z.val (AuxNs336 P j o a₀ a₁ i) ≠ 0 ∧
      (∀ a, ht (z.val (aux_sym_177 P j o a₀ a i)) ≤ B) ∧ ∀ i' ∉ insert o (Set.range j),
        (i ≠ i' → z.val (aux_sym_177 P j o a₀ a₁ i) ≠ z.val (aux_sym_177 P j o a₀ a₁ i')) ∧
          ht (z.val (AuxNs336 P j o a₀ a₁ i) / z.val (AuxNs336 P j o a₀ a₁ i')) ≤ B) →
      ∃ (P' : F[X][X]) (t' y' : K), AuxNs6188 P' t' y' ∧ auxDef_682 P' (aux_decl_521 (aux_sym_2928 F K)) ∧
        aux_decl_136 P' ≤ G (aux_sym_2928 F K) * (1 + B)

def numberFieldPolyFinrankDef_33 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), cardDef_46 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g g' : ℕ), AuxNs699 F K →
    2 ≤ aux_sym_2928 F K → AuxNs6188 P t y → auxDef_682 P g → G g ≤ g' → Q g' (finrank ℚ F) →
      {O : aux_decl_252 F K | G g * (1 + aux_decl_136 P + max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|))) <
        ht (aux_sym_42 O t) + ht (aux_sym_42 O y)}.encard ≤ G (g + N g')

def numberFieldPolyFinrankDef_2 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), cardDef_46 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g k g' : ℕ) (H E : ℝ)
    (T : Set (aux_decl_252 F K)), AuxNs699 F K → 2 ≤ aux_sym_2928 F K → AuxNs6188 P t y → auxDef_682 P g → aux_decl_136 P ≤ H →
    (∀ O ∈ T, ht (aux_sym_42 O t) ≤ H) → G (g + k) ≤ g' → Q g' (finrank ℚ F) → G (g + k + N g') < T.encard →
    H / (k + 1) + G g * max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + G (g + k) ≤ E →
      (∃ (P' : F[X][X]) (t' y' : K), AuxNs6188 P' t' y' ∧ auxDef_682 P' (aux_decl_521 (aux_sym_2928 F K)) ∧ aux_decl_136 P' ≤ E) ∧
        ∃ O ∈ T, ht (aux_sym_42 O t) + ht (aux_sym_42 O y) ≤ G g * aux_decl_136 P + E

end AuxNs3019.AuxNs6255
