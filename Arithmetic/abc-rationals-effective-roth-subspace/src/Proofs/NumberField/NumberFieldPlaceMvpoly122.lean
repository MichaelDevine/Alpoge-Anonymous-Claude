import Proofs.NumberField.NumberFieldPlaceMvpoly128
import Proofs.WittVector.WittNumberFieldPlace14
import Proofs.MvPolynomial.MvpolyCard4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs13
import Proofs.NumberField.NumberFieldPlaceMvpoly129
import Proofs.Computability.ComputableLe8

noncomputable section

namespace aux_sym_4781.AuxNs508

open _root_.aux_sym_4157 _root_.NumberField Height MvPolynomial Module

def cardDef_117 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
      aux_sym_5167.wittNumberFieldMvpolyDef_16 d ι κ n s k (G k) (G k)

def cardDef_18 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 g 𝓜.dl ∧
    aux_sym_5167.V.aux_sym_7037.AuxNs4315 g 𝓜.W ∧ (∀ f, aux_sym_5167.V.aux_sym_7037.AuxNs4315 g (𝓜.el f)) ∧
      ∀ β, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (𝓜.P β)

def _root_.aux_sym_5167.V.aux_sym_7037.numberFieldMvpolyFinrankDef_95 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ) (δ C : ℝ), 0 < s → mvpolyPolyIdealDef_13 𝓜 I →
    mvpolyPolyIdealDef_10 𝓜 I → cardDef_18 g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → mvpolyIdealAevalDef_2 I c → (∀ g, ht (c g) ≤ ρ * J) →
          ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → aux_sym_416 c t 𝓜.dl ≠ 0 →
          mvpolyPolyEvalDef_8 c t ϑ 𝓜.W = 0 → (∀ f, aux_sym_416 c t 𝓜.dl * v f =
              mvpolyPolyEvalDef_8 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              aux_sym_5167.V.aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            aux_sym_4781.mvpolyDef_267 e (r * J) t

structure AuxNs6132 (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] AuxNs6132.fintype

def AuxNs6132.AuxNs597 {σ : Type} (S : AuxNs6132 σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (S.H j)) ∧ ∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (S.R i)

def AuxNs6132.mvpolyAevalDef {σ F : Type} [Fintype σ] [Field F] (S : AuxNs6132 σ) (c : S.γ → F)
    (t : σ → F) : Prop :=
  aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 S.U S.H c ∧
    aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 S.T
      (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def AuxNs6132.auxDef_6880 {σ F : Type} (S : AuxNs6132 σ) (c : S.γ → F) (t : σ → F) :
    S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def numberFieldPlaceSumDef_2 (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] (x : ι → F) (v : σ → ι → F) : Prop :=
  ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
    (∀ w, aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 x v (a w) ≠ 0) ∧ (∀ w, aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 x v (b w) ≠ 0) ∧
      (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        aux_sym_5167.V.aux_sym_5267 (aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 x v) (fun I s => x (I s)) a b

def auxDef_5819 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : AuxNs6132 σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (ρ i)) → S.AuxNs597 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
      1 ≤ g' * r → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x v →
        S.mvpolyAevalDef c (x ∘ .inl) → numberFieldPlaceSumDef_2 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G g) (x ∘ .inl) ∨
          aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G g) (S.auxDef_6880 c (x ∘ .inl)) ∨
          aux_sym_4781.mvpolyDef_267 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def _root_.aux_sym_5167.V.aux_sym_7037.numberFieldDef_146 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : AuxNs6132 σ) (c : S.γ → F)
    (t : σ → F), Fintype.card σ ≤ g → S.AuxNs597 g → S.mvpolyAevalDef c t →
    (aux_sym_5167.V.aux_sym_7037.aux_sym_6190 g (S.auxDef_6880 c t) → ∃ (S' : AuxNs6132 σ) (c' : S'.γ → F),
      S'.AuxNs597 (G g) ∧ S'.mvpolyAevalDef c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (aux_sym_4781.mvpolyDef_267 g r fun i : S.T => t i) → ∃ (S' : AuxNs6132 σ) (c' : S'.γ → F),
      S'.AuxNs597 (G g) ∧ S'.mvpolyAevalDef c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
        S'.T.card < S.T.card

def numberFieldMvpolyFinrankDef_66 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x v → numberFieldPlaceSumDef_2 g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
      aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G g) (x ∘ .inl)

def _root_.aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
    aux_sym_5167.V.aux_sym_7037.AuxNs6360 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def mvpolyCardDef_7 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (ρ i)) → aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x v →
    (∀ v', aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x v' → v' = v) ∧ (∀ s l, aux_sym_5167.V.aux_sym_7037.AuxNs6360 (G g) x (v s l)) ∧
      ∀ I, aux_sym_5167.V.aux_sym_7037.AuxNs6360 (G g) x (aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 x v I)

def _root_.aux_sym_5167.V.aux_sym_7037.auxDef_4561 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def _root_.aux_sym_5167.V.aux_sym_7037.AuxNs6293 (G : ℕ → ℕ) : Prop :=
  numberFieldLogCardDef G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) ∧ AuxNs2565.AuxNs2475 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) ∧
    numberFieldPlaceFinrankDef_60 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) ∧
    mvpolyFinsetEvalDef_3 G G ∧ numberFieldMvpolyFinrankDef_2 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) ∧
      numberFieldMvpolyFinrankDef_80 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G)

def finsetSumDef_31 (B aux_sym_10515 : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (aux_sym_10515 j) + 1) * (aux_sym_10515 j + 1)

def auxDef_5011 (B aux_sym_10515 : ℕ → ℕ) : ℕ → ℕ := aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] (finsetSumDef_31 B aux_sym_10515)

def auxDef_7010 : Prop :=
  ∀ B aux_sym_10515 : ℕ → ℕ, aux_sym_5167.cardDef_25 B → aux_sym_5167.cardDef_132 aux_sym_10515 →
    aux_sym_5167.V.aux_sym_7037.aux_sym_8606 (finsetSumDef_31 B aux_sym_10515) ∧ cardDef_117 (finsetSumDef_31 B aux_sym_10515)

def auxDef_11579 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → aux_sym_5167.V.aux_sym_7037.numberFieldDef_146 G'

def auxDef_8746 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 3 G G' → aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263 G'

def auxDef_6769 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 3 G G' → cardDef_117 G →
    aux_sym_5167.V.aux_sym_7037.numberFieldMvpolyFinrankDef_95 G'

def auxDef_11130 : Prop :=
  ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G G' → aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263 →
    aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.numberFieldMvpolyFinrankDef_95 → auxDef_5819 G'

def auxDef_7837 : Prop :=
  ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 2 G G' → aux_sym_5167.V.aux_sym_7037.numberFieldDef_146 G → auxDef_5819 G → numberFieldMvpolyFinrankDef_66 G'

def auxDef_4133 : Prop :=
  ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G G' → aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263 →
    aux_sym_5167.V.aux_sym_7037.AuxNs5983 G numberFieldMvpolyFinrankDef_66 → aux_sym_5167.V.aux_sym_7037.AuxNs6293 G'

def computableDef_8 : Prop :=
  aux_sym_5167.V.aux_sym_7037.computableDef_3 → ∀ B aux_sym_10515 : ℕ → ℕ, Computable B → Computable aux_sym_10515 →
    aux_sym_5167.V.aux_sym_7037.AuxNs6293 (auxDef_5011 B aux_sym_10515) →
      Computable (auxDef_5011 B aux_sym_10515) ∧ AuxNs2565.computableDef_110

section AuxNs896

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem AuxNs6582.at {i : ℕ} (h : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G^[99 ^ i] P) (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.aux_sym_10940 hij)

theorem AuxNs6582.next {i : ℕ} (h : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G^[99 ^ i] P) (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G)
    (hi : i ≤ 99 := by norm_num) : aux_sym_5167.V.aux_sym_7037.AuxNs5983 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G)^[99 ^ 0] P :=
  fun _ h' => h _ fun b => (hG.aux_sym_1554 hi b).trans (h' b)

theorem NumberFieldPlaceNs26.aux_lem_28837 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (i : ℕ)
    (h : ∀ G', aux_sym_5167.V.aux_sym_7037.Lift G^[99 ^ i] G' → P G') : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.aux_sym_1034 i h')

theorem NumberFieldPlaceNs26.aux_lem_2203 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G)
    (h : ∀ G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G^[99 ^ 0] G' → P G') :
    aux_sym_5167.V.aux_sym_7037.AuxNs5983 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

end AuxNs896

end aux_sym_4781.AuxNs508
