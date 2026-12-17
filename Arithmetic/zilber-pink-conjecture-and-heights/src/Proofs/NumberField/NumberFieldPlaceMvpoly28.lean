module
public import Proofs.NumberField.NumberFieldPlaceMvpoly45
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
public import Proofs.WittVector.WittNumberFieldPlace8
public import Proofs.MvPolynomial.MvpolyComputableCard

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
open aux_sym_4157 NumberField Height MvPolynomial Module
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

def cardDef_54 (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → wittNumberFieldMvpolyDef_16 d ι κ n s k (G k) (G k)

def AuxNs4843 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ aux_sym_388 g 𝓜.dl ∧ AuxNs4315 g 𝓜.W ∧
    (∀ f, AuxNs4315 g (𝓜.el f)) ∧ ∀ β, aux_sym_388 g (𝓜.P β)

def numberFieldMvpolyFinrankDef_95 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → AuxNs4843 g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 → (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            mvpolyDef_257 e (r * J) t

structure AuxNs343 (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] AuxNs343.fintype

def AuxNs343.AuxNs32 {σ : Type} (S : AuxNs343 σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, aux_sym_388 g (S.H j)) ∧ ∀ i, aux_sym_388 g (S.R i)

def AuxNs343.aux_sym_6738 {σ F : Type} [Fintype σ] [Field F] (S : AuxNs343 σ) (c : S.γ → F) (t : σ → F) : Prop :=
  mvpolyFinsetAevalDef_14 S.U S.H c ∧ mvpolyFinsetAevalDef_14 S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def AuxNs343.aux_decl_202 {σ F : Type} (S : AuxNs343 σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def numberFieldDef_210 (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, matrixDetDef_2 x v (a w) ≠ 0) ∧ (∀ w, matrixDetDef_2 x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b

def numberFieldMvpolyCardDef_4 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : AuxNs343 σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) → S.AuxNs32 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), AuxNs332 ρ x v → S.aux_sym_6738 c (x ∘ .inl) → numberFieldDef_210 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        aux_sym_6190 (G g) (x ∘ .inl) ∨ aux_sym_6190 (G g) (S.aux_decl_202 c (x ∘ .inl)) ∨
          mvpolyDef_257 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def numberFieldDef_146 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : AuxNs343 σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.AuxNs32 g → S.aux_sym_6738 c t →
  (aux_sym_6190 g (S.aux_decl_202 c t) → ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G g) ∧ S'.aux_sym_6738 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (mvpolyDef_257 g r fun i : S.T => t i) → ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G g) ∧ S'.aux_sym_6738 c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def numberFieldMvpolyCardDef (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), AuxNs332 ρ x v → numberFieldDef_210 g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → aux_sym_6190 (G g) (x ∘ .inl)

def numberFieldSumDef_3 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  AuxNs6360 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def mvpolyCardDef_13 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, aux_sym_388 g (ρ i)) → AuxNs332 ρ x v → (∀ v', AuxNs332 ρ x v' → v' = v) ∧ (∀ s l, AuxNs6360 (G g) x (v s l)) ∧
      ∀ I, AuxNs6360 (G g) x (matrixDetDef_2 x v I)

def auxDef_4561 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def AuxNs6293 (G : ℕ → ℕ) : Prop := numberFieldSumDef_15 G (auxDef_4561 G) ∧ AuxNs2565.AuxNs2475 G (auxDef_4561 G) ∧ numberFieldPlaceFinrankDef_30 G (auxDef_4561 G) ∧
  AuxNs587 G G ∧ AuxNs1390 G (auxDef_4561 G) ∧ AuxNs2905 G (auxDef_4561 G)

def finsetSumDef_54 (B aux_sym_10515 : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (aux_sym_10515 j) + 1) * (aux_sym_10515 j + 1)

def auxDef_3659 (B aux_sym_10515 : ℕ → ℕ) : ℕ → ℕ := aux_sym_1727^[7] (finsetSumDef_54 B aux_sym_10515)

def AuxNs4113 : Prop := ∀ B aux_sym_10515 : ℕ → ℕ, cardDef_25 B → cardDef_132 aux_sym_10515 →
  aux_sym_8606 (finsetSumDef_54 B aux_sym_10515) ∧ cardDef_54 (finsetSumDef_54 B aux_sym_10515)
def AuxNs510 : Prop := ∀ G G', Lift G G' → numberFieldSumDef_3 G'
def AuxNs3416 : Prop := ∀ G G', Lift G G' → mvpolyCardDef_13 G'
def auxDef_11361 : Prop := ∀ G G', Lift G G' → numberFieldDef_146 G'
def auxDef_8560 : Prop := ∀ G G', AuxNs156 3 G G' → AuxNs32.AuxNs263 G'
def auxDef_499 : Prop := ∀ G G', AuxNs156 3 G G' → cardDef_54 G → numberFieldMvpolyFinrankDef_95 G'
def auxDef_13895 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs5983 G AuxNs32.AuxNs263 → AuxNs5983 G numberFieldMvpolyFinrankDef_95 → numberFieldMvpolyCardDef_4 G'
def auxDef_12397 : Prop := ∀ G G', AuxNs156 2 G G' → numberFieldDef_146 G → numberFieldMvpolyCardDef_4 G → numberFieldMvpolyCardDef G'
def auxDef_4969 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs5983 G AuxNs32.AuxNs263 → AuxNs5983 G numberFieldMvpolyCardDef → AuxNs6293 G'

theorem aux_lem_11105 (aux_sym_8186 : auxDef_9374) (base : AuxNs4113) (next : auxDef_11361) (size : auxDef_8560) (gate : auxDef_499)
    (step : auxDef_13895) (aux_sym_7831 : auxDef_12397) (aux_sym_1114 : auxDef_4969) {B aux_sym_10515 : ℕ → ℕ}
    (aux_sym_2185 : cardDef_25 B) (pass : cardDef_132 aux_sym_10515) : AuxNs6293 (auxDef_3659 B aux_sym_10515) := by
  obtain ⟨h₀, hc⟩ := base B aux_sym_10515 aux_sym_2185 pass
  unfold auxDef_3659
  generalize finsetSumDef_54 B aux_sym_10515 = G at h₀ hc
  have up : ∀ i j, AuxNs156 i G (aux_sym_1727^[i + j] G) := (aux_sym_8186 _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, aux_sym_8606 (aux_sym_1727^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (aux_sym_8186 _ ih).2.2.1
  have mid : ∀ i j, AuxNs156 j (aux_sym_1727^[i] G) (aux_sym_1727^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : numberFieldMvpolyCardDef_4 (aux_sym_1727^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : numberFieldDef_146 (aux_sym_1727^[4] G) := next _ _ ((aux_sym_8186 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact aux_sym_1114 _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => aux_sym_7831 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

def AuxNs6147 : Prop := computableDef_3 → ∀ B aux_sym_10515 : ℕ → ℕ, Computable B → Computable aux_sym_10515 →
  AuxNs6293 (auxDef_3659 B aux_sym_10515) → Computable (auxDef_3659 B aux_sym_10515) ∧ AuxNs2565.computableDef_110

def auxDef_11899 : Prop := ∀ e C, AuxNs2905 e C → auxDef_9005
def auxDef_13203 : Prop := ∀ e K, AuxNs587 e K → mvpolyFinsetEvalDef_7

end aux_sym_5167.V.aux_sym_7037
