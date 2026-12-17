import Proofs.NumberField.NumberFieldPlaceDerivation8

section

noncomputable section
namespace aux_sym_4781.AuxNs3157.AuxNs47
open aux_sym_5167 aux_sym_5167.V _root_.aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def intermediateFieldMvpolyAlgHomDef : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : aux_sym_5167.V.AuxStruct13 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → mvpolyFinsetAevalDef_14 T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : aux_sym_5167.V.AuxStruct13 K' F),
      AuxNs245 z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def AuxNs5252 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), mvpolyFinsetAevalDef_14 T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) →
    aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤
      μ.totalDegree ∧ mvpolyFinsetAevalDef_14 (T.erase j)
          (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def AuxNs4698 (X : AuxStruct121) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : AuxNs508.AuxNs6132 (Fin X.s ⊕
    τ))
    (c : S.γ → ℚ) : Prop :=
  S.mvpolyAevalDef c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def cardDef_148 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : AuxNs508.AuxNs6132 (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.AuxNs32 g → card τ ≤ g → S.AuxNs597 g → AuxNs4698 X ω S c →
    ∃ (X' : AuxStruct121) (ε : AuxStruct121.AuxNs447 X X'), ε.derivationDef_22 ω ∧ X'.AuxNs32 (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.aux_sym_7257 h J → (∀ t, ht (ω t) ≤ h * J) → X'.aux_sym_7257 h J) ∧
      ∀ e r, X'.AuxNs995 e r → aux_sym_6190 e (S.auxDef_6880 c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        mvpolyDef_267 e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def cardSumDef_16 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : AuxNs508.AuxNs6132 (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.AuxNs597 g → AuxNs4698 X ω S c →
    (aux_sym_6190 g (S.auxDef_6880 c (Sum.elim (X.z.val ∘ X.T) ω)) → X.AuxNs995 g (G g * (1 + ∑ k, ht (c
        k))) ∨
      ∃ (S' : AuxNs508.AuxNs6132 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.AuxNs597 (G g) ∧
          AuxNs4698 X ω S' c' ∧
        (∀ k', ∃ k, c' k' = c k) ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (mvpolyDef_267 g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.AuxNs995 g r ∨
      ∃ (S' : AuxNs508.AuxNs6132 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.AuxNs597 (G g) ∧
          AuxNs4698 X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def cardDef_17 : Prop := ∀ (X : AuxStruct121) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : AuxNs508.AuxNs6132 (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.AuxNs32 g → X.aux_sym_7257 g J → card τ ≤ g
      →
      (∀ t, ht (ω t) ≤ g * J) → S.AuxNs597 g →
  AuxNs4698 X ω S c → g ≤ g' → X.AuxNs296 (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.AuxNs995 (G' g) (J / (g' + 1)) ∨ X.auxDef_9139 G ω g (G' g) J ∨
      ∃ (S' : AuxNs508.AuxNs6132 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.AuxNs597 (G' g) ∧
          AuxNs4698 X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def _root_.aux_sym_5167.V.AuxNs1934.AuxNs47.numberFieldMvpolyCardDef_3 : Prop :=
  ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, aux_sym_388 g (A m l)) →
    (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧
      ∀ m, ∑ l, aeval p (A m l) * a l = 0

def _root_.aux_sym_5167.V.AuxNs1934.AuxNs47.numberFieldMvpolyFinsetDef_2 : Prop :=
  ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F),
    card ι ≤ g → (∀ i, aux_sym_388 g (ρ i)) → mvpolyFinsetAevalDef_14 T (fun i => subst p (ρ i)) x →
    ∀ l, mvpolyDef_267 (G g) (G g * (1 + ∑ k, ht (p k)))
      fun o : Option T => o.elim (x l) fun t => x t

def _root_.aux_sym_5167.V.AuxNs1934.AuxNs47.sumDef_64 : Prop :=
  ∀ (X : AuxStruct121) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.AuxNs1374 g (G g) J →
    AlgebraicIndependent X.κ t → (∀ k, aux_sym_9536 g X.y (t k)) →
    mvpolyDef_267 g r (X.z.val ∘ t) →
    mvpolyDef_267 (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def AuxNs1299 : Prop := ∃ X : AuxStruct121, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.aux_decl_607 G g J

def auxDef_3680 : Prop := intermediateFieldDerivationDef_10 → intermediateFieldMvpolyAlgHomDef → AuxNs508.Field.AuxNs6622
    → ∀ G G', Lift G G' →
  AuxNs32.AuxNs263 G → cardDef_148 G'
def auxDef_6953 : Prop := AuxNs5252 → ∀ G G', Lift G G' → aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 G →
    cardSumDef_16 G'
def auxDef_870 : Prop := ∀ G G', AuxNs156 1 G G' → cardDef_148 G → cardSumDef_16 G → cardDef_17 G G'
def auxDef_2532 : Prop := ∀ G H G', AuxNs156 1 H G' → cardDef_17 G H → aux_sym_5167.V.AuxNs1934.auxDef_78 G G'
def AuxNs653 : Prop := ∀ G G', Lift G G' → aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 G →
  aux_sym_5167.V.AuxNs1934.AuxNs47.numberFieldMvpolyCardDef_3 G'
def AuxNs1589 : Prop := ∀ G G', Lift G G' → aux_sym_5167.V.AuxNs1934.AuxNs47.numberFieldMvpolyCardDef_3 G →
  aux_sym_5167.V.AuxNs1934.AuxNs47.numberFieldMvpolyFinsetDef_2 G'
def AuxNs1821 : Prop := aux_sym_5167.V.AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs2616.AuxNs370.intermediateFieldDerivationSumDef_2 →
  ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → aux_sym_5167.V.AuxNs1934.AuxNs47.numberFieldMvpolyFinsetDef_2 G →
    aux_sym_5167.V.AuxNs1934.AuxNs47.sumDef_64 G'

end aux_sym_4781.AuxNs3157.AuxNs47
