module
public import Proofs.WittSubspace.EffectiveFormTangent2
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758
public import Proofs.WittSubspace.VAbelianHeights36
public import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def IsCardLePred42 (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → MvpolyPolyDiscrStruct4 d ι κ n s k (G k) (G k)

def PolynomialRingsNs1628 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded2 g 𝓜.dl ∧ PolynomialRingsNs1488 g 𝓜.W ∧
    (∀ f, PolynomialRingsNs1488 g (𝓜.el f)) ∧ ∀ β, Bounded2 g (𝓜.P β)

def IsMvpolyPolyIdealExistsPred148 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → PolynomialRingsNs1628 g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 → (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ infPlaceFinPlaceDef_4 (fun β => (v (𝓜.absDef_232 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            IsMvpolyPolyExistsPred246 e (r * J) t

structure MatrixLinearStateNs (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] MatrixLinearStateNs.fintype

def MatrixLinearStateNs.PolynomialRingsNs10 {σ : Type} (S : MatrixLinearStateNs σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded2 g (S.H j)) ∧ ∀ i, Bounded2 g (S.R i)

def MatrixLinearStateNs.ArtinGaloisNs1958 {σ F : Type} [Fintype σ] [Field F] (S : MatrixLinearStateNs σ) (c : S.γ → F) (t : σ → F) : Prop :=
  IsMvpolyPolyPropPred238 S.U S.H c ∧ IsMvpolyPolyPropPred238 S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def MatrixLinearStateNs.ncard_supp_eq_zero_of_lin_indep_lem {σ F : Type} (S : MatrixLinearStateNs σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def IsMvpolyPolyLogHeightExistsPred58 (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, matrixDetDef_4 x v (a w) ≠ 0) ∧ (∀ w, matrixDetDef_4 x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b

def IsMvpolyPolyCardLePred14 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MatrixLinearStateNs σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.PolynomialRingsNs10 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent2 ρ x v → S.ArtinGaloisNs1958 c (x ∘ .inl) → IsMvpolyPolyLogHeightExistsPred58 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ Exceptional (G g) (S.ncard_supp_eq_zero_of_lin_indep_lem c (x ∘ .inl)) ∨
          IsMvpolyPolyExistsPred246 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def IsCardExistsPred100 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MatrixLinearStateNs σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.PolynomialRingsNs10 g → S.ArtinGaloisNs1958 c t →
  (Exceptional g (S.ncard_supp_eq_zero_of_lin_indep_lem c t) → ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G g) ∧ S'.ArtinGaloisNs1958 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (IsMvpolyPolyExistsPred246 g r fun i : S.T => t i) → ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G g) ∧ S'.ArtinGaloisNs1958 c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def IsMvpolyPolyCardLePred4 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), Tangent2 ρ x v → IsMvpolyPolyLogHeightExistsPred58 g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → Exceptional (G g) (x ∘ .inl)

def IsSumLePred28 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def IsMvpolyPolyCardLePred28 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Bounded2 g (ρ i)) → Tangent2 ρ x v → (∀ v', Tangent2 ρ x v' → v' = v) ∧ (∀ s l, QuotOfSize (G g) x (v s l)) ∧
      ∀ I, QuotOfSize (G g) x (matrixDetDef_4 x v I)

def wittSubspaceDef_390 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def PolynomialRingsNs2120 (G : ℕ → ℕ) : Prop := IsMvpolyPolyInfPlaceNeZeroPred4 G (wittSubspaceDef_390 G) ∧ WittSubspaceNs424.PolynomialRingsNs780 G (wittSubspaceDef_390 G) ∧ IsFinPlaceLogHeightFinrankExistsPred G (wittSubspaceDef_390 G) ∧
  WittSubspaceNs100 G G ∧ WittSubspaceNs218 G (wittSubspaceDef_390 G) ∧ MatrixLinearNs1126 G (wittSubspaceDef_390 G)

def baseBound (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)

def vojtaBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blockSize)

def CoreArithmeticNs2410 : Prop := ∀ B blockSize : ℕ → ℕ, IsCardLePred14 B → IsCardLePred122 blockSize →
  CoreArithmeticNs3170 (baseBound B blockSize) ∧ IsCardLePred42 (baseBound B blockSize)
def AbelianHeightsNs30 : Prop := ∀ G G', Lift G G' → IsSumLePred28 G'
def CombinatoricsGraphQuotientsNs : Prop := ∀ G G', Lift G G' → IsMvpolyPolyCardLePred28 G'
def IsWittSubspaceEqPred1272 : Prop := ∀ G G', Lift G G' → IsCardExistsPred100 G'
def IsWittSubspaceEqPred966 : Prop := ∀ G G', CoreArithmeticNs78 3 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G'
def IsWittSubspaceEqPred24 : Prop := ∀ G G', CoreArithmeticNs78 3 G G' → IsCardLePred42 G → IsMvpolyPolyIdealExistsPred148 G'
def IsWittSubspaceEqPred1566 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CoreArithmeticNs3494 G PolynomialRingsNs10.CoreArithmeticNs134 → CoreArithmeticNs3494 G IsMvpolyPolyIdealExistsPred148 → IsMvpolyPolyCardLePred14 G'
def IsWittSubspaceEqPred1380 : Prop := ∀ G G', CoreArithmeticNs78 2 G G' → IsCardExistsPred100 G → IsMvpolyPolyCardLePred14 G → IsMvpolyPolyCardLePred4 G'
def IsWittSubspaceEqPred592 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CoreArithmeticNs3494 G PolynomialRingsNs10.CoreArithmeticNs134 → CoreArithmeticNs3494 G IsMvpolyPolyCardLePred4 → PolynomialRingsNs2120 G'

theorem witt_subspace_prop_lem_322 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138) (base : CoreArithmeticNs2410) (next : IsWittSubspaceEqPred1272) (size : IsWittSubspaceEqPred966) (gate : IsWittSubspaceEqPred24)
    (step : IsWittSubspaceEqPred1566) (core_arithmetic_eq_lem_18102 : IsWittSubspaceEqPred1380) (core_arithmetic_eq_lem_2052 : IsWittSubspaceEqPred592) {B blockSize : ℕ → ℕ}
    (abelian_heights_prop_lem_146 : IsCardLePred14 B) (pass : IsCardLePred122 blockSize) : PolynomialRingsNs2120 (vojtaBound B blockSize) := by
  obtain ⟨h₀, hc⟩ := base B blockSize abelian_heights_prop_lem_146 pass
  unfold vojtaBound
  generalize baseBound B blockSize = G at h₀ hc
  have up : ∀ i j, CoreArithmeticNs78 i G (jump^[i + j] G) := (witt_subspace_eq_of_mvpoly_poly_lem_350 _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, CoreArithmeticNs3170 (jump^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (witt_subspace_eq_of_mvpoly_poly_lem_350 _ ih).2.2.1
  have mid : ∀ i j, CoreArithmeticNs78 j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : IsMvpolyPolyCardLePred14 (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : IsCardExistsPred100 (jump^[4] G) := next _ _ ((witt_subspace_eq_of_mvpoly_poly_lem_350 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact core_arithmetic_eq_lem_2052 _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => core_arithmetic_eq_lem_18102 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

def CoreArithmeticNs3590 : Prop := IsComputableEqPred2 → ∀ B blockSize : ℕ → ℕ, Computable B → Computable blockSize →
  PolynomialRingsNs2120 (vojtaBound B blockSize) → Computable (vojtaBound B blockSize) ∧ WittSubspaceNs424.IsComputableExistsPred134

def IsWittSubspaceEqPred1342 : Prop := ∀ e C, MatrixLinearNs1126 e C → IsAbelianHeightsExistsPred188
def IsWittSubspaceEqPred1486 : Prop := ∀ e K, WittSubspaceNs100 e K → IsMvpolyPolyAbsExistsPred42

end Arithmetic2.V.EffectiveForm
