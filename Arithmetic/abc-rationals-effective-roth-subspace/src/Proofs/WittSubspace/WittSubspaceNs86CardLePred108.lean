import Proofs.WittSubspace.WittSubspaceNs86MvpolyPolyInf
import Proofs.WittSubspace.ExplicitBoundsMvpolyPoly56
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122Part2
import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758Part2
import Proofs.WittSubspace.EffectiveFormTangent2Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3170WittSubspaceLe

noncomputable section

namespace ExplicitBounds.WittSubspaceNs86

open _root_.AbcStatement _root_.NumberField Height MvPolynomial Module

def IsCardLePred108 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
      Arithmetic2.MvpolyPolyDiscrStruct4 d ι κ n s k (G k) (G k)

def IsWittSubspacePropPred4 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Arithmetic2.V.EffectiveForm.Bounded2 g 𝓜.dl ∧
    Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 g 𝓜.W ∧ (∀ f, Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 g (𝓜.el f)) ∧
      ∀ β, Arithmetic2.V.EffectiveForm.Bounded2 g (𝓜.P β)

def _root_.Arithmetic2.V.EffectiveForm.IsMvpolyPolyIdealExistsPred148 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ) (δ C : ℝ), 0 < s → IsMvpolyPolyPropPred122 𝓜 I →
    IsMvpolyPolyPropPred108 𝓜 I → IsWittSubspacePropPred4 g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → IsMvpolyPolyPropPred66 I c → (∀ g, ht (c g) ≤ ρ * J) →
          ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → mvpolyPolyDef_56 c t 𝓜.dl ≠ 0 →
          mvpolyPolyDef_1012 c t ϑ 𝓜.W = 0 → (∀ f, mvpolyPolyDef_56 c t 𝓜.dl * v f =
              mvpolyPolyDef_1012 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              Arithmetic2.V.infPlaceFinPlaceDef_4 (fun β => (v (𝓜.absDef_232 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            ExplicitBounds.IsMvpolyPolyInfPlaceExistsPred10 e (r * J) t

structure WittSubspaceNs1090 (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] WittSubspaceNs1090.fintype

def WittSubspaceNs1090.AbelianHeightsNs38 {σ : Type} (S : WittSubspaceNs1090 σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Arithmetic2.V.EffectiveForm.Bounded2 g (S.H j)) ∧ ∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (S.R i)

def WittSubspaceNs1090.IsWittSubspacePropPred {σ F : Type} [Fintype σ] [Field F] (S : WittSubspaceNs1090 σ) (c : S.γ → F)
    (t : σ → F) : Prop :=
  Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 S.U S.H c ∧
    Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 S.T
      (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def WittSubspaceNs1090.wittSubspaceDef_536 {σ F : Type} (S : WittSubspaceNs1090 σ) (c : S.γ → F) (t : σ → F) :
    S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def IsWittSubspacePropPred12 (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] (x : ι → F) (v : σ → ι → F) : Prop :=
  ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
    (∀ w, Arithmetic2.V.EffectiveForm.matrixDetDef_4 x v (a w) ≠ 0) ∧ (∀ w, Arithmetic2.V.EffectiveForm.matrixDetDef_4 x v (b w) ≠ 0) ∧
      (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        Arithmetic2.V.infPlaceFinPlaceDef_4 (Arithmetic2.V.EffectiveForm.matrixDetDef_4 x v) (fun I s => x (I s)) a b

def IsSubmodulePrimeExistsPred4 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : WittSubspaceNs1090 σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) → S.AbelianHeightsNs38 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
      1 ≤ g' * r → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Arithmetic2.V.EffectiveForm.Tangent2 ρ x v →
        S.IsWittSubspacePropPred c (x ∘ .inl) → IsWittSubspacePropPred12 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Arithmetic2.V.EffectiveForm.Exceptional (G g) (x ∘ .inl) ∨
          Arithmetic2.V.EffectiveForm.Exceptional (G g) (S.wittSubspaceDef_536 c (x ∘ .inl)) ∨
          ExplicitBounds.IsMvpolyPolyInfPlaceExistsPred10 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def _root_.Arithmetic2.V.EffectiveForm.IsCardExistsPred100 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : WittSubspaceNs1090 σ) (c : S.γ → F)
    (t : σ → F), Fintype.card σ ≤ g → S.AbelianHeightsNs38 g → S.IsWittSubspacePropPred c t →
    (Arithmetic2.V.EffectiveForm.Exceptional g (S.wittSubspaceDef_536 c t) → ∃ (S' : WittSubspaceNs1090 σ) (c' : S'.γ → F),
      S'.AbelianHeightsNs38 (G g) ∧ S'.IsWittSubspacePropPred c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (ExplicitBounds.IsMvpolyPolyInfPlaceExistsPred10 g r fun i : S.T => t i) → ∃ (S' : WittSubspaceNs1090 σ) (c' : S'.γ → F),
      S'.AbelianHeightsNs38 (G g) ∧ S'.IsWittSubspacePropPred c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
        S'.T.card < S.T.card

def IsMvpolyPolyDiscrLePred (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      Arithmetic2.V.EffectiveForm.Tangent2 ρ x v → IsWittSubspacePropPred12 g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
      Arithmetic2.V.EffectiveForm.Exceptional (G g) (x ∘ .inl)

def _root_.Arithmetic2.V.EffectiveForm.IsSumLePred28 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
    Arithmetic2.V.EffectiveForm.QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def IsMvpolyPolyCardLePred20 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) → Arithmetic2.V.EffectiveForm.Tangent2 ρ x v →
    (∀ v', Arithmetic2.V.EffectiveForm.Tangent2 ρ x v' → v' = v) ∧ (∀ s l, Arithmetic2.V.EffectiveForm.QuotOfSize (G g) x (v s l)) ∧
      ∀ I, Arithmetic2.V.EffectiveForm.QuotOfSize (G g) x (Arithmetic2.V.EffectiveForm.matrixDetDef_4 x v I)

def _root_.Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def _root_.Arithmetic2.V.EffectiveForm.PolynomialRingsNs2120 (G : ℕ → ℕ) : Prop :=
  IsMvpolyPolyInfPlaceLePred6 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) ∧ WittSubspaceNs424.PolynomialRingsNs780 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) ∧
    IsFinPlaceLogHeightDiscrExistsPred G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) ∧
    IsMvpolyPolyAbsExistsPred34 G G ∧ IsMvpolyPolyDerivExistsPred2 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) ∧
      IsMvpolyPolyEqPred94 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G)

def sumDef_162 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)

def wittSubspaceDef_420 (B blockSize : ℕ → ℕ) : ℕ → ℕ := Arithmetic2.V.EffectiveForm.jump^[7] (sumDef_162 B blockSize)

def IsWittSubspaceEqPred800 : Prop :=
  ∀ B blockSize : ℕ → ℕ, Arithmetic2.IsCardLePred14 B → Arithmetic2.IsCardLePred122 blockSize →
    Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 (sumDef_162 B blockSize) ∧ IsCardLePred108 (sumDef_162 B blockSize)

def IsWittSubspaceEqPred1296 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → Arithmetic2.V.EffectiveForm.IsCardExistsPred100 G'

def IsWittSubspaceEqPred990 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 3 G G' → Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 G'

def IsWittSubspaceEqPred790 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 3 G G' → IsCardLePred108 G →
    Arithmetic2.V.EffectiveForm.IsMvpolyPolyIdealExistsPred148 G'

def IsWittSubspaceEqPred1248 : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 1 G G' → Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 →
    Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.IsMvpolyPolyIdealExistsPred148 → IsSubmodulePrimeExistsPred4 G'

def IsWittSubspaceEqPred890 : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 2 G G' → Arithmetic2.V.EffectiveForm.IsCardExistsPred100 G → IsSubmodulePrimeExistsPred4 G → IsMvpolyPolyDiscrLePred G'

def IsWittSubspaceEqPred484 : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 1 G G' → Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 →
    Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G IsMvpolyPolyDiscrLePred → Arithmetic2.V.EffectiveForm.PolynomialRingsNs2120 G'

def IsComputableLePred : Prop :=
  Arithmetic2.V.EffectiveForm.IsComputableEqPred2 → ∀ B blockSize : ℕ → ℕ, Computable B → Computable blockSize →
    Arithmetic2.V.EffectiveForm.PolynomialRingsNs2120 (wittSubspaceDef_420 B blockSize) →
      Computable (wittSubspaceDef_420 B blockSize) ∧ WittSubspaceNs424.IsComputableExistsPred134

section WittSubspaceNs138

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem WittSubspaceNs1156.at {i : ℕ} (h : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G^[99 ^ i] P) (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.discr_log_abs_le_lem_54 hij)

theorem WittSubspaceNs1156.next {i : ℕ} (h : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G^[99 ^ i] P) (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G)
    (hi : i ≤ 99 := by norm_num) : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 (Arithmetic2.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ fun b => (hG.core_arithmetic_le_lem_926 hi b).trans (h' b)

theorem WittSubspaceNs868.core_arithmetic_eq_lem_22326 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (i : ℕ)
    (h : ∀ G', Arithmetic2.V.EffectiveForm.Lift G^[99 ^ i] G' → P G') : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.core_arithmetic_le_lem_572 i h')

theorem WittSubspaceNs868.core_arithmetic_eq_lem_1572 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G)
    (h : ∀ G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 1 G^[99 ^ 0] G' → P G') :
    Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 (Arithmetic2.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

end WittSubspaceNs138

end ExplicitBounds.WittSubspaceNs86
