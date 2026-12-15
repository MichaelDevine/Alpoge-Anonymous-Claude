module
public import Proofs.MatrixLinear.SharpFormLinIndepSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

structure CoreArithmeticNs3768 {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K) : Prop where
  rank : r < card κ ∧ c + 2 ≤ 2 * card κ
  val_fld_5888 : IsSubmoduleMemPred (Submodule.span K (Set.range b))
  val_fld_2646 : IsSubmoduleMemPred (Submodule.span K (Set.range fun a => b (.inl (.inl a))))
  kernel : ∀ x, sumDef_378 f g (b (.inl x)) = 0
  ne_zero : sumDef_378 f g (b (.inr ())) ≠ 0
  radical : ∀ a x, sumDef_378 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0
  lin_indep_det_exists_of_matrix_lem : (Matrix.of fun a a' => sumDef_378 f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def IsAbsSumEqZeroPred6 (R : ℕ) {K ι κ : Type} [Field K] [Fintype κ] (f : ι → K) (γ : κ → K) : Prop :=
  ∀ (l : κ) (e : κ → ℤ), (∀ i, |e i| ≤ R) → ∑ i, e i * (γ i / γ l) = 0 ∨ ∑ i, e i * (γ i / γ l) ∈ Set.range f

def ArtinGaloisNs430 : Prop := ∀ (𝒢 𝒢' : Germ ℚ) (ε : 𝒢.ArtinGaloisDefsNs 𝒢') (X L : ℕ) (κ β : Type) [Fintype κ] [Fintype β]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 2 ≤ X → 𝒢.CoreArithmeticNs36 X L v u →
    ∃ (n : ℕ) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K) (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K), 𝒢'.CoreArithmeticNs36 X L v' u' ∧
      (∀ x, (∀ i, v' (.inl i) (ε.j x) = ε.j (v i x)) ∧ (∀ i, v' (.inr i) (ε.j x) = 0) ∧ ∀ i, u' i (ε.j x) = ε.j (u i x)) ∧
      (IsSubmoduleMemPred (Submodule.span 𝒢.K (Set.range v)) → IsSubmoduleMemPred (Submodule.span 𝒢'.K (Set.range v')))

def IsMatrixLinearEqPred1322 : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ] (f g : κ → 𝒢.K)
  (v : μ → Derivation ℚ 𝒢.K 𝒢.K), let W := Submodule.span 𝒢.K (Set.range v)
  𝒢.SchemesCurvesNs180 a X L 4 → 𝒢.WittSubspaceNs36 a X L f → (∀ i, 𝒢.MatrixLinearNs2330 X L (g i)) → 𝒢.WittSubspaceNs64 X L v → IsSubmoduleMemPred W → (∃ i, g i = 1) →
  (∀ y : κ → 𝒢.K, ∃ d ∈ W, ∀ i, d (f i) / f i = y i) → (∀ d ∈ W, (∀ i, d (f i) / f i = 0 ∧ d (g i) = 0) → d = 0) →
    ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.WittSubspaceNs64 X (L + sumDef_256 a 4) b ∧
      Submodule.span 𝒢.K (Set.range b) = W ∧ CoreArithmeticNs3768 f g b

def PrimeAbsSumStruct : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : Option Nat.Primes) (R : ℕ) (x u u' : ι → ℚ)
  (I : κ → ι) (g y y' : κ → ℚ), 0 < R → (∀ l, x l ≠ 0) → WittSubspaceNs514 w 1 x u → WittSubspaceNs514 w 1 x u' → (∀ i, padicNormAbsPrimeDef w (g i) ≤ 1) →
  ∑ i, g i * (u (I i) / x (I i)) = 0 → ∑ i, g i * (u' (I i) / x (I i)) = 0 →
  (∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
    ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) →
    padicNormAbsPrimeDef w (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤
      w.elim (2 * card κ : ℝ) fun q => if ∀ i, |padicValRat q (x (I i))| ≤ R then 1 else ((q : ℕ) : ℝ)

def IsSubmoduleMatrixPrimeNeZeroPred : Prop := ∀ (𝒢 : Germ ℚ) (a X L R r c : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : ι → 𝒢.K)
  (f₀ g₀ : κ → 𝒢.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K) (ϑ : ℚ) (Λ : ℝ) (S : Finset Nat.Primes),
  𝒢.SchemesCurvesNs180 a X L 4 → 𝒢.WittSubspaceNs36 a X L f → 𝒢.WittSubspaceNs36 a X L f₀ → (∀ i, 𝒢.MatrixLinearNs2330 X L (g₀ i)) → 𝒢.WittSubspaceNs64 X L b →
  LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 b f).row → CoreArithmeticNs3768 f₀ g₀ b → ϑ ≠ 0 → 0 < R →
  CombinatoricsGraphNs1036 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 b f) (Real.exp (-Λ)) (fun x => ϑ * 𝒢.z.val (sumDef_378 f₀ g₀ (b x))) →
  (∀ w, ∃ (I : κ → ι) (γ : κ → 𝒢.K), (∀ x, sumDef_378 (f ∘ I) γ (b x) = sumDef_378 f₀ g₀ (b x)) ∧ IsAbsSumEqZeroPred6 R f γ ∧
    ∀ i, 𝒢.MatrixLinearNs2330 X L (γ i) ∧ (padicNormAbsPrimeDef w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R) →
    MatrixLinearAlgebraNs2 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 (b ∘ .inl ∘ .inl) f) (𝒢.polynomial_rings_eq_lem_4394 (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f)
      ((c / 2 + 1) * Λ - c / 2 * ∑ q ∈ S, Real.log (q : ℕ) - 9 * (a + 1) ^ 2)

def IsMatrixLinearEqPred246 : Prop := ∀ (𝒢 : Germ ℚ) (a X L R : ℕ) (h : ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (g : κ → 𝒢.K), let x := 𝒢.z.val ∘ f; let V := 𝒢.polynomial_rings_eq_lem_4394 v f
  𝒢.SchemesCurvesNs180 a X L 4 → R ≤ a → 𝒢.WittSubspaceNs36 a X L f → 𝒢.WittSubspaceNs64 X L v → (∀ i, 𝒢.MatrixLinearNs2330 X L (g i)) →
  (∀ I, (abelianHeightsDef_496 x V I).det ≠ 0 → logHeight ((abelianHeightsDef_496 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g)) ≤ h) →
    ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.WittSubspaceNs36 (card κ * (card ι * (2 * R + 1)) ^ card κ) X (L + sumDef_256 a 4) f' ∧
      (∀ k, logHeight₁ (𝒢.z.val (f' k)) ≤ h + card κ * R) ∧ ∀ I, (abelianHeightsDef_496 x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
        (∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 4) (γ i)) ∧ 𝒢.z.val ∘ γ = (abelianHeightsDef_496 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
          (∀ i, sumDef_378 (f ∘ I) γ (v i) = g i) ∧ IsAbsSumEqZeroPred6 R f' γ

def MatrixLinearBracketNs : Prop := MvpolyPolySumStruct8 → MatrixLinearStruct268 → ArtinGaloisNs430
def PolynomialRingsNs728 : Prop := MatrixLinearStruct192 → LinIndepSubmoduleCardStruct2 → MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → IsMatrixLinearEqPred1322
def WittSubspaceNs450 : Prop := MatrixLinearNs12.WittSubspaceNs188 → WittSubspaceNormsNs4 → PrimeAbsSumStruct
def WittSubspaceNs1070 : Prop := MatrixLinearStruct192 → MatrixLinearNs12.WittSubspaceNs188 → CoreArithmeticNs1122 → MatrixDetExpStruct2 → MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred →
  PrimeAbsSumStruct → IsSubmoduleMatrixPrimeNeZeroPred
def IsMatrixLinearEqPred110 : Prop := MvpolyPolySumStruct8 → MatrixStruct2 → IsMatrixLinearEqPred246
def MatrixLinearNs798 : Prop := MatrixLinearNs12.WittSubspaceNs188 → WittSubspaceNormsNs4 → ValStruct28 → IsMatrixDetNeZeroPred6 → CoreArithmeticNs1122 → LogHeightMatrixDetStruct → LogHeightPadicValLogStruct →
  MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → MatrixLinearStruct268 → IsWittSubspaceLePred → PolynomialRingsNs52 → MatrixStruct2 → ArtinGaloisNs430 → IsMatrixLinearEqPred1322 →
  IsSubmoduleMatrixPrimeNeZeroPred → IsMatrixLinearEqPred246 → IsExpExistsPred10

end Arithmetic2.V.SharpForm
