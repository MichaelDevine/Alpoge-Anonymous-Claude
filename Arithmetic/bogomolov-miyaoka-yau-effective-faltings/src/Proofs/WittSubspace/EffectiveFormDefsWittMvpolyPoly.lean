module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyMvpoly
public import Proofs.WittSubspace.WittSubspaceNs42MatrixLinearNs166

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 pull PolynomialRingsNs54)

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}

def wittMvpolyPolyDef_30 (f : MvPolynomial ι ℤ) : WittVector p (MatrixLinearNs166 K 2 ι) := aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) K) f

def mvpolyPolySubmoduleDef_26 (f : MvPolynomial ι ℤ) : MatrixLinearNs166 K 2 ι := (wittMvpolyPolyDef_30 p K f).coeff 0 ^ p

def IsMvpolyPolySubmoduleExistsPred6 (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (MatrixLinearNs166 K 2 ι) :=
  Submodule.span K {a | ∃ i, ∃ j < 2, a = (wittMvpolyPolyDef_30 p K (ρ i)).coeff j} * IsSubmoduleAbsLePred p _ K 1 b

def submoduleDef_74 (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (MatrixLinearNs166 K 2 ι) :=
  submoduleAbsDef_20 p K 2 b (fun i => wittMvpolyPolyDef_30 p K (ρ i)) * IsSubmoduleAbsLePred p _ K 1 b

structure IsArtinGaloisNeZeroPred14 (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (t : ℕ)
    (𝒯 : MatrixLinearNs166 K 2 ι →ₗ[K] MatrixLinearNs166 K 2 ι) : Prop where
  degree : ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ IsSubmoduleAbsLePred p _ K τ γ,
    𝒯 A ∈ IsSubmoduleAbsLePred p _ K τ (γ + t * t₀)
  prop_fld_1914 : ∀ h A, 𝒯 (mvpolyPolySubmoduleDef_26 p K h * A) = mvpolyPolySubmoduleDef_26 p K h * 𝒯 A
  value : ∀ x : ArtinGaloisNs1088 p ι K, IsWittMvpolyPropPred (Set.range ρ) Δ x → ∀ A,
    ev K _ x (𝒯 A) = (aeval x Δ).coeff 0 ^ (2 * p) * ev K _ x A
  null : ∀ b, ∀ A ∈ IsMvpolyPolySubmoduleExistsPred6 p K ρ b, 𝒯 A ∈ submoduleDef_74 p K ρ (b + t)
end Defs

def ArtinGaloisLeibnizNs4 {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (c : ℕ) : Prop :=
  ∀ N : ℕ, ∃ η : ι → MvPolynomial (ι ⊕ Option κ) ℤ,
    (∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
      ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))) ∧
    ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
      Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
        Ideal.span {X (.inr none) * rename .inl Δ - 1}

def IsMvpolyPolyPrimeLePred46 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p] (f : MvPolynomial ι ℤ),
  (∀ (c : ℕ) (τ : ι → ℝ) (t : ℝ), f.totalDegree ≤ c → 0 ≤ t → (∀ l, τ l ≤ t) →
    (wittMvpolyPolyDef_30 p K f).coeff 0 ∈ IsSubmoduleAbsLePred p _ K τ (c * t / p) ∧ (wittMvpolyPolyDef_30 p K f).coeff 1 ∈ IsSubmoduleAbsLePred p _ K τ (c * t)) ∧
  mvpolyPolySubmoduleDef_26 p K f = IsPolynomialRingsExistsPred102 p _ K (map (Int.castRingHom K) f) ∧
  ∀ (S : Type) [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S), ∀ j < 2,
    ev K _ x ((wittMvpolyPolyDef_30 p K f).coeff j) = (aeval x f).coeff j

def MvpolyPolyIdealStruct162 : Prop := ∀ (K β : Type) [Field K] [IsAlgClosed K] [Fintype β] (ν : β → Polynomial K)
  (h : MvPolynomial β K), (∀ b, ν b ≠ 0) →
  (∀ x : β → K, (∀ b, (ν b).eval (x b) = 0 ∧ (Polynomial.derivative (ν b)).eval (x b) ≠ 0) → eval x h = 0) →
    (∏ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b))) ^ 2 * h ∈
      Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K))

def MvpolyPolyIdealStruct10 : Prop := ∀ (K β : Type) [Field K] [Fintype β] (ν : β → Polynomial K) (r : MvPolynomial β K),
  r ∈ Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K)) →
    (∀ b, r.degreeOf b < (ν b).natDegree) → r = 0

def MvpolyPolyPrimeStruct62 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
  (Δ : MvPolynomial ι ℤ) (c : ℕ), ArtinGaloisLeibnizNs4 ρ Δ c → (∀ i, (ρ i).totalDegree ≤ c) → Δ.totalDegree ≤ c →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], p ≠ 2 → (wittMvpolyPolyDef_30 p K Δ).coeff 0 ≠ 0 →
    ∃ 𝒯, IsArtinGaloisNeZeroPred14 p K ρ Δ (9 * c + 2) 𝒯

variable (G : ℕ → ℕ)

def WittSubspaceStruct54 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PlaquetteModels ι) (g : ℕ), 𝒟.Sized2 g →
  ArtinGaloisLeibnizNs4 𝒟.rel 𝒟.matrix_linear_eq_lem_128 (G g) ∧ (∀ l, Bounded2 (G g) (𝒟.rel l)) ∧ Bounded2 (G g) 𝒟.matrix_linear_eq_lem_128 ∧ Bounded2 (G g) 𝒟.lead

def TensorLiouvilleNs2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PlaquetteModels ι) (g : ℕ), 𝒟.Sized2 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 g,
    ∃ A' ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 (G g), (∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0) ∧
      mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 ^ g * A - A' ∈ IsMvpolyPolySubmoduleExistsPred6 p K 𝒟.rel (G g)

def WittSubspaceNs190 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PlaquetteModels ι) (g : ℕ), 𝒟.Sized2 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 g,
    ∃ r : MatrixLinearNs166 K 2 ι, (∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree) ∧
      mvpolyPolySubmoduleDef_26 p K 𝒟.lead ^ g * A - r ∈
        Submodule.span K (Set.range fun l => (wittMvpolyPolyDef_30 p K (𝒟.rel l)).coeff 0) * IsSubmoduleAbsLePred p _ K 1 (G g)

def DyadicSignedPlaquetteExpansion : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PlaquetteModels ι) (g : ℕ), 𝒟.Sized2 g →
  ∃ e ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    ∀ A ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 g, (∀ x : ArtinGaloisNs1088 p ι K, IsWittMvpolyPropPred (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A = 0) →
      mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ e * A ∈ IsMvpolyPolySubmoduleExistsPred6 p K 𝒟.rel (G g)

def ArtinGaloisNs2974 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PlaquetteModels ι) (g : ℕ), 𝒟.Sized2 g →
  ∃ t ≤ G g, ∀ a : ℕ, ∃ e k : ℕ, e + k ≤ G (g + a) ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], p ≠ 2 →
    ∀ (u : ι) (τ : ι → ℝ) (t₀ γ : ℝ) (P R : MatrixLinearNs166 K 2 ι) (x₀ : ArtinGaloisNs1088 p ι K), (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      P ∈ IsSubmoduleAbsLePred p _ K τ γ → P ∈ IsSubmoduleAbsLePred p _ K 1 g → R ∈ IsSubmoduleAbsLePred p _ K 1 g →
      (∀ x : ArtinGaloisNs1088 p ι K, IsWittMvpolyPropPred (Set.range 𝒟.rel) 𝒟.E x → ev K _ x P = (x u).coeff 0 ^ p * ev K _ x R) →
      IsWittMvpolyPropPred (Set.range 𝒟.rel) 𝒟.E x₀ → ev K _ x₀ P ≠ 0 →
      ∃ Y B : MatrixLinearNs166 K 2 ι, Y ∈ IsSubmoduleAbsLePred p _ K τ (a * γ + t * t₀) ∧ Y ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ B ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
        mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ e * (Y - mvpolyPolySubmoduleDef_26 p K (X u) ^ a * B) ∈ submoduleDef_74 p K 𝒟.rel k ∧ ev K _ x₀ Y ≠ 0

def wittMvpolyDef_28 {ι κ : Type} (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) :
    κ ⊕ Fin 2 → MvPolynomial (ι ⊕ Fin 3) ℤ := Sum.elim (fun i => rename .inl (ρ i))
  ![X (.inr 1) - X (.inr 0) * rename .inl E, X (.inr 2) - X (.inl u) ^ a * X (.inr 1) ^ e]

def MvpolyPolyPrimeStruct56 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ)
  (u : ι) (d a e k g : ℕ), d + a + e + k ≤ g → E.totalDegree ≤ g → ∀ k' ≥ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (τ : ι ⊕ Fin 3 → ℝ) (γ' : ℝ) (γ : ℕ → ℝ)
    (Y B : Fin d → MatrixLinearNs166 K 2 ι), (∀ i, Y i ∈ IsSubmoduleAbsLePred p _ K (τ ∘ .inl) γ' ∧ Y i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ B i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
      mvpolyPolySubmoduleDef_26 p K E ^ e * (Y i - mvpolyPolySubmoduleDef_26 p K (X u) ^ a * B i) ∈ submoduleDef_74 p K ρ k) →
    d * (γ' + e * τ (.inr 1)) ≤ γ 0 →
    ∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      null (ι := (ι ⊕ Fin 3) × Fin d) (κ := (κ ⊕ Fin 2) × Fin d) (φ := Unit) p K 2 k'
        (fun q => aeval (fun l => threeSiteGhzOrWittVar p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, q.2)) (wittMvpolyDef_28 ρ E u a e q.1))
        (fun q => τ q.1) γ (fun _ _ => (∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr 2, i))) ^ 1) 1

def IsWittSubspaceEqPred1216 : Prop := ∀ G G', Lift G G' → WittSubspaceStruct54 G'
def IsWittSubspaceEqPred196 : Prop := IsMvpolyPolyPrimeLePred46 → MvpolyPolyPrimeStruct62
def IsWittSubspaceEqPred404 : Prop := IsMvpolyPolyPrimeLePred46 → ∀ G G', Lift G G' → WittSubspaceStruct54 G → TensorLiouvilleNs2 G'
def MatrixLinearNs2302 : Prop := IsMvpolyPolyPrimeLePred46 → MvpolyPolyCoeffStruct62 → ∀ G G', Lift G G' → WittSubspaceStruct54 G → WittSubspaceNs190 G'
def IsWittSubspaceEqPred1564 : Prop := IsMvpolyPolyPrimeLePred46 → IsWittPolyDerivExistsPred6 → MvpolyPolyIdealStruct162 → MvpolyPolyIdealStruct10 → ∀ G G', Lift G G' →
  WittSubspaceStruct54 G → TensorLiouvilleNs2 G → WittSubspaceNs190 G → DyadicSignedPlaquetteExpansion G'
def MatrixLinearNs2436 : Prop := IsMvpolyPolyPrimeLePred46 → MvpolyPolyPrimeStruct62 → ∀ G G', Lift G G' → WittSubspaceStruct54 G → DyadicSignedPlaquetteExpansion G → ArtinGaloisNs2974 G'
def IsWittSubspaceEqPred20 : Prop := PolynomialRingsNs54 → IsMvpolyPolyPrimeLePred46 → ∀ G G', Lift G G' → MvpolyPolyPrimeStruct56 G'

end Arithmetic2.CurveReduction.EffectiveForm
