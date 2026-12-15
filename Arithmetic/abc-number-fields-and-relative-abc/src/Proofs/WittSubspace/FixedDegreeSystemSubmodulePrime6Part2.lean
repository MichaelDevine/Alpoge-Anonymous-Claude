import Proofs.WittSubspace.RelativeFormDefsOrderPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open AbcStatement (ht)
open Fintype (card)

def submodulePrimeDef_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) {κ S : Type} [CommRing S] [Algebra K S]
    (r : ArtinGaloisNs1088 p κ S) : Submodule K S :=
  (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 1 ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def CoreArithmeticNs114 {K S φ : Type} [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S) (𝓕 : ℕ → φ → Submodule K S)
    (len : ℕ) : Prop := ∃ 𝒞 : ℕ → Submodule K S, 𝒞 0 = ⊥ ∧
  (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ f, 𝒞 (a + 1) ≤ 𝓕 a f ⊔ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪

structure WittSubspaceSystemNs (γ ι ζ φ μ κ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  z : μ → φ → ζ → MvPolynomial (γ ⊕ ι) ℤ
  β : μ → φ → MvPolynomial (γ ⊕ ι) ℤ
  ρ : κ → MvPolynomial (γ ⊕ ι) ℤ

namespace WittSubspaceSystemNs
variable {γ ι ζ φ μ κ : Type} (𝒜 : WittSubspaceSystemNs γ ι ζ φ μ κ)
def PolynomialRingsNs10 (g : ℕ) : Prop :=
  Bounded2 g 𝒜.D ∧ (∀ j f i, Bounded2 g (𝒜.z j f i)) ∧ (∀ j f, Bounded2 g (𝒜.β j f)) ∧ ∀ i, Bounded2 g (𝒜.ρ i)
def SchemesCurvesNs32 (j : μ) : CombinatoricsGraphNs30 γ ι ζ φ :=
  ⟨𝒜.D, Polynomial.X, fun f i => Polynomial.C (𝒜.z j f i), fun f => Polynomial.C (𝒜.β j f), Polynomial.monic_X⟩
def WittPrimeStruct2 (p : ℕ) [Fact p.Prime] (n k len : ℕ) (lin_indep_exists_lem : ℕ → μ) (c : γ → WittSubspaceNs46 p) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p ι S) (E : WittVector p S),
    let val := abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) x
    val 𝒜.D * E = 1 → CoreArithmeticNs114 (wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n (fun o : Option ι => o.elim E x) k)
      (submodulePrimeDef_6 p (AlgClosureLoc6 p) n k fun i => val (𝒜.ρ i))
      (fun a f => Submodule.span (AlgClosureLoc6 p) {(E * val (𝒜.β (lin_indep_exists_lem a) f)).coeff 0 ^ p ^ (n - 1)} *
        wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n (fun i => E * val (𝒜.z (lin_indep_exists_lem a) f i)) k) len
end WittSubspaceSystemNs

section System
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {α β κ : Type} (den : MvPolynomial α (WittSubspaceNs46 p)) (num : β → MvPolynomial α (WittSubspaceNs46 p))
  (ρ : κ → MvPolynomial α (WittSubspaceNs46 p))
def IsPrimePrimeEqPred (u : ℕ → α) (τ : α ⊕ β → ℝ) (γ : ℕ → ℝ) (k len : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (α ⊕ β) S) (E : WittVector p S),
    wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (x ∘ .inl) den * E = 1 → (∀ l, x (.inr l) = E * wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (x ∘ .inl) (num l)) →
    let 𝒪 := wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n (fun o : Option α => o.elim E (x ∘ .inl)) k
    let 𝓡 := submodulePrimeDef_6 p (AlgClosureLoc6 p) n k fun i => wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (x ∘ .inl) (ρ i)
    ∃ 𝒞 : ℕ → Submodule (AlgClosureLoc6 p) S, 𝒞 0 = ⊥ ∧ (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ q ∈ 𝒞 (a + 1),
      ∃ P R : MatrixLinearNs166 (AlgClosureLoc6 p) n (α ⊕ β), P ∈ IsSubmoduleAbsLePred p _ _ τ (γ a) ∧ P ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
        q ∈ Submodule.span (AlgClosureLoc6 p) {ev (AlgClosureLoc6 p) _ x P} * 𝒪 ⊔ (𝒞 a ⊔ 𝓡) * 𝒪 ∧
        ev (AlgClosureLoc6 p) _ x (P - coeffDef_60 p (AlgClosureLoc6 p) n (u a) * R) ∈ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
end System

def IsMvpolyPolyPropPred212 {α β κ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) : Option (β ⊕ κ) → MvPolynomial ((α ⊕ β) ⊕ Bool) R
  | some (.inl l) => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | some (.inr i) => rename (.inl ∘ .inl) (ρ i)
  | none => X (.inr true) - (1 + X (.inr false) * rename (.inl ∘ .inl) den)

def PolynomialRingsNs1424 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β S : Type) [Field K] [CharP K p] [Field S] [Algebra K S] (n : ℕ)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (x : ArtinGaloisNs1088 p (α ⊕ β) S)
  (A : MatrixLinearNs166 K n (α ⊕ β)), 0 < n → Function.Injective (ev K (fun _ : α => n) (x ∘ .inl)) →
  (wittMvpolyPolyDef_6 p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, wittMvpolyPolyDef_6 p K (x ∘ .inl) den * x (.inr l) = wittMvpolyPolyDef_6 p K (x ∘ .inl) (num l)) → ev K _ x A = 0 →
    IsMvpolyPolyNeZeroPred8 p K n den num A

def IsMvpolyPolyPrimeLePred10 : Prop := ∀ (N n k H len t c : ℕ), 0 < n → c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 →
  ∀ k' ≥ c ^ 3, ∀ (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ]
    (den : MvPolynomial α (WittSubspaceNs46 p)) (num : β → MvPolynomial α (WittSubspaceNs46 p)) (ρ : κ → MvPolynomial α (WittSubspaceNs46 p)) (u : ℕ → α)
    (τ : (α ⊕ β) ⊕ Bool → ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    (∀ i, (ρ i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → IsPrimePrimeEqPred p n den num ρ u (τ ∘ .inl) γ k len →
    ∀ x : (α ⊕ β) ⊕ Bool → WittSubspaceNs46 p, (∀ i, eval x (IsMvpolyPolyPropPred212 den num ρ i) = 0) →
      IsMvpolyPolyPropPred136 p n (3 * len) k' x (IsMvpolyPolyPropPred212 den num ρ)
        (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
        (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) τ
        (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ (j / 3) + (t * (n * N + N + 1) : ℕ) else c) →
      (eval (fun l => x (.inl (.inl l))) den).coeff 0 = 0

variable (G : ℕ → ℕ)
def IsMvpolyPolyLePred46 : Prop := ∀ (γ α β κ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype κ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (u : ℕ → α)
  (n len y g : ℕ), 0 < n → n + len + card α + card β + card κ ≤ y → y ≤ g → Bounded2 g den → (∀ l, Bounded2 g (num l)) →
  (∀ i, Bounded2 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (γ' : ℕ → ℝ) (c : γ → 𝓞 F) z τ M,
    MvpolyPolyStruct200 den num g (G y) (1 / (g + 2) ^ G y) J c z τ M → (∀ i, abelianHeightsDef_36 c (z ∘ .inl) (ρ i) = 0) →
    (∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ logNorm (z (.inl (u a)))) →
    ¬ ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), g < p → IsUnit (s M) →
      IsPrimePrimeEqPred p n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) (fun i => specialize (s ∘ c) (ρ i)) u τ γ'
        g len

def mvpolyPolyDerivDef_2 {γ ι φ μ : Type} (j : μ) : Option γ ⊕ WittSubspaceNs64 ι φ → Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) :=
  Sum.map id (Sum.map id fun w => (j, w))

def IsMvpolyPolyLePred40 : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ] (𝒜 : WittSubspaceSystemNs γ ι ζ φ μ κ) (n k len g : ℕ) (lin_indep_exists_lem : ℕ → μ) (den cof : μ → _) (num : μ → _)
  (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ), 0 < n →
  (∀ j, CoreArithmeticNs3336 (𝒜.SchemesCurvesNs32 j) (n * k) 0 (den j) (cof j) (num j)) → n + k + card φ + card μ ≤ g → 𝒜.PolynomialRingsNs10 g →
  (∀ j, Bounded2 g (den j) ∧ Bounded2 g (cof j) ∧ ∀ l, Bounded2 g (num j l)) →
  (∀ (R : Type) [CommRing R] c' x (c : γ → R) (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
    (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
    ∀ i, abelianHeightsDef_36 c' x (ρ' i) = (c' none * x (.inl none)) ^ g * abelianHeightsDef_36 c t (𝒜.ρ i)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittSubspaceNs46 p) (c : γ → WittSubspaceNs46 p), (∀ a, c' (some a) = c' none * c a) →
    𝒜.WittPrimeStruct2 p n k len lin_indep_exists_lem c → ∀ (τ : _ ⊕ μ × WittSubspaceStruct6 ζ φ → ℝ) (s s' : μ → ℝ), (∀ j, 0 ≤ s j ∧ ∀ f,
      τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧
        ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j) → ∀ k' ≥ G g,
    IsPrimePrimeEqPred p n (specialize c' (∏ j, rename (mvpolyPolyDerivDef_2 j) (den j)))
      (fun l => specialize c' (rename (mvpolyPolyDerivDef_2 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (mvpolyPolyDerivDef_2 j) (den j)))
      (fun i => specialize c' (ρ' i)) (fun a => .inr (lin_indep_exists_lem a, .inr 0)) τ
      (fun a => τ (.inl (.inr (lin_indep_exists_lem a, .inr 1))) + s' (lin_indep_exists_lem a) + (n * k : ℕ) * s (lin_indep_exists_lem a)) k' len

def IsInfPlaceFinPlacePrimeLePred : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [Fintype κ]
  [Nonempty μ] (𝒜 : WittSubspaceSystemNs γ ι ζ φ μ κ) (n len y g : ℕ) (lin_indep_exists_lem : ℕ → μ), 0 < n →
  n + len + card ι + card κ + card μ * (card φ + 1) * (card ζ + 1) ≤ y → y ≤ g → card γ ≤ g → 𝒜.PolynomialRingsNs10 g →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, 𝒜.WittPrimeStruct2 p n g len lin_indep_exists_lem c) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
    (b : μ → FinitePlace F → φ), (g + 2) ^ G y * (RelativeForm.height_2 c + mvpolyPolyIdealDef_30 (G y) F) ≤ J → (∀ l, ht (t l) ≤ g * J) →
    abelianHeightsDef_36 c t 𝒜.D ≠ 0 → (∀ j f, abelianHeightsDef_36 c t (𝒜.β j f) ≠ 0) → (∀ i, abelianHeightsDef_36 c t (𝒜.ρ i) = 0) →
    (∀ j (w : InfinitePlace F) i, w (abelianHeightsDef_36 c t (𝒜.z j (a j w) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
    (∀ j (w : FinitePlace F) i, w (abelianHeightsDef_36 c t (𝒜.z j (b j w) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
    ¬ ∀ i < len, finrank ℚ F * J ≤
      infPlaceFinPlaceDef_2 (fun f => abelianHeightsDef_36 c t (𝒜.β (lin_indep_exists_lem i) f) / abelianHeightsDef_36 c t 𝒜.D) (a (lin_indep_exists_lem i)) (b (lin_indep_exists_lem i))

def WittSubspaceUniversalNs4 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs1424
def WittSubspaceNs130 : Prop := PolynomialRingsNs54 → CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs1424 → IsMvpolyPolyPrimeLePred10
def IsWittSubspaceEqPred760 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → RelativeForm.WittSubspaceStruct94 (artinGaloisDef_40 0 1) →
  RelativeForm.MvpolyPolyCoeffStruct18 fun y => (y + 2) ^ (6 * 10 ^ 18)
def IsWittSubspaceEqPred1314 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → WittSubspaceStruct234 → EffectiveForm.PolynomialRingsNs52.MvpolyPolyCoeffStruct52 (artinGaloisDef_40 0 1) →
  (RelativeForm.MvpolyPolyCoeffStruct18 fun y => (y + 2) ^ (6 * 10 ^ 18)) → IsMvpolyPolyPrimeLePred10 → IsMvpolyPolyLePred46 fun y => (y + 2) ^ (2 * 10 ^ 19)
def WittSubspaceNs816 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → WittSubspaceNs48.IsWittPrimeCoeffExistsPred2 → IsMvpolyPolyLePred40 fun g => (g + 2) ^ 20
def IsWittSubspaceEqPred814 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → WittSubspaceNs136 → EffectiveForm.CombinatoricsGraphNs518 →
  ExplicitInequalities.InfPlaceFinPlaceStruct8 (artinGaloisDef_40 0 1) → EffectiveForm.PolynomialRingsNs52.IsNatDegExistsPred10 (artinGaloisDef_40 0 1) → IsSumLePred28 (artinGaloisDef_40 0 1) →
  (IsMvpolyPolyLePred40 fun g => (g + 2) ^ 20) → (IsMvpolyPolyLePred46 fun y => (y + 2) ^ (2 * 10 ^ 19)) →
  IsInfPlaceFinPlacePrimeLePred fun y => (y + 2) ^ 10 ^ 20

end Arithmetic2.FixedDegree
