import Proofs.WittSubspace.WittSubspaceNs86CardLePred108
import Proofs.WittSubspace.WittSubspaceNs60SpecializePart2

noncomputable section
namespace ExplicitBounds.WittSubspaceNs86

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module _root_.AbcStatement
    WittSubspaceNs612.WittSubspaceNs60
open Fintype (card)
variable (G : ℕ → ℕ)

def IsMvpolyPolyIdealEqPred (g : ℕ) {γ ι ζ φ : Type} (𝒜 : WittSubspaceNs526 γ ι ζ φ) : Prop :=
  Arithmetic2.V.EffectiveForm.Bounded2 g 𝒜.D ∧ Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 g 𝒜.W ∧
    (∀ f i, Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 g (𝒜.z f i)) ∧ ∀ f, Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 g (𝒜.β f)

def IsMvpolyPolyPropPred164 {γ σ ν ζ φ : Type} (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → IsMvpolyPolyPropPred66 I c → (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → mvpolyPolyDef_56 c t 𝒜.D ≠ 0 → mvpolyPolyDef_1012 c t ϑ 𝒜.W = 0 →
      (∀ f, mvpolyPolyDef_1012 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (mvpolyPolyDef_1012 c t ϑ (𝒜.z (b w) i) / mvpolyPolyDef_56 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (mvpolyPolyDef_1012 c t ϑ (𝒜.z (a v) i) / mvpolyPolyDef_56 c t 𝒜.D) ≤ 1) →
      δ * J ≤ infPlaceFinPlaceDef_2
          (fun f => mvpolyPolyDef_1012 c t ϑ (𝒜.β f) / mvpolyPolyDef_56 c t 𝒜.D) a b →
      IsMvpolyPolyInfPlaceExistsPred10 e (r * J) fun l => t (.inl l)

def _root_.Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.IsMvpolyPolyIdealExistsPred100 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ)
    (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.ConvexMeasureNs2102 I → 𝒜.SchemesCurvesNs68 I n k e →
    n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
    IsMvpolyPolyIdealEqPred g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ IsMvpolyPolyPropPred164 𝒜 I d e δ C r ρ

def IsWittMvpolyPolyExistsPred24 : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
  den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → WittSubspaceNs940.coeffDef_18 p K n (β := β) den ≠ 0 →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  IsAbelianHeightsExistsPred40 p K n den num e u τ γ κ k →
    WittSubspaceNs468 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def IsMvpolyPolyExistsPred218 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g →
  Arithmetic2.V.EffectiveForm.Bounded2 g den →
  (∀ l, Arithmetic2.V.EffectiveForm.Bounded2 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    PolynomialRingsNs2298 den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1) * J ≤ a * Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      WittSubspaceNs940.coeffDef_18 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      WittSubspaceNs468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
        a a' κ E k) →
    IsMvpolyPolyCoeffExistsPred24 κ (r * J) fun i => z (.inl (e i))

def IsMvpolyPolyFinrankExistsPred6 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
    [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
  Arithmetic2.V.EffectiveForm.Bounded2 g den →
  (∀ l, Arithmetic2.V.EffectiveForm.Bounded2 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    PolynomialRingsNs2298 den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1 / k) * J ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      IsAbelianHeightsExistsPred40 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ
        γ' κ k) →
    IsMvpolyPolyCoeffExistsPred24 κ (r * J) fun i => z (.inl (e i))

def IsMvpolyPolyFinrankExistsPred108 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
    0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ),
    Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ ρ * J → (∀ l, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → Arithmetic2.artinGaloisDef M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) ∧
      ∀ Q ∈ Arithmetic2.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (u j, i))) ^ g j) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def IsSubmodulePrimeSumExistsPred : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)) (g : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)
  (h ℓ t w v : Fin d → WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι), g ∈ IsSubmoduleAbsLePred p _ K 1 c →
  (∀ i, h i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ ℓ i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ t i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ w i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧
    v i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * IsSubmoduleAbsLePred p _ K 1 k

def IsFinrankMatrixLogExistsPred4 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
    C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (y i) ≤ Y) → L + Y + C * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
      (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (t b) ≤ 2 * Real.log w ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (v b i) ≤ 2 * Real.log w

def MvpolyPolyCoeffStruct52 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ),
    Arithmetic2.V.EffectiveForm.Bounded2 g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
    (∀ j, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (c j) ≤ L) →
    (∀ a, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((specialize c f).coeff a) ≤ G g * L) ∧
    ∀ x : α → 𝓞 F, (∀ l, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x l) ≤ L) → Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_56 c x f) ≤ G g * L

def FinrankStruct148 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ Arithmetic2.artinGaloisDef m + G (finrank ℚ F) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F

def IsMvpolyPolyPrimeExistsPred60 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n →
    ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : MvpolyPolyAbsStruct12 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, WittSubspaceNs468 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : ArtinGaloisNs1088 p (MvpolyPolyAbsStruct12 α β μ × Fin d) K,
      (∀ Q ∈ Arithmetic2.null (ι := MvpolyPolyAbsStruct12 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
          (fun l => threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct12 α β μ × Fin d => n) K (l, q.2))
          (mvpolyPolyAbsDef_8 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) *
        x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def InfPlaceFinPlaceStruct8 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ J →
    (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (w f s i) ≤ ν) ∧
      (∀ f, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (y f) ≤ ν' ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 U ≤ N * J ∧ M ≠ 0 ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 M ≤ N * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infPlaceFinPlaceDef_2 β a b ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ U) + N * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F

def IsNatDegExistsPred10 : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ]
    (𝒜 : WittSubspaceNs526 γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → IsMvpolyPolyIdealEqPred g 𝒜 →
  ∃ den cof num, Arithmetic2.V.EffectiveForm.Bounded2 (G g) den ∧ Arithmetic2.V.EffectiveForm.Bounded2 (G g) cof ∧
    (∀ l, Arithmetic2.V.EffectiveForm.Bounded2 (G g) (num l)) ∧ CoreArithmeticNs3336 𝒜 A e den cof num

def IsWittPrimeNatDegLePred2 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
  CoreArithmeticNs3336 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → IsMvpolyPolyIdealEqPred g 𝒜 →
  Arithmetic2.V.EffectiveForm.Bounded2 g den → Arithmetic2.V.EffectiveForm.Bounded2 g cof →
  (∀ l, Arithmetic2.V.EffectiveForm.Bounded2 g (num l)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → WittSubspaceNs940.WittMvpolyPolyStruct12 (MatrixLinearNs370.AlgClosureLoc6 p) n σ)
      (R : Fin m → φ → WittSubspaceNs940.WittMvpolyPolyStruct12 (MatrixLinearNs370.AlgClosureLoc6 p) n ζ)
      (h : MvPolynomial σ (MatrixLinearNs370.AlgClosureLoc6 p)), h ≠ 0 → h.totalDegree ≤ e →
      IsPolynomialRingsExistsPred102 p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
      ∀ f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ 𝒜.IsMvpolyPolySumExistsPred8 p n c f (Q i) (R i f)) →
    ∀ (τ : WittSubspaceNs120 (σ ⊕ ν) φ ⊕ WittSubspaceStruct232 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g,
      IsAbelianHeightsExistsPred40 p _ n (specialize c' den) (fun l => specialize c' (num l)) WittSubspaceNs120.wittSubspaceDef_16
        (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def IsWittSubspaceEqPred1070 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → IsCardLePred108 G →
    IsMvpolyPolyFinrankExistsPred108 G'
def IsWittSubspaceEqPred1436 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → IsSubmodulePrimeSumExistsPred G'
def IsWittSubspaceEqPred1084 : Prop := WittSubspaceNs940.IsWittMvpolyPolyEqPred → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    IsSubmodulePrimeSumExistsPred G → IsMvpolyPolyPrimeExistsPred60 G'
def IsWittSubspaceEqPred634 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → MvpolyPolyCoeffStruct52 G'
def IsWittSubspaceEqPred292 : Prop := MatrixDetCardStruct → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
  FinrankStruct148 G' ∧ IsFinrankMatrixLogExistsPred4 G'
def IsWittSubspaceEqPred1568 : Prop := InfPlaceIdealNormIdealStruct20 → ∀ G G', Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 1 G G' →
    IsMvpolyPolyFinrankExistsPred108 G → IsMvpolyPolyPrimeExistsPred60 G → IsFinrankMatrixLogExistsPred4 G →
    MvpolyPolyCoeffStruct52 G → IsMvpolyPolyExistsPred218 G'
def IsWittSubspaceEqPred1280 : Prop := WittSubspaceNs940.IsWittMvpolyPolyEqPred → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    IsWittMvpolyPolyExistsPred24 G'
def IsWittSubspaceEqPred694 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → IsWittMvpolyPolyExistsPred24 G →
    MvpolyPolyCoeffStruct52 G → IsMvpolyPolyExistsPred218 G → IsMvpolyPolyFinrankExistsPred6 G'
def IsWittSubspaceEqPred792 : Prop := InfPlaceIdealNormIdealStruct20 → FinrankLogSumStruct2 → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    FinrankStruct148 G → InfPlaceFinPlaceStruct8 G'
def IsWittSubspaceEqPred162 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → IsNatDegExistsPred10 G'
def IsWittSubspaceEqPred200 : Prop := WittSubspaceNs940.IsWittMvpolyPolyEqPred → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    MvpolyPolyCoeffStruct52 G → IsWittPrimeNatDegLePred2 G'
def IsWittSubspaceEqPred1408 : Prop := FinrankLogSumStruct2 → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    IsMvpolyPolyFinrankExistsPred6 G → InfPlaceFinPlaceStruct8 G → IsNatDegExistsPred10 G → IsWittPrimeNatDegLePred2 G →
    MvpolyPolyCoeffStruct52 G → Arithmetic2.V.EffectiveForm.IsSumLePred28 G → Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.IsMvpolyPolyIdealExistsPred100 G' (· = 1)

end ExplicitBounds.WittSubspaceNs86
