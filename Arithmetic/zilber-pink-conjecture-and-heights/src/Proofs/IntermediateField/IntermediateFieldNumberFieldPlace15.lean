import Proofs.WittVector.WittMvpolyPoly18
import Proofs.WittVector.WittNumberFieldPlace6
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly63
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2
import Proofs.NumberField.NumberFieldPlaceMvpoly32
import Proofs.NumberField.NumberFieldFinrankLog15
import Proofs.General.Log6

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681
open MvPolynomial NumberField Module Height aux_sym_5167.V aux_sym_349
open aux_sym_4157 (ht)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.V.aux_sym_286 (aux_sym_371 wittMvpolyIdealDef_13)
open aux_sym_5167.V.AuxNs296 (AuxNs100 aux_sym_226 mvpolyIdealAevalDef_14 intermediateFieldMvpolyIdealDef_5 AuxNs4911)

def numberFieldFinrankLogDef_10 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := (1 + Real.log (finrank ℚ F)) ^ B + numberFieldFinrankLogDef_102 F

def numberFieldPlaceMvpolyDef_9 {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    numberFieldFinrankLogDef_10 B F ≤ ρ * J → AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → aux_sym_636 c t 𝒜.D ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝒜.W = 0 → (∀ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z (b w) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z (a v) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ numberFieldPlaceLogDef_2 (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b →
    mvpolyDef_257 e (r * J) fun l => t (.inl l)

def auxDef_239 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.AuxNs454 I → 𝒜.AuxNs664 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, numberFieldPlaceMvpolyDef_9 𝒜 I e δ C

def AuxNs6724 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ aux_sym_2211 u ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * aux_sym_7889 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def numberFieldPlaceFinrankDef_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ), (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * aux_sym_7889 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def AuxNs6374 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → aux_sym_371 Φ B s) (b' : FinitePlace F → aux_sym_371 Φ B s),
      (∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * aux_sym_7889 F) ∧
      (∀ w, (a' w).AuxNs331 l c W A ∧ ∀ i, w ((a' w).aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).AuxNs331 l c W A ∧ ∀ i, w ((b' w).aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      l * aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * (3 * (∑ f, logHeight₁ (v f)) / A + 3 * finrank ℚ F) ≤
        numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a' b'

def numberFieldPlaceMvpolyDef_7 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (aux_sym_371 Φ B s)) (l D p₀ : ℕ) (C' : ℝ), 𝒞.Finite → wittMvpolyIdealDef_13 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → aux_sym_371 Φ B s) (b : FinitePlace F → aux_sym_371 Φ B s),
      numberFieldFinrankLogDef_10 B' F ≤ ρ * J → AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 →
      (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).aux_sym_8097 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).aux_sym_8097 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b → mvpolyDef_257 e (r * J) t

def numberFieldMvpolyFinrankDef_56 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), numberFieldFinrankLogDef_10 B' F ≤ ρ * J →
      AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 → (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        mvpolyDef_257 e (r * J) t

def AuxNs207 : Prop := ∀ (X : AuxStruct16), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, aux_sym_7846 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → numberFieldFinrankLogDef_10 B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ aux_sym_5267 (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
        mvpolyDef_257 e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : aux_sym_4157.Pair} (𝒰 : AuxNs100 P)
def numberFieldDef_210 (ε ρ : ℝ) (B : ℕ) {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) : Prop :=
  numberFieldFinrankLogDef_10 B F ≤ ρ * aux_sym_226 P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b
def numberFieldMvpolyIdealDef_10 (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ) : Prop :=
  ∃ G : Finset P.K, ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (c : γ → F),
    (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * aux_sym_226 P z) → mvpolyIdealAevalDef_14 I h c (fun i => z.val (𝒰.gen i)) →
    ¬ numberFieldDef_210 𝒰 ε ρ B z
def mvpolyIdealDef_28 (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ),
    intermediateFieldMvpolyIdealDef_5 I h s → numberFieldMvpolyIdealDef_10 𝒰 ε I h
end Descent

def intermediateFieldNumberFieldRingHomDef_3 : Prop := ∀ (P : aux_sym_4157.Pair) (𝒰 : AuxNs100 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : AuxStruct16) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (z₀ : AuxStruct13 P.K F) (z : AuxStruct13 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * aux_sym_226 P z₀) → numberFieldDef_210 𝒰 ε ρ B z₀ →
          mvpolyDef_257 e (η * aux_sym_226 P z₀) fun i => z.val (X.T i)
def mvpolyIdealDef_18 : Prop := ∀ (P : aux_sym_4157.Pair) (𝒰 : AuxNs100 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  mvpolyIdealDef_28 𝒰 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ), I.IsPrime → AuxNs4911 I 𝒰.gen → h ∉ I → intermediateFieldMvpolyIdealDef_5 I h (s + 1) →
      ∃ h' ∉ I, numberFieldMvpolyIdealDef_10 𝒰 ε I h'
def auxDef_7640 : Prop := ∀ (P : aux_sym_4157.Pair) (𝒰 : AuxNs100 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, mvpolyIdealDef_28 𝒰 ε s
def numberFieldFinrankFinsetDef_17 : Prop := ∀ (P : aux_sym_4157.Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.aux_sym_10671 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (B' : ℕ), ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * auxDef_26 B' F

def numberFieldDef_42 : Prop := ∀ (F : Type) [Field F] [NumberField F], numberFieldFinrankLogDef_10 1 F = aux_sym_7889 F ∧
  ∀ B : ℕ, 1 ≤ numberFieldFinrankLogDef_10 B F ∧ auxDef_26 B F = B * numberFieldFinrankLogDef_10 B F ∧ ∀ B', B ≤ B' → numberFieldFinrankLogDef_10 B F ≤ numberFieldFinrankLogDef_10 B' F
def auxDef_10510 : Prop := aux_sym_280.AuxNs1301 → aux_sym_280.AuxNs122 → aux_sym_280.wittMvpolyPolyDef_3 → auxDef_239 (· = 1) →
  auxDef_239 fun _ => True
def AuxNs3038 : Prop := numberFieldPlaceProdDef_2 → AuxNs6724
def AuxNs2283 : Prop := numberFieldPlaceProdDef_3 → numberFieldPlaceFinrankDef_26
def auxDef_6749 : Prop := aux_sym_286.numberFieldPlaceSumDef → aux_sym_286.numberFieldPlaceIdealDef_9 → aux_sym_286.logDef_72 → AuxNs6724 → numberFieldPlaceFinrankDef_26 →
  AuxNs6374
def auxDef_5884 : Prop := numberFieldDef_42 → AuxNs272.wittMvpolyIdealDef_6 → aux_sym_286.AuxNs4618 → aux_sym_286.numberFieldPlaceSumDef →
  (auxDef_239 fun _ => True) → numberFieldPlaceMvpolyDef_7
def auxDef_4106 : Prop := numberFieldDef_42 → aux_sym_286.auxDef_9857 → numberFieldPlaceMvpolyDef_7 → aux_sym_286.auxDef_10285 → AuxNs6374 → numberFieldMvpolyFinrankDef_56
def auxDef_2343 : Prop := numberFieldDef_42 → AuxNs6735.auxDef_520 → numberFieldMvpolyFinrankDef_56 → AuxNs207
def auxDef_8693 : Prop := numberFieldDef_42 → AuxNs296.numberFieldDef_66 → AuxNs296.AuxNs3106 → AuxNs296.numberFieldFinrankSumDef_6 →
  AuxNs432 → AuxNs207 → intermediateFieldNumberFieldRingHomDef_3
def auxDef_5092 : Prop := numberFieldDef_42 → AuxNs296.intermediateFieldMvpolyFinsetDef_2 → AuxNs296.intermediateFieldMvpolyAevalDef_3 →
  AuxNs296.intermediateFieldDef_19 → AuxNs296.AuxNs5009 → intermediateFieldNumberFieldRingHomDef_3 → mvpolyIdealDef_18
def auxDef_3222 : Prop := numberFieldDef_42 → mvpolyIdealDef_18 → auxDef_7640
def auxDef_6667 : Prop := numberFieldDef_42 → AuxNs296.numberFieldDef_66 → AuxNs296.AuxNs3106 → AuxNs296.numberFieldSumDef_6 → auxDef_7640 →
  numberFieldFinrankFinsetDef_17
def auxDef_4110 : Prop := numberFieldFinrankLogDef_28 → AuxNs6103.AuxNs1857 → AuxNs6103.numberFieldPlaceFinsetDef_6 → AuxNs6103.AuxNs5265 →
  AuxNs6103.numberFieldFinrankAevalDef_3 → numberFieldFinrankFinsetDef_17 → logDef_151
def AuxNs690 : Prop := numberFieldLogDef_19 → logDef_151 → auxDef_14136

end aux_sym_5167.aux_sym_10058.aux_sym_5681
