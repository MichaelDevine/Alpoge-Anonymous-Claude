import Proofs.General.AuxLemmas250
import Proofs.WittVector.WittIntermediateFieldNumberField6
import Proofs.NumberField.NumberFieldPlaceMvpoly32
import Proofs.NumberField.NumberFieldPlaceMvpoly35

noncomputable section
namespace aux_sym_5167.aux_sym_311
open aux_sym_4249 MvPolynomial NumberField Height Module aux_sym_4157 V V.aux_sym_286
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

def numberFieldPlaceFinrankDef_21 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤ C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def AuxNs5274 : Prop := AuxNs33 → numberFieldPlaceIdealDef_9 → numberFieldPlaceFinrankDef_21

def numberFieldPlaceFinrankDef_35 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B)
  (l D c W A : ℕ), 0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B), finrank ℚ F = d → (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → aux_sym_371 Φ B s) (b' : FinitePlace F → aux_sym_371 Φ B s),
      (∀ j, ht (u j : F) ≤ C * (1 + ∑ f, logHeight₁ (v f) + Real.log |(discr F : ℝ)|)) ∧
      (∀ w, (a' w).AuxNs331 l c W A ∧ ∀ i, w ((a' w).aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).AuxNs331 l c W A ∧ ∀ i, w ((b' w).aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      l * aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + 1) ≤
        numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a' b'
def auxDef_4617 : Prop :=
  numberFieldPlaceSumDef → numberFieldPlaceIdealDef_9 → numberFieldPlaceFinrankDef_21 → logDef_72 → numberFieldLogDef_4 → numberFieldPlaceFinrankDef_35

def numberFieldPlaceMvpolyDef_41 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e M : ℕ,
    ∀ (𝒞 : Set (aux_sym_371 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → wittMvpolyIdealDef_13 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → aux_sym_371 Φ B s) (b : FinitePlace F → aux_sym_371 Φ B s),
          1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C' * J → AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 →
          (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).aux_sym_8097 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).aux_sym_8097 𝓜 v u i) ≤ 1) →
          d * J + M * Real.log |(discr F : ℝ)| ≤ numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b →
          mvpolyDef_257 e (r * J) t
def auxDef_12722 : Prop :=
  AuxNs272.wittMvpolyIdealDef_6 → AuxNs4618 → numberFieldPlaceSumDef → (numberFieldMvpolyIdealDef_7 fun _ _ _ => True) → numberFieldPlaceMvpolyDef_41

def numberFieldMvpolyFinrankDef_44 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ, ∀ d : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 ≤ ρ * J →
          AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 → (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b → mvpolyDef_257 e (r * J) t
def auxDef_6015 : Prop :=
  auxDef_9857 → numberFieldPlaceMvpolyDef_41 → auxDef_10285 → numberFieldPlaceFinrankDef_35 → AuxNs296.numberFieldSumDef_6 → numberFieldMvpolyFinrankDef_44

def numberFieldFinrankLogDef_74 : Prop := ∀ (X : AuxStruct16), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, aux_sym_7846 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ,
      ∀ d : ℕ, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : AuxStruct13 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            aux_sym_5267 (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          mvpolyDef_257 e (c * J) fun i => z.val (X.T i)
def auxDef_2610 : Prop := AuxNs6735.auxDef_520 → numberFieldMvpolyFinrankDef_44 → numberFieldFinrankLogDef_74

def numberFieldFinrankLogDef_43 : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.aux_sym_10671 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (M : ℕ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : AuxStruct13 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + M * Real.log |(discr F : ℝ)| + C
def auxDef_6174 : Prop := auxDef_12438 → AuxNs432 → numberFieldFinrankLogDef_74 → numberFieldFinrankLogDef_43

def auxDef_10207 : Prop := numberFieldFinrankLogDef_43 → auxDef_9510
def auxDef_7405 : Prop := AuxNs409.numberFieldPlaceFinrankDef_67 → numberFieldFinrankLogDef_43 →
  ∃ (e B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), AuxNs409.numberFieldMvpolyMatrixDef_3 True Set.univ e (fun n _ => B n) C

end aux_sym_5167.aux_sym_311
