module

public import Proofs.CoreArithmetic.CoreArithmeticNs214CoreArithmeticNs1976Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {X IsValIffPred14 : Type} [Fintype X] [Fintype IsValIffPred14]

def CombinatoricsGraphNs734 {D : Type} [Fintype D] (𝒜 : CoreArithmeticNs3622) (c nR N : ℕ) (en : D → Bool → IsValIffPred14 → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → IsValIffPred14 → (R → F) → ℕ) (convexMeasureDef_462 : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494), card R ≤ nR ∧
    CoreArithmeticLawsNs 𝒜.P 𝒜.k 𝒜.f convexMeasureDef_462 V ∧
    AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V (fun ω (a : X → Λ → 𝒜.W) => propIndicator (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, CoreArithmeticNs1426 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
def MatrixLinearNs1270 (𝒜 : CoreArithmeticNs3622) (c : ℕ) (D : Type) [Fintype D] (nR N K coreArithmeticDef_1150 s : ℕ) (prop_fld_2348 Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ prop_fld_2348 ∧ IsCoreArithmeticExistsPred16 coreArithmeticDef_1150 s π ∧ CombinatoricsGraphNs734 𝒜 c nR N (combinatorics_graph_eq_lem_5482 π) K Ψ ∧ card X * card D * Ψ ≤ Φ

def combinatoricsGraphDef_466 (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
def combinatoricsGraphDef_248 (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
abbrev IsAnalyticCompactExpExistsPred (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (combinatoricsGraphDef_248 row s) → W) → ConvexMeasureNs1494
def IsSumProdExistsPred8 {W : Type} [Fintype W] (D j : ℕ) (p : TensorLiouvilleNs32) (A : IsAnalyticCompactExpExistsPred W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → ConvexMeasureNs1494,
    (∀ x, CoreArithmeticNs1322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (combinatoricsGraphDef_466 row side p.1) p.2) θ)
def MatrixLinearNs1970 (𝓕 : CoreArithmeticNs1976) (p : TensorLiouvilleNs32) (j : ℕ) : Prop :=
  ∃ A : IsAnalyticCompactExpExistsPred 𝓕.W, IsSumProdExistsPred8 𝓕.D j p A ∧ ∀ row s side, 𝓕.ArtinGaloisNs1958 (j + 1) _ (A row s side)

def combinatoricsGraphDef_360 (h β ld : ℕ) (s : tensorLiouvilleDef_140) : ℕ := s.elim (ld + 1) fun _ => 2 * β * h
abbrev IsLogSumNeZeroPred6 (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : tensorLiouvilleDef_140, H → (Bool × Fin β ⊕ (Bool × G) × Fin (combinatoricsGraphDef_360 (card H) β ld s) → W) → ConvexMeasureNs1494
def IsCombinatoricsGraphPropPred24 {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : TensorLiouvilleNs32) (fl : G → Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : IsLogSumNeZeroPred6 W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, CoreArithmeticNs1322 D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ : H × G → Fin (combinatoricsGraphDef_360 (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
def IsCombinatoricsGraphPropPred20 (𝓕 : CoreArithmeticNs1976) (p : TensorLiouvilleNs32) (j : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : IsLogSumNeZeroPred6 𝓕.W H G β ld, IsCombinatoricsGraphPropPred24 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.ArtinGaloisNs1958 (j + 1) _ (A s v)
def combinatoricsGraphDef_280 {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def ConvexMeasureGenNs {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ → Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, absDef (a · = u) ^ 2 + ∑ u, absDef (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : CoreArithmeticNs2594) (Λ : Type) (cl h_mem_hyp_4370 : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → ConvexMeasureNs1494,
      CoreArithmeticNs3162 (c * (card J + 1)) (combinatoricsGraphDef_280 f₁) n g ∧ ∀ x : H → Λ → 𝓦.W, propIndicator (∀ j, x (a j) (cl j) = x (b j) (h_mem_hyp_4370 j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, propIndicator (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
def CoreArithmeticNs848 : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (BitHypercube k), ConvexMeasureGenNs f₁ d β ld lam

def CoreArithmeticNs3622.MatrixLinearNs104 (𝒜 : CoreArithmeticNs3622) (hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def CombinatoricsGraphNs820 (hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : CoreArithmeticNs3622) nR N K coreArithmeticDef_1150 s (B : ℕ) (prop_fld_2348 Φ : ℝ), 𝒜.ConvexMeasureSitesNs2 → 𝒜.MatrixLinearNs104 hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * coreArithmeticDef_1150 < 2 ^ s → prop_fld_2348 ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.matrix_linear_le_lem_4 c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ prop_fld_2348 → MatrixLinearNs1270 𝒜 c D nR N K coreArithmeticDef_1150 (s + f) prop_fld_2348 Φ →
    MatrixLinearNs1270 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * coreArithmeticDef_1150) s (w * prop_fld_2348) (l * Φ + c' * prop_fld_2348 ^ 2)
def ConvexMeasureNs1308 (hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : CoreArithmeticNs3622) (nR N K coreArithmeticDef_1150 s B : ℕ), 𝒜.ConvexMeasureSitesNs2 → 𝒜.MatrixLinearNs104 hyp → 𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * coreArithmeticDef_1150 < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → MatrixLinearNs1270 𝒜 0 D nR N K coreArithmeticDef_1150 (s + f * I) B (B ^ 2) →
    ∃ Γ : CoreArithmeticNs104 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      MatrixLinearNs1270 { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * coreArithmeticDef_1150) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
def IsCombinatoricsGraphExistsPred2 : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (BitHypercube k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    ConvexMeasureNs1308 (fun 𝓕 p j => MatrixLinearNs1970 𝓕 p j ∧ IsCombinatoricsGraphPropPred20 𝓕 p j fl β ld) D c f e

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
