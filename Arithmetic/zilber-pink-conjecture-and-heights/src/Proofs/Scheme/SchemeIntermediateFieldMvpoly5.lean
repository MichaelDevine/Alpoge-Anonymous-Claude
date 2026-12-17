import Proofs.IntermediateField.IntermediateFieldMatrixComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.Convex.ConvexMvpolyMatrixDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6332
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial Filter Topology Metric
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_3620 (AuxNs6792 AuxNs781)

def aux_sym_10149 {B μ : Type} (X : Set B) (p : B → μ → ℂ) : Set (μ → ℂ) := {x | ∃ y ∈ X, ∃ s : ℂ, s ≠ 0 ∧ x = s • p y}
def AuxNs283 {κ μ : Type} (a : μ → MvPolynomial κ ℂ) (x : κ → ℂ) : μ → ℂ := fun m => eval x (a m)
section
variable {B κ μ : Type} (X : Set B) (θ : B → κ → ℂ)
def AuxNs262 (p : B → μ → ℂ) : Prop := ∀ x ∈ X, p x ≠ 0 ∧ ∃ (t : κ) (e : ℕ) (P : κ → MvPolynomial μ ℂ), (∀ i, (P i).IsHomogeneous e) ∧
  eval (p x) (P t) ≠ 0 ∧ ∀ y ∈ X, (∀ i, θ y i * eval (p y) (P t) = θ y t * eval (p y) (P i)) ∧ (eval (p y) (P t) ≠ 0 → θ y t ≠ 0)
def aux_sym_2032 (K : Set ℂ) (w ω : ℕ) (W : Set B) : Prop := ∀ c : Fin (w + 2) → κ, ∃ Q, Q ≠ 0 ∧ AuxNs781 K ω Q ∧ ∀ y ∈ W, eval (θ y ∘ c) Q = 0
end
structure aux_sym_8606 {κ μ : Type} [Fintype κ] (Y : Set (κ → ℂ)) (Y' : Set (μ → ℂ)) (k : ℕ) (a : μ → MvPolynomial κ ℂ) : Prop where
  hom : ∀ m, (a m).IsHomogeneous k
  im : AuxNs283 a '' Y = Y'
  inj : ∀ x ∈ Y, ∀ x' ∈ Y, aux_sym_5591 (AuxNs283 a x) (AuxNs283 a x') → aux_sym_5591 x x'
  aux_sym_8220 : ∀ x ∈ Y, ∀ w : κ → ℂ, (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * w i = 0) →
    (∀ m, ∑ i, eval x (pderiv i (a m)) * w i = 0) → w = 0
section
variable {N : ℕ} {μ : Type} [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ)
def complex_aux_2 : Prop := ∀ v ∈ Ω, ∀ q₀, aux_sym_5591 (p v) q₀ → ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧
  (∀ᶠ q in 𝓝 q₀, q ∈ aux_sym_10149 Ω p → aux_sym_5591 (p (Ψ q)) q) ∧ ∀ᶠ z in 𝓝 (v, q₀), aux_sym_5591 (p z.1) z.2 → Ψ z.2 = z.1
def complexDef_2 : Prop := ∀ v ∈ Ω, ∀ v' ∈ Ω, aux_sym_5591 (p v) (p v') → ∃ g, AnalyticOnNhd ℂ g Ω ∧ g v = v' ∧ ∀ w ∈ Ω, g w ∈ Ω ∧ aux_sym_5591 (p w) (p (g w))
def complexDerivDistDef_19 : Prop := ∀ u : ℂ → μ → ℂ, DifferentiableOn ℂ u (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, u t ∈ aux_sym_10149 Ω p) → ∀ v ∈ Ω,
  aux_sym_5591 (p v) (u 0) → ∃ y : ℂ → Fin N → ℂ, y 0 = v ∧ DifferentiableOn ℂ y (ball 0 1) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ Ω ∧ aux_sym_5591 (p (y t)) (u t)
end
def auxDef_8165 (P : ∀ (D : AuxStruct54) (_ : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ], (aux_sym_3583 D.n ℝ → κ → ℂ) → ℕ → (μ → MvPolynomial κ ℂ) → Prop) : Prop :=
  auxDef_13075 fun D M κ _ θ => ∀ (μ : Type) [Fintype μ] k (a₀ : μ → MvPolynomial κ ℂ), 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
    AuxNs262 D.X θ (fun y => AuxNs283 a₀ (θ y)) → P D M κ μ θ k a₀

def complexDef_657 : Prop := auxDef_13075 fun D _ _ _ θ => ∀ c : aux_sym_298.AuxStruct68 D, AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω ∧ complex_aux_2 c.Ω (fun v => θ (c.pt v)) ∧
  complexDef_2 c.Ω fun v => θ (c.pt v)
def mvpolyComplexDef_14 : Prop := ∀ N (κ μ : Type) [Fintype κ] [Fintype μ] (Ω : Set (Fin N → ℂ)) (θ : (Fin N → ℂ) → κ → ℂ) k
  (a₀ : μ → MvPolynomial κ ℂ), IsOpen Ω → AnalyticOnNhd ℂ θ Ω → complex_aux_2 Ω θ → 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
  AuxNs262 Ω θ (fun v => AuxNs283 a₀ (θ v)) → aux_sym_8606 (aux_sym_10149 Ω θ) (aux_sym_10149 Ω fun v => AuxNs283 a₀ (θ v)) k a₀ ∧
    ∀ a, aux_sym_8606 (aux_sym_10149 Ω θ) (aux_sym_10149 Ω fun v => AuxNs283 a₀ (θ v)) k a → complex_aux_2 Ω fun v => AuxNs283 a (θ v)
def auxDef_9343 : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ), IsOpen Ω → complex_aux_2 Ω p → complexDef_2 Ω p → complexDerivDistDef_19 Ω p
def auxDef_12274 : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (f : ℂ × (Fin N → ℂ) → μ → ℂ), IsOpen Ω → Bornology.IsBounded Ω →
  DifferentiableOn ℂ f (ball 0 1 ×ˢ Ω) → complexDerivDistDef_19 Ω (fun v => f (0, v)) →
  (∀ v ∈ Ω, f (0, v) ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, f (t, v) ∈ aux_sym_10149 Ω fun v => f (0, v)) →
    ∀ v ∈ Ω, ∃ c : ℂ, deriv (fun t => f (t, v)) 0 = c • f (0, v)
def auxDef_7544 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) b (P Q : MvPolynomial σ ℂ), aux_sym_7604 R S → S b →
  (∀ m, IsAlgebraic ℚ (P.coeff m) ∧ IsAlgebraic ℚ (Q.coeff m)) → Transcendental ℚ (eval b P / eval b Q) →
  ∃ c : ℂ → σ → ℂ, c 0 = b ∧ DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def auxDef_2806 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P : MvPolynomial σ ℂ), aux_sym_6058 R → Fintype.card σ ≤ R → aux_sym_7604 R S →
  P.totalDegree ≤ R → (∀ x, S x → auxDef_6426 ℂ (A 9 R) x → eval x P = 0) → ∀ x, S x → eval x P = 0
def auxDef_13383 : Prop := auxDef_8165 fun D _ κ μ _ _ θ k a₀ => ∀ R, aux_sym_6058 R → Fintype.card κ ≤ R → Fintype.card μ ≤ R → k ≤ R →
  aux_sym_7604 R (· ∈ aux_sym_10149 D.X θ) → aux_sym_7604 R (· ∈ aux_sym_10149 D.X fun y => AuxNs283 a₀ (θ y)) → ∃ a : μ → MvPolynomial κ ℂ,
    (∀ m, (a m).IsHomogeneous k ∧ AuxNs30 (A 90 R) (a m)) ∧ ∀ y ∈ D.X, aux_sym_5591 (AuxNs283 a₀ (θ y)) (AuxNs283 a (θ y))
structure AuxStruct68 (D : AuxStruct54) {κ : Type} {r : ℕ} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ) (Θ : aux_sym_3583 D.n ℝ → Fin r → ℂ) (k l : ℕ)
    (a : Fin r × Fin r → MvPolynomial κ ℂ) : Prop where
  cone : ∀ y ∈ D.X, aux_decl_194 D.L D.y₀ θ' {y} = aux_sym_10149 {y} Θ
  hom : 0 < k ∧ ∀ m, (a m).IsHomogeneous k
  par : ∀ y ∈ D.X, aux_sym_5591 (fun m : Fin r × Fin r => Θ y m.1 * Θ y m.2 ^ l) (AuxNs283 a (θ y))
  inv : AuxNs262 D.X θ Θ
def auxDef_10987 : Prop := ∀ (D : AuxStruct54) M k₀ n (θ : aux_sym_3583 D.n ℝ → Fin n → ℂ) r θ' R ζ, 0 < M → 3 ∣ M → aux_sym_2962.AuxStruct50 M k₀ θ → aux_sym_6058 R → k₀ ≤ R →
  AuxNs400 D.L D.y₀ (r := r) θ' M R ζ → ∃ Θ k a, k ≤ R ∧ AuxStruct68 D θ θ' Θ k (k₀ - 1) a ∧ AuxNs262 D.X θ (fun y => AuxNs283 a (θ y)) ∧
    aux_sym_7604 (A 9 R) (· ∈ aux_sym_10149 D.X fun y => AuxNs283 a (θ y))
def mvpolyComplexEvalDef_25 : Prop := ∀ (B κ ν : Type) [Fintype κ] [Fintype ν] (θ : B → κ → ℂ) (K K' : IntermediateField ℚ ℂ) (w ω k b : ℕ) (W : Set B)
  (g : ν → Fin (w + 2) → MvPolynomial κ ℂ), K ≤ K' → K.relrank K' ≤ b → Fintype.card κ ≤ b → Fintype.card ν ≤ b → w ≤ b → k ≤ b →
  16 ≤ b → aux_sym_2032 θ K' w ω W → (∀ j i, (g j i).IsHomogeneous k ∧ ∀ m, (g j i).coeff m ∈ K') →
    ∃ P, P ≠ 0 ∧ AuxNs781 K (aux_sym_8248 2 b * (ω + 1) ^ b) P ∧ ∀ y ∈ W, ∀ j, eval (AuxNs283 (g j) (θ y)) P = 0
def auxDef_10271 : Prop := ∀ (D : AuxStruct54) (κ : Type) [Fintype κ] r θ θ' Θ k l a, AuxStruct68 D (κ := κ) (r := r) θ θ' Θ k l a → ∀ Y w ω,
  aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) Y → aux_sym_2032 Θ Set.univ w ω Y → ∃ ω', aux_sym_2032 θ Set.univ w ω' Y
def complexDef_33 (D : AuxStruct54) (M : ℕ) {κ : Type} [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ Γ, D.aux_sym_5807 M ≤ Γ → Γ ≤ D.aux_sym_5807 1 → ∀ V, aux_sym_223 D.L D.y₀ Γ V → (∃ δ, AuxNs6792 D.X θ Set.univ δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → AuxNs317 d K → ζ ∈ K → AuxNs6792 D.X θ K δ V →
    {W | auxDef_1201 D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | auxDef_1201 D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, auxDef_1201 D.L D.y₀ Γ V W →
        (∃ w ≤ Fintype.card κ, W ⊆ D.X ∧ aux_sym_2032 θ K w ω W ∧ ∀ Z, W ⊆ Z →
          (∀ Y ⊆ Z, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) Y → ∃ ω', aux_sym_2032 θ Set.univ w ω' Y) → AuxNs5 D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | AuxNs5216 D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ submoduleDef_86 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def schemeCardDef : Prop := auxDef_13075 fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → aux_sym_9078.F.Spec D.X θ (F.auxDef_13998 D M) (F.auxDef_12380 D M) (F.auxDef_10227 D M) ζ →
  F.AuxStruct249 D M θ b C → F.auxDef_4024 D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    complexDef_33 D M θ ζ (fun δ e => (aux_sym_8248 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def auxDef_12483 : Prop := ∀ (D : AuxStruct54) M (κ : Type) [Fintype κ] r θ θ' Θ k l a (ζ ζ' : ℂ) b C C' aux_sym_6518, AuxStruct68 D (κ := κ) (r := r) θ θ' Θ k l a →
  16 ≤ b → Fintype.card κ ≤ b → r ≤ b → k ≤ b → aux_sym_1701 b ζ → IsAlgebraic ℚ ζ' → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ζ}) →
  complexDef_33 D M θ ζ C aux_sym_6518 → (∀ δ e, aux_sym_8248 3 b * (C (k * δ) (b * e) + C (k * δ) 1 + 1) ^ b ≤ C' δ e) → AuxNs203 D.L D.y₀ θ' M ζ' C' aux_sym_6518
def complexDef_276 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ J' ∈ aux_sym_94 L J, ∀ M R r (θ : Fin r → aux_sym_2504 L J → ℂ) ζ, AuxNs400 L J θ M R ζ →
  ∃ θ' : Fin r → aux_sym_2504 L J' → ℂ, AuxNs400 L J' θ' M R ζ ∧ ∀ c k, AuxNs203 L J' θ' M ζ c k → AuxNs203 L J θ M ζ c k
def auxDef_6280 : Prop := F.schemeIntermediateFieldDef → K.auxDef_9620 → K.auxDef_12621 → schemeCardDef → complexDef_276 → auxDef_10987 → auxDef_13383 → auxDef_12483 → ∀ F, AuxStruct123 F → AuxNs108

end aux_sym_4729.AuxNs6332
