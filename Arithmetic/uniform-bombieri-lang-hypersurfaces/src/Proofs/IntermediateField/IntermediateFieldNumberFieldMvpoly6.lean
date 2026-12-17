import Proofs.NumberField.NumberFieldMvpolyFinrankDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix14
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004
open MvPolynomial Module AuxNs
noncomputable section

abbrev auxDef_270 (K : Type) (N : ℕ) : Type := Fin (N + 1) → K
abbrev AuxNs223 (K : Type) [Field K] (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) K

structure aux_sym_328 (K : Type) [Field K] (N e : ℕ) where
  F : Fin (N + 1) → AuxNs223 K N
  hom : ∀ i, (F i).IsHomogeneous e
  aux_sym_5360 : ∀ x : auxDef_270 (AlgebraicClosure K) N, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N e : ℕ}
def aux_sym_328.aux_sym_47 (f : aux_sym_328 K N e) (x : auxDef_270 K N) : auxDef_270 K N := fun i => eval x (f.F i)
def AuxNs1847.aux_decl_92 {δ : ℕ} (f : AuxNs1847 K δ) : aux_sym_328 K 2 δ := ⟨f.F, f.hom, f.aux_sym_5360⟩
def aux_sym_328.AuxNs8 (f : aux_sym_328 K N e) (X Y : Set (auxDef_270 K N)) : Prop := ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • f.aux_sym_47 x ∈ Y
def aux_sym_10349 (k : ℕ) (X : Set (auxDef_270 K N)) (p : auxDef_270 K N → Prop) : Prop :=
  ∃ (G : AuxNs223 K N) (m : ℕ), G ≠ 0 ∧ G.IsHomogeneous m ∧ m ≤ k ∧ ∀ x ∈ X, eval x G ≠ 0 → p x
def AuxStruct27 (k : ℕ) (X : Set (auxDef_270 K N)) : Prop := ¬ aux_sym_10349 k X fun _ => False
def ht [NumberField K] (x : auxDef_270 K N) : ℝ := Height.logHeight x / finrank ℚ K
def AuxNs1402 [NumberField K] (U : ℝ) (X : Set (auxDef_270 K N)) : Prop := ∀ x ∈ X, x ≠ 0 ∧ ht x ≤ U
def auxDef_6619 (k : ℕ) (γ : Fin (N + 1) → AuxNs223 K N) : Prop := ∃ (m m' : ℕ) (γ' : Fin (N + 1) → AuxNs223 K N) (M : AuxNs223 K N), m ≤ k ∧
  (∀ i, (γ i).IsHomogeneous m) ∧ (∀ i, (γ' i).IsHomogeneous m') ∧ M ≠ 0 ∧ ∀ i, bind₁ γ (γ' i) = M * X i
def aux_sym_9993 (γ : Fin (N + 1) → AuxNs223 K N) : Prop :=
  ∃ (A : GL (Fin (N + 1)) K) (h : AuxNs223 K N), ∀ i, γ i = h * ∑ j, C (A.1 i j) * X j
def numberFieldLogDef_14 (K : Type) [Field K] [NumberField K] : ℝ := Real.log |(NumberField.discr K : ℝ)|

def auxDef_6554 : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : aux_sym_328 K N s) (X Y : Set (auxDef_270 K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y → ¬ AuxStruct27 (c * s ^ c) X
def auxDef_5558 (N : ℕ) : Prop := ∃ L k c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, aux_sym_328 K N (e j)) (X : ℕ → Set (auxDef_270 K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).AuxNs8 (X j) (X (j + 1))) → (∀ j ≤ L, AuxNs1402 U (X j)) →
  ∃ aux_sym_4578 : (K →+* aux_sym_7787) → (K →+* aux_sym_7787) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', aux_sym_4578 σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      numberFieldLogDef_14 K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', aux_sym_4578 σ σ' → ∃ γ : Fin (N + 1) → AuxNs223 aux_sym_7787 N, auxDef_6619 (W ^ k) γ ∧
      aux_sym_10349 (W ^ k) (X 0) fun x => ∃ a : aux_sym_7787, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def auxDef_12429 : Prop := ∀ (k : ℕ) (γ : Fin 2 → AuxNs223 aux_sym_7787 1), auxDef_6619 k γ → aux_sym_9993 γ
def aux_sym_556 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K δ),
  ¬ AuxStruct27 (c * finrank ℚ K ^ κ) {x : auxDef_270 K 2 | x ≠ 0 ∧ f.AuxStruct28 x} ∨ ∀ (σ σ' : K →+* aux_sym_7787) (k : ℕ) (γ : Fin 3 → AuxNs223 aux_sym_7787 2), auxDef_6619 k γ →
    (∀ i j, bind₁ (fun l => map σ (f.F l)) (γ i) * bind₁ γ (map σ' (f.F j)) =
      bind₁ (fun l => map σ (f.F l)) (γ j) * bind₁ γ (map σ' (f.F i))) → aux_sym_9993 γ
def auxDef_10264 : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : aux_sym_328 K 2 s)
  (X Y : Set (auxDef_270 K 2)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + numberFieldLogDef_14 K) ≤ U → Φ.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y →
    ∃ u : GL (Fin 3) K, aux_sym_10349 b X fun x => ht (u.1.mulVec x) ≤ η * U
structure AuxNs423 (K : Type) [Field K] (q n T : ℕ) where
  e : ℕ → ℕ
  ψ : ∀ ν, aux_sym_328 K 1 (e ν)
  Y : ℕ → Set (auxDef_270 K 1)
  deg : ∀ ν < T, 2 ≤ e ν ∧ e ν ≤ q
  maps : ∀ ν < T, (ψ ν).AuxNs8 (Y ν) (Y (ν + 1))
  gen : ∀ ν ≤ T, AuxStruct27 n (Y ν)
def numberFieldMatrixFinrankDef_3 : Prop := ∀ q, ∃ (lam : ℝ) (c : ℕ), 1 < lam ∧ ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : AuxNs423 K q (c * finrank ℚ K ^ c) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, AuxNs1402 H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ c * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def numberFieldFinsetCardDef_13 : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ AuxStruct27 D {x : auxDef_270 K 2 | x ≠ 0 ∧ f.AuxStruct28 x} → (∀ P ∈ S, f.AuxStruct325 P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : AuxNs423 K q n T, ∀ ν ≤ T, AuxNs1402 H₀ (C.Y ν)

def auxDef_10538 : Prop := auxDef_6554 → auxDef_5558 2 → aux_sym_556 → auxDef_10264 → aux_decl_852
def auxDef_1749 : Prop := aux_decl_852 → numberFieldFinsetCardDef_13 → numberFieldMatrixFinrankDef_3 → numberFieldFinrankFinsetDef

end
end aux_sym_10004
