import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
section aux_sym_4681
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
def aux_sym_1905 (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop :=
  ∀ O, aux_sym_10287 k O → ∀ π, AuxNs2909 O π → aux_sym_6738 D O m (g * π ^ (m - m ⌈/⌉ μ O)) (w O)
def derivationDef_50 (D : σ → Derivation k K K) (m : ℕ) (g : K) : Prop := aux_sym_1905 D (fun _ => m) m (fun _ => 1) g
def aux_sym_3305 (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) : Prop := ∀ n (x : Fin n → K), ∃ m > 0, ∃ g ≠ 0, ∀ a ∈ insert 1 (range x), aux_sym_1905 D μ m (fun _ => 1) (g * a) ∧ derivationDef_50 D m (g * a)
def matrixDetProdDef_2 (y : σ → K) (D : σ → K → K) {M n : ℕ} (x : Fin M → K) (m : ℕ) (s : Fin n → K) {b l : ℕ} (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → σ → K) (N : ℕ) : Prop :=
  insert 1 (range y) ⊆ range x ∧ (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (∀ j, X i * e i j ∈ range x) ∧ ∃ o, s o ≠ 0 ∧ (∀ j, X i * s j / s o ∈ range x) ∧
    s o = (∏ j, e i j) * ((Matrix.of fun a c => D a (h i c)).det / ∏ c, h i c) ^ m) ∧ aux_sym_251 k x ^ (l + 2 + N) ≤ aux_sym_251 k (X ^ (l + 2)) * aux_sym_251 k x ^ N
end aux_sym_4681
abbrev aux_sym_2916 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] := ∀ (I L : Type) [Field L] [Algebra Ω L], (I → R →ₐ[Ω] L) → ValuationSubring L → ℕ
section
variable (k : Type) {Ω R L κ τ I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] (μ : aux_sym_2916 Ω R) (t : τ → Ω) (y : κ → R)
def aux_sym_2916.aux_sym_62 : ValuationSubring R → ℕ := μ Unit R fun _ => .id Ω R
def algHomDef_37 [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, AuxStruct153 (k := k) (Z t y ι) D → aux_sym_1905 D (μ I L ι) m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
structure aux_sym_10109 [Algebra k Ω] (D : κ → Derivation Ω R R) : Prop where
  inv : ∀ (I I' L L' : Type) [Field L] [Algebra Ω L] [Field L'] [Algebra Ω L'] [Fintype I] (ι : I → R →ₐ[Ω] L) (e : I' ≃ I) (α : L ≃ₐ[Ω] L') O, AuxNs216 ι →
    μ I' L' (fun i => (α : L →ₐ[Ω] L').comp (ι (e i))) O = μ I L ι (O.comap (α : L →+* L'))
  fin : ∃ (n : ℕ) (x : Fin n → R), ∀ O, aux_sym_10287 Ω O → (∀ i, x i ∈ O) → μ.aux_sym_62 O = 1
  aux_sym_7269 : aux_sym_3305 D μ.aux_sym_62
  aux_sym_10605 : ∀ m > 0, ∀ n (g : Fin n → R), (∀ i, aux_sym_1905 D μ.aux_sym_62 m (fun _ => 1) (g i) ∧ derivationDef_50 D m (g i)) → ∃ (l : ℕ) (b : Fin l → Ω),
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, auxDef_3532 k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, algHomDef_37 k μ t y ι m c b (∏ i, ι i (g (J i)))
end
def auxDef_13530 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → aux_sym_2916 Ω R → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D μ, AuxNs15 k Ω → IsTranscendenceBasis k t → AuxStruct153 y D → AuxNs360 Ω R → aux_sym_10109 k μ t y D → p Ω R τ κ t y D μ
def submoduleDef_7 : Prop := auxDef_8161 fun k K _ _ _ _ _ _ _ D => ∀ μ m w, (∃ U : Submodule k K, ∀ g, g ∈ U ↔ aux_sym_1905 D μ m w g) ∧ (∀ g, AuxStruct77 D m w g → aux_sym_1905 D μ m w g) ∧
  ∀ g, aux_sym_1905 D μ m w g → (∀ m' w' g', aux_sym_1905 D μ m' w' g' → aux_sym_1905 D μ (m + m') (fun O => w O * w' O) (g * g')) ∧ (∀ w' μ', (∀ O, w O ≤ w' O ∧ (μ' O = 0 ∨ 0 < μ O ∧ μ O ≤ μ' O)) → aux_sym_1905 D μ' m w' g) ∧
    ∀ n (x : Fin n → K), (∀ O, aux_sym_10287 k O → (∀ i, x i ∈ O) → μ O = 1) → AuxStruct77 D m (fun O => w O * ht x O ^ m) g
def prodDef_39 : Prop := auxDef_8161 fun F K κ _ _ _ _ _ _ D => ∀ m > 0, ∀ s ≠ 0, derivationDef_50 D m s → ∀ O : ValuationSubring K, Over F O → ∃ (l : ℕ) (e : Fin l → K) (h : κ → K),
  (∀ j, e j ∈ O) ∧ (∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) ∧ s = (∏ j, e j) * (aux_sym_7980 D h / ∏ c, h c) ^ m
def mvpolyAevalProdDef_3 : Prop := auxDef_8161 fun F K κ _ _ _ _ _ y D => ∀ m > 0, ∀ n (s : Fin n → K), s ≠ 0 → (∀ i, derivationDef_50 D m (s i)) → auxDef_3098 F (range s) →
  ∃ (M b l N c : ℕ) (x : Fin M → K) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (θ : K), matrixDetProdDef_2 (k := F) y (D ·) x m s X e h N ∧ adjoin F (range x) = ⊤ ∧
    θ ≠ 0 ∧ 0 < c ∧ (∀ i, θ * x i ∈ aux_sym_251 F s ^ c) ∧ ∀ i, ∀ d ≠ (0 : K), ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X i ^ A * (∏ j, e i j) ^ B * (MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ aux_sym_251 F x ^ A
def auxDef_6503 : Prop := auxDef_959 fun Ω R _ _ _ => ∀ M (x : Fin M → R), ∀ θ ≠ (0 : R), 1 ∈ range x → adjoin Ω (range x) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → ∃ c : ℕ, ∃ d ≠ (0 : R), ∀ l : ℕ, ∃ K : ℕ → Submodule Ω R, AuxNs423 (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ span Ω {θ ^ l} * aux_sym_251 Ω x ^ c) ∧ θ ^ l * d ∈ K 0
def auxDef_10128 : Prop := auxDef_13530 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), auxDef_6619 Ω ψ ∧ (∀ i, aux_sym_1905 D μ.aux_sym_62 m (fun _ => 1) (ψ i)) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), auxDef_3532 aux_sym_7787 Ω R (Λ × Fin r) fun _ _ _ _ _ ι => algHomDef_37 aux_sym_7787 μ t y ι m c b (g • aux_sym_1028 ψ ι)
def sumProdDef_18 : Prop := auxDef_13530 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, aux_sym_1905 D μ.aux_sym_62 m (fun _ => 1) (ψ i)) ∧
  ∀ n, auxDef_3532 aux_sym_7787 Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, algHomDef_37 aux_sym_7787 μ t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
end aux_sym_9017
