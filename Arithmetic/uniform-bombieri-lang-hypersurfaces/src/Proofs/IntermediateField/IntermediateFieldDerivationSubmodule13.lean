import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44

set_option autoImplicit false
noncomputable section
namespace AuxNs2028
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set aux_sym_9017 Classical Pointwise
open AuxNs5946 (aux_sym_7787)
section aux_sym_4681
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def aux_sym_6166 (T : Finset R) : Prop := ∃ a ∈ T, a ≠ 0
def aux_sym_10539 (O : ValuationSubring R) (T : Finset R) : O.ValueGroup := T.sup O.valuation
variable (Ω) in
structure SubmoduleCardStruct (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) (U : Submodule Ω R) : Prop where
  mem : insert 1 (range y) ⊆ range x
  ne : θ ≠ 0
  cert : span Ω {θ} * aux_sym_251 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ aux_sym_9497 Ω D x ^ e * U * aux_sym_251 Ω x ^ N
def aux_sym_3305 (D : κ → Derivation Ω R R) (T : Finset R) (e : ℕ) : Prop := 0 < e ∧ aux_sym_6166 T ∧ ∃ θ ≠ 0, ∃ S : Finset R, 1 ∈ S ∧ adjoin Ω (S : Set R) = ⊤ ∧ ∀ a ∈ S, AuxStruct77 D e (aux_sym_10539 · T) (θ * a)
def aux_sym_3981 [Algebra k L] (D : τ → Derivation k L L) (s : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) (q : ValuationSubring L → Prop) (g : L) : Prop :=
  ∀ O, aux_sym_10287 k O → (∀ β, w O < O.valuation β ^ s → aux_sym_6738 D O 1 g (O.valuation β)) ∧ (q O → aux_sym_6738 D O 1 g 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (t : τ → Ω) (y : κ → R) (j : I → R →ₐ[Ω] L)
variable (k) in
def aux_sym_5668 (m : ℕ) (b : Finset Ω) (T : Finset R) (g : L) : Prop :=
  ∀ D, AuxStruct153 (k := k) (Z t y j) D → AuxStruct77 D m (fun O => aux_sym_10539 O (b.image (algebraMap Ω L)) * ∏ i, aux_sym_10539 O (T.image (j i))) g
variable (k) in
def aux_sym_3717 (s : ℕ) (b₀ : Finset Ω) (w a b : Finset R) (g : L) : Prop := ∀ D, AuxStruct153 (k := k) (Z t y j) D →
  aux_sym_3981 D s (fun O => ht (algebraMap Ω L ∘ t) O ^ (Fintype.card τ * s) * ∏ i, aux_sym_10539 O (w.image (j i)))
    (fun O => (∀ c ∈ b₀, algebraMap Ω L c ∈ O) ∧ ∀ i, aux_sym_10539 O (b.image (j i)) ≤ aux_sym_10539 O (a.image (j i))) g
variable (Ω) in
structure aux_sym_7418 (D : κ → Derivation Ω R R) (s : ℕ) (w a b : Finset R) (V : Submodule Ω R) : Prop where
  top : adjoin Ω (range y) = ⊤
  pos : 0 < s
  gen : adjoin Ω {c | ∃ g ∈ w, ∃ g' ∈ w, c = g / g'} = ⊤
  aux_sym_7269 : ∃ ρ ≠ 0, ∀ O, Over Ω O → O.valuation ρ * ht y O ^ ((Fintype.card κ + 3) * s) ≤ aux_sym_10539 O w
  off : ∃ ρ ≠ 0, ∀ O, Over Ω O → aux_sym_10539 O b ≤ aux_sym_10539 O a → aux_sym_10539 O w ≤ 1 ∧ O.valuation ρ * ht y O ≤ 1
  fg : V.FG
  mem : ∀ g, aux_sym_3981 D s (aux_sym_10539 · w) (fun O => aux_sym_10539 O b ≤ aux_sym_10539 O a) g → g ∈ V
end aux_sym_4681
def auxDef_11751 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, AuxNs15 k Ω → IsTranscendenceBasis k t → AuxStruct153 y D → AuxNs360 Ω R → p Ω R τ κ t y D

def auxDef_4921 : Prop := auxDef_8161 fun k _ _ _ _ _ _ _ _ D => ∀ m w g, aux_sym_6166 w → AuxStruct77 D m (aux_sym_10539 · w) g → ∀ O, Over k O → aux_sym_6738 D O m g (aux_sym_10539 O w)
def auxDef_11956 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (y : κ → R) D, AuxStruct153 (k := Ω) y D → ∀ m w (G : Finset R), aux_sym_6166 w → (∀ g ∈ G, AuxStruct77 D m (aux_sym_10539 · w) g) →
  ∃ b : Finset Ω, 1 ∈ b ∧ ∀ O, Over k O → ∀ g ∈ G, aux_sym_6738 D O m g (aux_sym_10539 O (b.image (algebraMap Ω R)) * aux_sym_10539 O w)
def auxDef_13684 : Prop := auxDef_2177 fun k _ => auxDef_11751 k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 k Ω R I fun L _ _ _ _ j =>
  ∀ D', AuxStruct153 (k := k) (Z t y j) D' → ∀ (O : ValuationSubring L) m (g a : I → R), (∀ i, aux_sym_6738 D (O.comap (j i : R →+* L)) m (g i) ((O.comap (j i : R →+* L)).valuation (a i))) →
    aux_sym_6738 D' O m (∏ i, j i (g i)) (ht (algebraMap Ω L ∘ t) O ^ (2 * Fintype.card τ * m) * O.valuation (∏ i, j i (a i)))
def auxDef_6276 : Prop := auxDef_2714 fun k F _ K _ _ _ _ _ _ _ _ j => AuxNs360 k K → aux_sym_311 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', AuxStruct153 (k := k) z D → AuxStruct153 (k := F) (j ∘ z) D' →
  ∀ m T, (∀ g, AuxStruct77 D' m (aux_sym_10539 · (T.image j)) (j g) ↔ AuxStruct77 D m (aux_sym_10539 · T) g) ∧ ∀ g, AuxStruct77 D' m (aux_sym_10539 · (T.image j)) g → g ∈ span F (j '' {g | AuxStruct77 D m (aux_sym_10539 · T) g})
def auxDef_3615 : Prop := auxDef_2177 fun k _ => auxDef_11751 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 k Ω R I fun _ _ _ _ _ j =>
  ∀ m b T g, aux_sym_5668 k t y j m b T g → g ∈ ∏ i, (span Ω {g | AuxStruct77 D m (aux_sym_10539 · T) g}).map (j i).toLinearMap
def auxDef_8569 : Prop := auxDef_8161 fun Ω R _ _ _ _ _ _ y D => ∀ T e, aux_sym_3305 D T e → ∃ l > 0, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), SubmoduleCardStruct Ω y (D ·) x θ (e * l) N (span Ω T ^ l)
def finsetCardDef_64 : Prop := auxDef_8161 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N (T : Finset R), SubmoduleCardStruct Ω y (D ·) x θ e N (span Ω T) → ∀ a, Fintype.card κ + 1 ≤ a →
  aux_sym_5458 Ω (D ·) x θ a 1 ≠ ⊥ ∧ ∀ g ∈ aux_sym_5458 Ω (D ·) x θ a 1, AuxStruct77 D (e * a + 1) (aux_sym_10539 · (T ^ a)) g
def finsetDef_263 : Prop := auxDef_11751 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ T e, aux_sym_3305 D T e → ∃ A > 0, ∃ b : Finset Ω,
  ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 aux_sym_7787 Ω R I fun _ _ _ _ _ j => ∃ g ≠ 0, aux_sym_5668 aux_sym_7787 t y j (e * A + 1) b (T ^ A) g
def auxDef_12252 : Prop := auxDef_8161 fun Ω R κ _ _ _ _ _ y D => ∀ s w a b V, aux_sym_7418 Ω y D s w a b V → ∃ N > 1, ∃ ρ ≠ 0,
  span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * (s * N)) ≤ span Ω (w : Set R) ^ N
def derivationSubmoduleAlgHomDef_2 : Prop := auxDef_8161 fun Ω R _ _ _ _ _ _ y _ => adjoin Ω (range y) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (W : Submodule Ω R) (ρ : R) n c,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → W.FG → ρ ≠ 0 → ∃ (A : ℕ) (K : ℕ → Submodule Ω R), AuxNs423 (δ ·) W K n ∧
    ∀ i ≤ n, K i ≠ ⊥ ∧ K i ≤ span Ω {ρ ^ (A + c)} * span Ω (insert 1 (range y)) ^ A
def linIndepFinsetDef_2 : Prop := auxDef_11751 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, aux_sym_7418 Ω y D s w a b V → ∃ (r : ℕ) (ψ : Fin r → R) (h : R) (b₀ : Finset Ω),
  LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧ (∀ c ∈ insert 1 (range y), h * c ∈ aux_sym_251 Ω ψ) ∧
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), auxDef_3532 aux_sym_7787 Ω R (Λ × Fin r) fun _ _ _ _ _ j => aux_sym_3717 aux_sym_7787 t y j s b₀ w a b (g • aux_sym_1028 ψ j)
def auxDef_5086 : Prop := auxDef_2177 fun k _ => auxDef_11751 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ s > 0, ∀ (b₀ : Finset Ω) (w a b a' b' : Finset R), aux_sym_6166 w → a ⊆ b → a' ⊆ b' →
  (∀ O, Over Ω O → aux_sym_10539 O b ≤ aux_sym_10539 O a → aux_sym_10539 O a' ≤ aux_sym_10539 O w * aux_sym_10539 O b') → ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 k Ω R I fun _ _ _ _ _ j =>
    ∀ g, aux_sym_3717 k t y j s b₀ w a b g → ∀ c : I → R, (∀ i, c i ∈ a ^ s * a') → aux_sym_5668 k t y j s b₁ (w * b ^ s * b') (g ^ s * ∏ i, j i (c i))
def AuxNs4361 : Prop := auxDef_2177 fun k _ => auxDef_11751 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ m (b₀ : Finset Ω) (T a b : Finset R), aux_sym_6166 T → aux_sym_6166 a → a ⊆ b →
  (∀ g, AuxStruct77 D m (aux_sym_10539 · T) g → ∀ c ∈ b, AuxStruct77 D m (aux_sym_10539 · (T * a)) (g * c)) → ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 k Ω R I fun _ _ _ _ _ j => ∀ g, aux_sym_5668 k t y j m b₀ T g →
    ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ c : I → R, (∀ i, c i ∈ b ∪ a * b₁.image (algebraMap Ω R)) → aux_sym_5668 k t y j m (insert 1 b₀) (T * (a * b₁.image (algebraMap Ω R))) (g * ∏ i, j i (c i))
end AuxNs2028
