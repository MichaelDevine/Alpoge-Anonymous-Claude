module
public import Proofs.NumberField.NumberFieldPlaceDerivation3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (aux_sym_195 AuxNs1230)
open Fintype (card)
variable (G : ℕ → ℕ)

def matrixDetCardDef_7 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
  (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < aux_sym_219 w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ aux_decl_754 w (G (card ι + card κ + card μ))) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ aux_sym_219 w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ aux_sym_219 w A * (w P.det * w R.det)

def matrixDetCardDef_2 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < aux_sym_219 w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * aux_sym_219 w (fun α => A α ∘ .inl) ≤
      aux_decl_754 w (G (card ι + card κ + card μ + card τ)) * aux_sym_219 w A

def matrixDetCardDef_8 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < aux_sym_219 w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * aux_sym_219 w (fun α => A α ∘ .inl) ^ 2 ≤
      aux_decl_754 w (G (card ι + card κ + card μ + card τ)) * aux_sym_219 w A ^ 2

def cardSumDef_8 : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < aux_sym_219 w A → 0 < aux_sym_219 w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    aux_sym_219 w A * aux_sym_219 w (fun α => A' α ∘ .inl) ≤
      aux_decl_754 w (G (card ι + card ι' + card κ + card κ' + card μ)) * (aux_sym_219 w A' * aux_sym_219 w fun α => A α ∘ .inl)

def AuxNs4503 : Prop := ∀ (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ) (y : ℚ), y ≠ 0 →
  (Function.support fun w => Real.log (a w)).Finite → (Function.support fun w => Real.log (a' w)).Finite →
  (∀ w, 0 < a w ∧ 0 < a' w ∧ aux_sym_5179 w y * a w ≤ aux_decl_754 (aux_sym_195 w) N * bound Λ w ^ n * a' w) →
    ∑ᶠ w, Real.log (a w) ≤ ∑ᶠ w, Real.log (a' w) + n * Λ + N

def derivationDef_119 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (κ : Type) [Fintype κ] (v : κ → Derivation ℚ X.K X.K), X.AuxNs32 g →
  X.AuxNs670 g v → card κ ≤ X.s ∧ (∀ a f, aux_sym_9536 g X.y f → aux_sym_9536 (G g) X.y (v a f)) ∧
    (∀ c : κ → X.K, (∀ i, aux_sym_9536 g X.y ((∑ a, c a • v a) (X.T i))) → ∀ a, aux_sym_9536 (G g) X.y (c a)) ∧
    ∀ (μ : Type) (A : μ → Fin X.s → X.K), (∀ m i, aux_sym_9536 g X.y (A m i)) → (∀ m a, ∑ i, A m i * v a (X.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.AuxNs670 (G g) (Sum.elim v u) ∧ ∀ d : Derivation ℚ X.K X.K,
        d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔ (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0

def derivationSubmoduleLogDef : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (J : ℝ), X.AuxNs1374 g (G g) J → X.AuxNs2493 g Φ → X.AuxNs670 g v →
    (∀ w, 0 < X.finsetOptionDef_6 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k)) ∧ aux_sym_7846 v f ≠ 0 ∧
        X.finsetOptionDef_6 E Φ v w = aux_sym_5179 w (X.z.val (aux_sym_7846 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k)) → aux_sym_5179 w (X.z.val (aux_sym_7846 v f)) ≤ X.finsetOptionDef_6 E Φ v w) ∧
    (Function.support fun w => Real.log (X.finsetOptionDef_6 E Φ v w)).Finite ∧ |X.aux_sym_10069 E Φ v| ≤ G g * J ∧
    ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (v' : κ' → Derivation ℚ X.K X.K), X.AuxNs670 g v' →
      Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.aux_sym_10069 E Φ v' = X.aux_sym_10069 E Φ v

def derivation_submodule_aux {X X' : AuxStruct121} (ε : AuxStruct121.AuxNs447 X X') {r r' : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (v' : Fin r' → Derivation ℚ X'.K X'.K) : Prop := ∀ u, u ∈ Submodule.span X'.K (Set.range v') ↔
  (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)

def AuxNs1158 : Prop := ∀ (X X' : AuxStruct121) (ε : AuxStruct121.AuxNs447 X X') (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.AuxNs670 g v → ∃ (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), X'.AuxNs670 (g + 1) v' ∧ derivation_submodule_aux ε v v' ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'), ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) ∧
    (X.derivationSubmoduleDef_10 g v → derivationSubmoduleDef (Submodule.span X'.K (Set.range v')))

def derivationFinsetDef_9 : Prop := ∀ (X X' : AuxStruct121) (ε : AuxStruct121.AuxNs447 X X') (E : Finset Nat.Primes) (Φ : Finset X.K)
  (Φ' : Finset X'.K) (r r' g g' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K) (J : ℝ),
  g ≤ g' → X.AuxNs1374 g (G g) J → X'.AuxNs1374 g' (G g') J → X.AuxNs2493 g Φ → X'.AuxNs2493 g' Φ' → (∀ f ∈ Φ, ε.j f ∈ Φ') →
  X.AuxNs670 g v → X'.AuxNs670 g' v' → derivation_submodule_aux ε v v' → X.aux_sym_5624 E Φ v ≤ X'.aux_sym_5624 E Φ' v' + G g'

def derivationMatrixDetDef_17 : Prop := ∀ (X : AuxStruct121) (g n r' : ℕ) (v : Fin r' → Derivation ℚ X.K X.K)
  (f γ : Fin n → X.K), X.AuxNs32 g → X.AuxNs670 g v → n ≤ g → (∀ i, aux_sym_9536 g X.y (f i) ∧ aux_sym_9536 g X.y (γ i)) →
  derivationSubmoduleDef (Submodule.span X.K (Set.range v)) → (∃ i, γ i = 1) →
  (∀ y : Fin n → X.K, ∃ u ∈ Submodule.span X.K (Set.range v), ∀ i, u (f i) / f i = y i) →
  (∀ u ∈ Submodule.span X.K (Set.range v), (∀ i, u (f i) / f i = 0 ∧ u (γ i) = 0) → u = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K), r < n ∧ c + 2 ≤ 2 * n ∧ X.AuxNs670 (G g) b ∧
    Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) ∧
    derivationSubmoduleDef (Submodule.span X.K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, aux_sym_6468 f γ (b (.inl x)) = 0) ∧
    aux_sym_6468 f γ (b (.inr ())) ≠ 0 ∧ (∀ a x, aux_sym_6468 f γ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => aux_sym_6468 f γ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def derivationFinsetDef_10 : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (g n r c : ℕ)
  (f₀ γ₀ : Fin n → X.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (t : ℚ) (Λ J : ℝ), X.AuxNs1374 g (G g) J →
  X.AuxNs2493 g Φ → X.AuxNs670 g b → n ≤ g → (∀ i, aux_sym_9536 g X.y (f₀ i) ∧ aux_sym_9536 g X.y (γ₀ i)) → t ≠ 0 →
  derivationSubmoduleDef (Submodule.span X.K (Set.range b)) → (∀ x, aux_sym_6468 f₀ γ₀ (b (.inl x)) = 0) →
  aux_sym_6468 f₀ γ₀ (b (.inr ())) ≠ 0 → (∀ a x, aux_sym_6468 f₀ γ₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => aux_sym_6468 f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ w, ∃ f γ : Fin n → X.K, (∀ x, aux_sym_6468 f γ (b x) = aux_sym_6468 f₀ γ₀ (b x)) ∧
    (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
    ∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k) ∧ aux_sym_9536 g X.y (γ k) ∧ aux_sym_5179 w (t * X.z.val (γ k)) ≤ bound (-Λ) w) →
  2 * X.aux_sym_10069 E Φ (fun a => b (.inl (.inl a))) + (c + 2) * Λ ≤ 2 * X.aux_sym_10069 E Φ b + G g

def sumDef_79 : Prop := ∀ (τ : Type) [Fintype τ] (r : ℕ) (x : τ → ℚ) (θ : ℚ) (Λ : ℝ), 0 ≤ Λ →
  (∀ w, ∃ (l : Fin r → τ) (c : Fin r → ℚ), (∀ k, aux_sym_5179 w (c k) ≤ bound Λ w) ∧ θ = ∑ k, c k * x (l k)) →
    ht θ ≤ Λ + r + ∑ t, ht (x t)

def finsetDef_199 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (S : Finset X.K), X.AuxNs32 g → AuxNs1384 g X.y S →
  ∃ Φ, X.AuxNs2493 (4 * g + 2) Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ

def auxDef_7874 : Prop := ∀ G G', Lift G G' → matrixDetCardDef_7 G'
def auxDef_5528 : Prop := ∀ G G', Lift G G' → matrixDetCardDef_7 G →
  matrixDetCardDef_2 G' ∧ matrixDetCardDef_8 G' ∧ cardSumDef_8 G'
def auxDef_13678 : Prop := AuxNs1230 → AuxNs4503
def auxDef_8078 : Prop := intermediateFieldDerivationSumDef_2 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs32.AuxNs1834 G → derivationDef_119 G'
def auxDef_6389 : Prop := AuxNs1230 → intermediateFieldDerivationSumDef_2 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G →
  derivationDef_119 G → derivationSubmoduleLogDef G'
def AuxNs1494 : Prop := intermediateFieldDerivationSumDef_2 → AuxNs5957.intermediateFieldDerivationDef_13 → AuxNs1158
def auxDef_14076 : Prop := intermediateFieldDerivationSumDef_2 → AuxNs5957.intermediateFieldDerivationDef_13 → AuxNs4503 → ∀ G G', Lift G G' →
  AuxNs32.AuxNs263 G → derivationDef_119 G → derivationSubmoduleLogDef G → cardSumDef_8 G → derivationFinsetDef_9 G'
def auxDef_7295 : Prop := intermediateFieldDerivationSumDef_2 → derivationDef_72 → derivationMatrixDetDef_6 → ∀ G G', Lift G G' →
  AuxNs32.AuxNs263 G → derivationDef_119 G → derivationMatrixDetDef_17 G'
def AuxNs6041 : Prop := AuxNs1230 → AuxNs4503 → derivationDef_72 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G →
  AuxNs1781 G → derivationDef_119 G → derivationSubmoduleLogDef G → matrixDetCardDef_2 G → matrixDetCardDef_8 G → derivationFinsetDef_10 G'
def auxDef_8293 : Prop := AuxNs1230 → sumDef_79
def auxDef_7139 : Prop := ∀ G, derivationFinsetDef_9 G → derivationFinsetDef_5 G
def AuxNs6576 : Prop := AuxNs1230 → matrixDetCardDef_4 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → derivationDef_119 G →
  derivationSubmoduleLogDef G → AuxNs6074 G'
def auxDef_12328 : Prop := auxDef_9063 → AuxNs1158 → sumDef_79 → finsetDef_199 → ∀ G G₁ H G',
  aux_decl_571 G G₁ H G' → AuxNs32.AuxNs263 G → numberFieldSumDef_3 G → AuxNs1781 G → derivationDef_119 G → derivationSubmoduleLogDef G →
  derivationMatrixDetDef_17 G → derivationFinsetDef_9 G → derivationFinsetDef_10 G → auxDef_78 G₁ H → derivationFinsetDef_4 G G'

end aux_sym_5167.V.AuxNs1934.aux_sym_66
