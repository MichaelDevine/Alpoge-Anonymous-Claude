import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085
open Module Matrix
open Fintype (card)
section aux_sym_4681
variable {ι κ T Z : Type}
def submoduleDef_75 (e : ℕ) (y : Z → ι → Q) : Submodule Q (Z → Q) := .span Q (Set.range fun w z => aux_sym_176 e (y z) w)
def aux_sym_332 (e : ℕ) (y : Z → ι → Q) (S : Set Z) : ℕ := finrank Q (submoduleDef_75 e fun z : S => y z)
def aux_sym_4166 (x : T → ι → Q) (s : Q ≃+* Q) (p : T × T) : ι × ι → Q := aux_sym_4751 (x p.1) (s ∘ x p.2)
def aux_sym_7622 {r : ℕ} (v : aux_sym_3574) (A : Matrix (Fin r) (Fin r) Q) : ℝ := ∑ i, Real.log (aux_sym_225 v (A i)) - Real.log (v A.det)
def Ab (p : ℕ) (v : aux_sym_3574) : Prop := p.Prime ∧ IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹
def aux_sym_4578 (k : aux_sym_789) (s : Q ≃+* Q) (Ω : ℝ) : Prop := ∃ P : Finset ℕ, Ω ≤ ∑ p ∈ P, Real.log p ∧ ∀ p ∈ P, ∃ (v : aux_sym_3574) (s' : Q ≃+* Q), Ab p v ∧
  (∀ z, v z ≤ 1 → v (s' z - z) < 1) ∧ ∀ z ∈ k, s' z = s z
variable [Fintype ι] [Fintype κ]
def auxDef_778 (e : ℕ) (y : Z → ι → Q) (S : Set Z) : Set Z := {b | ∀ p : AuxStruct153 e ι, (∀ a ∈ S, p ⬝ᵥ aux_sym_176 e (y a) = 0) → p ⬝ᵥ aux_sym_176 e (y b) = 0}
variable [AddCommGroup T]
omit [Fintype ι] in
def row (y : T → ι → Q) (n a b : ℕ) (z : T) := aux_sym_4751 (aux_sym_176 a (y (n • z))) (aux_sym_176 b (y z))
omit [Fintype ι] in
def aux_sym_4500 (y : T → ι → Q) (C : ℕ) : Prop := ∀ ν a b, C * 4 ^ ν ≤ b → ∃ c : T → Q, (∀ z, c z ≠ 0) ∧
  Submodule.span Q (Set.range fun J z => c z * row y (2 ^ ν) a b z J) = submoduleDef_75 (a * 4 ^ ν + b) y
def aux_sym_92 (S : Set T) (b : T) : Set (T × T) := (fun a => (a, a + b)) '' S
def aux_sym_3214 (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∀ b, (0, b) ∈ aux_decl_224 (aux_sym_4166 x s) (aux_sym_92 Γ 0) → IsOfFinAddOrder b → b = 0
omit [AddCommGroup T] in
def matrixRingHomDef_2 (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∃ M : Matrix ι ι Q, ∀ a ∈ Γ, aux_sym_5591 (s ∘ x a) (M *ᵥ x a)
def aux_sym_929 (x : T → ι → Q) (R : ℕ) : Prop := (∀ K : AddSubgroup T, aux_decl_224 x K ⊆ K → (∀ b ∈ K, 2 • b = 0 → b = 0) → (K : Set T).Finite) ∧
  ∀ l : ℕ, 0 < l → {b : T | l • b = 0}.encard ≤ (l ^ R : ℕ)
def aux_sym_10453 (k : aux_sym_789) (x : T → ι → Q) (S : Set T) (t U : ℝ) : Prop :=
  0 ≤ t ∧ 1 ≤ U ∧ (∀ a ∈ S, aux_sym_9773 k (x a) ∧ aux_sym_7115 (ht ∘ x) a ≤ t) ∧ ∀ a, ht (x a) ≤ aux_sym_7115 (ht ∘ x) a + U
end aux_sym_4681

def auxDef_11769 : Prop := ∀ (v : aux_sym_3574) (r r' : ℕ) (A A' : Matrix (Fin r) (Fin r) Q) (S T : Matrix (Fin r) (Fin r') Q) (l l' : Fin r → Q) (α α' : ℝ),
  A.det ≠ 0 → A'.det ≠ 0 → Function.Injective T.mulVec → (∀ i, l i ≠ 0) → A * S = diagonal l * A * T → A' * S = diagonal l' * A' * T →
  0 < α → (∀ I : Finset (Fin r), I.card = r' → α ≤ ∏ i ∈ I, v (l i) ∧ ∏ i ∈ I, v (l' i) ≤ α') →
    Real.log α - Real.log α' ≤ aux_sym_7622 v A + aux_sym_7622 v A' + 2 * Real.log (wt v (r ^ (2 * r)))
def matrixDetFinrankDef : Prop := ∀ (F : aux_sym_789) (r D : ℕ) (A : Matrix (Fin r) (Fin r) Q), FiniteDimensional ℚ F → finrank ℚ F ≤ D → A.det ≠ 0 →
  (∀ i, aux_sym_9773 F (A i)) → (∀ (P : Finset ℕ) (v : ℕ → aux_sym_3574), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, aux_sym_7622 (v p) A ≤ D * (∑ i, ht (A i) + r * Real.log r)) ∧
    ∀ (φ : Q →+* ℂ) (v : aux_sym_3574), (∀ z, v z = ‖φ z‖) → aux_sym_7622 v A ≤ D * (∑ i, ht (A i) + r * Real.log r)
def auxDef_6918 : Prop := ∀ (Z J : Type) [Fintype J] (f : J → Z → Q) (A B : Set Z),
  (∀ p : J → Q, (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0) → ∃ (r : ℕ) (j : Fin r → J) (z z' : Fin r → Z),
    r = finrank Q (Submodule.span Q (Set.range fun j (b : B) => f j b)) ∧ (∀ i, z i ∈ A ∧ z' i ∈ B) ∧
    (of fun i l => f (j l) (z i)).det ≠ 0 ∧ (of fun i l => f (j l) (z' i)).det ≠ 0 ∧
    ∀ g ∈ Submodule.span Q (Set.range f), ∃ c : Fin r → Q, ∀ w ∈ A ∪ B, g w = ∑ l, c l * f (j l) w
def cardDef_63 : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (k₀ m N J : ℕ), (∀ z, y z ≠ 0) → S.Nonempty →
  (∀ e, 0 < aux_sym_332 e y S ∧ aux_sym_332 e y S ≤ aux_sym_332 (e + 1) y S ∧ aux_sym_332 e y S ≤ (e + 1) ^ card ι) ∧
    (0 < N → (k₀ + J * N * m + 1) ^ card ι < 2 ^ J → ∃ i < J * N, N * aux_sym_332 (k₀ + i * m + m) y S ≤ (N + 1) * aux_sym_332 (k₀ + i * m) y S)
def detLogFinsetDef : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (p : ℕ) (v : aux_sym_3574) (r k a t : ℕ) (g : Fin r → Z → Q)
  (z z' : Fin r → Z) (P P' : Z → Fin 2 → Q) (ϖ : Q) (I : Finset (Fin r)), Ab p v → (∀ w, y w ≠ 0) → (∀ i, z i ∈ S ∧ z' i ∈ S) →
  (of fun i l => g l (z i)).det ≠ 0 → (of fun i l => g l (z' i)).det ≠ 0 →
  (∀ f ∈ submoduleDef_75 (k + a * t) y, ∃ c : Fin r → Q, ∀ w ∈ S, f w = ∑ l, c l * g l w) → (∀ i j, (fun w => P w i * P' w j) ∈ submoduleDef_75 t y) →
  ϖ ≠ 0 → v ϖ < 1 → (∀ i, v (P (z' i) 0 * P' (z' i) 1 - P (z' i) 1 * P' (z' i) 0) ≤ v ϖ * (aux_sym_225 v (P (z' i)) * aux_sym_225 v (P' (z' i)))) →
  (∀ i ∈ I, P (z i) ≠ 0 ∧ P' (z i) ≠ 0 ∧ ¬ AuxNs1940 v (P (z i)) (P' (z i))) →
    a * ((I.card : ℝ) + aux_sym_332 k y S - r) * -Real.log (v ϖ) ≤ aux_sym_7622 v (of fun i l => g l (z i)) + aux_sym_7622 v (of fun i l => g l (z' i))
def auxDef_663 : Prop := ∀ (k : aux_sym_789) (D : ℕ), FiniteDimensional ℚ k → finrank ℚ k ≤ D → (∀ p v, Ab p v →
  (∀ z ∈ k, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹) ∧ ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) ∧
    ∀ z ∈ k, z ≠ 0 → ∀ (P : Finset ℕ) (v : ℕ → aux_sym_3574), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, |Real.log (v p z)| ≤ 2 * D * ht ![1, z]
def auxDef_10099 : Prop := ∀ (k : aux_sym_789) (Ω : ℝ), FiniteDimensional ℚ k → 0 ≤ Ω → ∃ (k₁ : aux_sym_789) (_ : NumberField k₁), k₁ ≤ k ∧
  (∀ z ∈ k, (∀ s, aux_sym_4578 k s Ω → s z = z) → z ∈ k₁) ∧ Real.log |(NumberField.discr k₁ : ℝ)| ≤ 2 * finrank ℚ k ^ 3 * Ω
def auxDef_8517 : Prop := ∀ (ι Z : Type) [Fintype ι] (x : Z → ι → Q) (β e : ℕ) (K : Set Z), (∀ a, x a ≠ 0) → (∀ a b, aux_sym_5591 (x a) (x b) → a = b) →
  AuxNs200 β x → auxDef_778 e x K ⊆ K → K.Finite → K.encard ≤ ((e + β + 2) ^ (2 ^ card ι) : ℕ)
def auxDef_5391 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L s, aux_decl_75 x L →
  (∃ L', aux_decl_75 (aux_sym_4166 x s) L') ∧ ∀ C, aux_sym_4500 x C → aux_sym_4500 (aux_sym_4166 x s) C
def auxDef_4493 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (y : T → ι → Q) L (Γ : AddSubgroup T) e, aux_decl_75 y L →
  ∃ H : AddSubgroup T, Γ ≤ H ∧ auxDef_778 (4 * e) y H ⊆ H ∧ ∀ g ∈ H, ∀ n ≤ e, auxDef_778 n y ((· + g) '' Γ) = auxDef_778 n y Γ
def matrixPrimeCardDef : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (k : aux_sym_789) (l : ℕ) (b : T) (h_step_10285 : Q), aux_decl_75 x L →
  (∀ a a', aux_sym_5591 (x a) (x a') → a = a') → l.Prime → b ≠ 0 → l • b = 0 → IsPrimitiveRoot h_step_10285 l → h_step_10285 ∈ k → (∀ i, AuxStruct101 k (L i)) → aux_sym_9773 k (x b) →
    ∃ (n : ℕ) (P : Fin n → Matrix (Fin 2) (Fin (2 * l) → ι) Q), n ≤ (l * card ι + 1) ^ 3 ∧ (∀ j i, AuxStruct101 k (P j i)) ∧ ∀ a, ∃ (j : Fin n) (c ζ : Q),
      c ≠ 0 ∧ IsPrimitiveRoot ζ l ∧ aux_sym_5591 (P j *ᵥ aux_sym_176 _ (x a)) ![1, c] ∧ aux_sym_5591 (P j *ᵥ aux_sym_176 _ (x (a + b))) ![1, ζ * c] ∧
      ∀ U : ℝ, (∀ m : ℕ, ht (x (a + m • b)) ≤ U) → ht ![1, c] ≤ l * (U + (l * card ι + 1) ^ 2)

def auxDef_4219 : Prop := auxDef_13530 fun _ R _ x _ => aux_sym_4500 x (aux_sym_8248 2 R)
def AuxNs6879 : Prop := auxDef_13530 fun {_ T _} _ _ _ k _ _ x _ => ∀ γ : Q ≃+* Q, (∀ z ∈ k, γ z = z) → ∃ ρ : T ≃+ T, ∀ a, aux_sym_5591 (x (ρ a)) (γ ∘ x a)
def finrankPrimeDef_3 : Prop := auxDef_13530 fun k R _ x _ => ∀ (k' : aux_sym_789) s (l Z : ℕ) b (ζ : Q) S t U, k ≤ k' → FiniteDimensional ℚ k' → finrank ℚ k' + l ≤ Z →
  aux_sym_10453 k' x S t U → Z ^ aux_sym_8248 4 R * (t + 1) ≤ U → aux_sym_4578 k' s (U / Z) → l.Prime → l • b = 0 → IsPrimitiveRoot ζ l → ζ ∈ k' → aux_sym_9773 k' (x b) →
  (∀ n ≤ Z ^ aux_sym_8248 3 R, auxDef_778 n (aux_sym_4166 x s) (aux_sym_92 (AddSubgroup.closure S) b) = auxDef_778 n (aux_sym_4166 x s) (aux_sym_92 (AddSubgroup.closure S) 0)) → b = 0
def auxDef_3462 : Prop := auxDef_13530 fun k R _ x _ => ∀ s (Z : ℕ) S t U, aux_sym_929 x R → finrank ℚ k + 1 ≤ Z → aux_sym_10453 k x S t U → Z ^ aux_sym_8248 6 R * (t + 1) ≤ U →
  aux_sym_4578 k s (U / Z) → aux_sym_3214 x s (AddSubgroup.closure S)
def auxDef_9268 : Prop := auxDef_13530 fun {ι _ _} _ _ _ k R _ x _ => ∀ S t U, aux_sym_10453 k x S t U → (∀ b, b ∈ aux_decl_224 x (AddSubgroup.closure S)) →
  ∃ g : (ι → Q) ≃ₗ[Q] ι → Q, (∀ y, ht (g y) ≤ ht y + aux_sym_8248 1 R * (t + U)) ∧ (∃ C, ∀ y, ht y ≤ ht (g y) + C) ∧ ∀ k₁ : aux_sym_789,
    (∀ z ∈ k, (∀ s, matrixRingHomDef_2 x s (AddSubgroup.closure S) → s z = z) → z ∈ k₁) → ∀ a ∈ AddSubgroup.closure S, aux_sym_9773 k₁ (g (x a))
def aux_sym_7264 : Prop := auxDef_13530 fun {ι _ _} _ _ _ _ R β x ξ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : aux_sym_789) Y (H : ℝ), (∀ b, b ∈ auxDef_778 (2 * R) x Y) →
  (∀ a ∈ Y, ∀ m ∈ ({1, 2} : Set ℕ), aux_sym_9773 k₁ (g (x (m • a))) ∧ ht (g (x (m • a))) ≤ H) → aux_sym_8668 β ξ (aux_sym_8248 2 R * (H + 1)) ∧
    ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, AuxStruct101 k₁ (F i)) ∧ ∀ a, aux_sym_5591 (F *ᵥ aux_sym_176 4 (g (x a))) (g (x (2 • a)))
def finrankDef_78 : Prop := auxDef_13530 fun k R _ x _ => ∀ (Z : ℕ) S t U, aux_sym_10453 k x S t U → finrank ℚ k + U ≤ Z → (∀ b, b ∈ aux_decl_224 x (AddSubgroup.closure S)) →
  1 ≤ Z ^ aux_sym_8248 4 R * t
def numberFieldMatrixFinrankDef_19 : Prop := auxDef_13530 fun {ι _ _} _ _ _ _ R _ x _ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : aux_sym_789) [NumberField k₁] (F : Matrix ι (Fin 4 → ι) Q)
  (κ : ℕ) (ω : ℝ), R ≤ κ → (∀ i, AuxStruct101 k₁ (F i)) → (∀ a, aux_sym_5591 (F *ᵥ aux_sym_176 4 (g (x a))) (g (x (2 • a)))) →
  finrank ℚ k₁ + Real.log |(NumberField.discr k₁ : ℝ)| ≤ ω →
  (∀ b, b ∈ auxDef_778 (ack 7 κ) x {a | aux_sym_9773 k₁ (g (x a)) ∧ (ack 7 κ : ℕ) * aux_sym_7115 (ht ∘ x) a ≤ ω}) →
  (∀ a, aux_sym_7115 (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * ((ack 7 κ : ℕ) * ω)) → ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q,
    ∀ a, aux_sym_9773 k₁ (g (x a)) → aux_sym_7115 (ht ∘ x) a ≤ ω → ht (g' (x a)) ≤ (ack 7 κ : ℕ) * ω / κ
def auxDef_13533 : Prop := auxDef_13530 fun k R _ x ξ => ∀ (d : ℕ) S (t : ℝ), finrank ℚ k ≤ d → 0 ≤ t → aux_sym_929 x R →
  (∀ a ∈ S, aux_sym_9773 k (x a) ∧ aux_sym_7115 (ht ∘ x) a ≤ t) → (∀ b, b ∈ aux_decl_224 x (AddSubgroup.closure S)) →
  (∀ s, aux_sym_3214 x s (AddSubgroup.closure S) → matrixRingHomDef_2 x s (AddSubgroup.closure S)) →
    1 ≤ (2 * d) ^ ack 8 R * t ∧ aux_sym_7179 ξ ((2 * d) ^ ack 8 R * t)

end aux_sym_3085
