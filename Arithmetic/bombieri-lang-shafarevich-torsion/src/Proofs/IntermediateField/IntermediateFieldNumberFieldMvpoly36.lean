import Proofs.NumberField.NumberFieldMvpolyMatrix59
import Proofs.NumberField.NumberFieldFinrank7
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085
open Module Filter Matrix
open Fintype (card)
abbrev Q := AlgebraicClosure ℚ
abbrev aux_sym_789 := IntermediateField ℚ Q
abbrev aux_sym_3574 := AbsoluteValue Q ℝ
def aux_sym_8248 (k R : ℕ) : ℕ := (2 ^ ·)^[20 * k] (R + 65536)
section aux_sym_4681
variable {ι κ T D : Type}
def ht [Finite ι] (x : ι → Q) : ℝ :=
  sSup {r | ∃ (F : aux_sym_789) (_ : NumberField F) (y : ι → F), x = (fun i => (y i : Q)) ∧ r = Height.logHeight y / finrank ℚ F}
def aux_sym_62 (x : ι → Q) : Option ι → Q := fun o => o.elim 1 x
def aux_sym_5591 (x y : ι → Q) : Prop := ∃ c : Q, c ≠ 0 ∧ x = c • y
def AuxStruct101 (k : aux_sym_789) (x : ι → Q) : Prop := ∀ i, x i ∈ k
def aux_sym_9773 (k : aux_sym_789) (x : ι → Q) : Prop := ∃ y, AuxStruct101 k y ∧ aux_sym_5591 x y
def aux_sym_225 (v : aux_sym_3574) (x : ι → Q) : ℝ := ⨆ i, v (x i)
open Classical in
def wt (v : aux_sym_3574) (C : ℕ) : ℝ := if IsNonarchimedean v then 1 else C
def aux_sym_4751 (x : ι → Q) (y : κ → Q) : ι × κ → Q := fun p => x p.1 * y p.2
def aux_sym_176 (e : ℕ) (x : ι → Q) : (Fin e → ι) → Q := fun w => ∏ s, x (w s)
abbrev AuxStruct153 (e : ℕ) (ι : Type) := (Fin e → ι) → Q
abbrev aux_sym_4778 (ι : Type) := Matrix (ι × ι) ((Fin 2 → ι) × (Fin 2 → ι)) Q
variable [Fintype ι] [Fintype κ] [AddCommGroup T] [AddCommGroup D]
def aux_decl_3 (L : aux_sym_4778 ι) (x y : ι → Q) : ι × ι → Q := L *ᵥ aux_sym_4751 (aux_sym_176 2 x) (aux_sym_176 2 y)
structure aux_decl_75 (x : T → ι → Q) (L : aux_sym_4778 ι) : Prop where
  ne : ∀ a, x a ≠ 0
  add : ∀ a b, aux_sym_5591 (aux_decl_3 L (x a) (x b)) (aux_sym_4751 (x (a + b)) (x (a - b)))
def AuxNs124 (ξ : D → ι → Q) (L : aux_sym_4778 ι) : Prop := ∀ a b, aux_decl_3 L (ξ a) (ξ b) = aux_sym_4751 (ξ (a + b)) (ξ (a - b))
omit [AddCommGroup T] in
def aux_decl_224 (x : T → ι → Q) (S : Set T) : Set T := {b | ∀ e (p : AuxStruct153 e ι), (∀ a ∈ S, p ⬝ᵥ aux_sym_176 e (x a) = 0) → p ⬝ᵥ aux_sym_176 e (x b) = 0}
def aux_sym_7815 (S : Set T) (n : ℕ) : Set T := {a | ∃ l : List T, l.length ≤ n ∧ (∀ b ∈ l, b ∈ S ∨ -b ∈ S) ∧ l.sum = a}
def aux_sym_7115 (h : T → ℝ) (a : T) : ℝ := limUnder atTop fun n : ℕ => h (n • a) / n ^ 2
def auxDef_3417 (q : T → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b
def aux_sym_5642 (h : T → ℝ) : Prop := (∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (nhds (aux_sym_7115 h a))) ∧ auxDef_3417 (aux_sym_7115 h)
omit [AddCommGroup D] in
def aux_sym_7179 (ξ : D → ι → Q) (H : ℝ) : Prop := ∀ n (a : Fin n → D), ht (fun p : Fin n × ι => ξ (a p.1) p.2) ≤ H
omit [AddCommGroup T] [Fintype ι] in
def AuxNs6466 (x : T → ι → Q) (P : MvPolynomial ι Q) : Prop := ∀ a (c : Q), P.eval (c • x a) = 0
omit [AddCommGroup T] [Fintype ι] in
structure aux_sym_7951 (x : T → ι → Q) : Prop where
  aux_sym_4779 : ∀ P P', AuxNs6466 x (P * P') → AuxNs6466 x P ∨ AuxNs6466 x P'
  lin : ∀ P, AuxNs6466 x P → P.IsHomogeneous 1 → P = 0
  aux_sym_9307 : ∀ P P' n (c : Fin n → MvPolynomial ι Q), ¬ AuxNs6466 x P' → (∀ i, (c i).IsHomogeneous (n - i)) →
    AuxNs6466 x (P ^ n + ∑ i, c i * P ^ i.1 * P' ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ AuxNs6466 x (P - L * P')
omit [AddCommGroup T] in
def AuxNs200 (β : ℕ) (x : T → ι → Q) : Prop :=
  ∀ y ≠ 0, (∀ p : AuxStruct153 β ι, (∀ a, p ⬝ᵥ aux_sym_176 β (x a) = 0) → p ⬝ᵥ aux_sym_176 β y = 0) → ∃ a, aux_sym_5591 y (x a)
structure AuxNs104 (k : aux_sym_789) (R : ℕ) (ξ : D → ι → Q) : Prop where
  exact : ∃ L, AuxNs124 ξ L
  fin : ∀ a, (Set.range fun n : ℕ => ξ (n • a)).Finite
  aux_sym_7594 : ∀ (s : Q ≃ₐ[k] Q) (a b : D), ∃ U : D →+ D, ∀ m n : ℤ, s ∘ ξ (m • a + n • b) = ξ (U (m • a + n • b))
  aux_sym_5070 : ∃ (o : ι) (n : ℕ) (t : Fin n → D), 0 < n ∧ n ≤ R ∧ (∀ a i, ∃ a' ζ, IsOfFinOrder ζ ∧ ξ a i = ζ * ξ a' o) ∧
    ∀ a, ∃ ζ : Fin n → Q, (∀ j, IsOfFinOrder (ζ j)) ∧ ∑ j, ζ j * ξ (a + t j) o = n * ξ a o ∧
      ∀ i ≠ o, ∑ j, ζ j * ξ (a + t j) i = 0
structure AuxNs5612 (k : aux_sym_789) (R β : ℕ) (x : T → ι → Q) (ξ : D → ι → Q) (τ : D →+ T) : Prop where
  fd : FiniteDimensional ℚ k
  le : card ι + β + 5 ≤ R ∧ 0 < β ∧ 2 ≤ card ι
  inj : ∀ a b, aux_sym_5591 (x a) (x b) → a = b
  par : ∀ a, aux_sym_5591 (ξ a) (x (τ a))
  dense : ∀ b, b ∈ aux_decl_224 x (Set.range τ)
  ext : ∀ L, AuxNs124 ξ L → aux_decl_75 x L
  cut : AuxNs200 β x
  aux_sym_5331 : aux_sym_7951 x
  tor : AuxNs104 k R ξ
structure AuxNs2290 (k : aux_sym_789) {β : ℕ} (x : T → ι → Q) (ξ : D → ι → Q) (L : aux_sym_4778 ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q) : Prop where
  aux_sym_9241 : ∀ i, AuxStruct101 k (L i)
  fld_1887 : ∀ i, AuxStruct101 k (G i)
  exact : ∃ c ∈ k, AuxNs124 ξ (c • L)
  aux_sym_8728 : aux_decl_75 x L
  cut : ∀ y ≠ 0, G *ᵥ aux_sym_176 β y = 0 ↔ ∃ a, aux_sym_5591 y (x a)
omit [Fintype ι] [Fintype κ] in
def co {α α' : Type} (F : Matrix ι α Q) (G : Matrix κ α' Q) : Option ((ι × α) ⊕ (κ × α')) → Q :=
  aux_sym_62 (Sum.elim (fun p => F p.1 p.2) fun p => G p.1 p.2)
def aux_sym_8668 (β : ℕ) (ξ : D → ι → Q) (H : ℝ) : Prop := ∃ (u : (ι → Q) ≃ₗ[Q] ι → Q) (r : ℕ) (F : Matrix ι (Fin 4 → ι) Q)
  (G : Matrix (Fin r) (Fin β → ι) Q), ht (co F G) ≤ H ∧ (∀ y, G *ᵥ aux_sym_176 β y = 0 → F *ᵥ aux_sym_176 4 y = 0 → y = 0) ∧
    ∀ a, G *ᵥ aux_sym_176 β (u (ξ a)) = 0 ∧ F *ᵥ aux_sym_176 4 (u (ξ a)) = u (ξ (2 • a))
omit [AddCommGroup T] in
def aux_sym_8606 (v : aux_sym_3574) (x : T → ι → Q) (L : aux_sym_4778 ι) : Prop :=
  (∀ i j, v (L i j) ≤ 1) ∧ ∀ a, aux_sym_225 v (x a) ^ 4 ≤ aux_sym_225 v (aux_decl_3 L (x a) (x a))
omit [Fintype ι] in
def AuxNs1940 (v : aux_sym_3574) (x y : ι → Q) : Prop := ∀ i j, v (x i * y j - x j * y i) < aux_sym_225 v x * aux_sym_225 v y
def aux_sym_10349 (H : ℝ) (P : aux_sym_3574 → Prop) : Prop := ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H ∧ ∀ v : aux_sym_3574, IsNonarchimedean v → v N = 1 → P v
def aux_decl_156 {r : ℕ} (q : T → ℝ) (P : Fin r → T) : ℝ := (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2).det
end aux_sym_4681
def auxDef_13530 (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], aux_sym_789 → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) → Prop) :
    Prop := ∀ (ι T D : Type) [Fintype ι] [AddCommGroup T] [AddCommGroup D] k R β (x : T → ι → Q) (ξ : D → ι → Q) τ,
  AuxNs5612 k R β x ξ τ → P k R β x ξ

def auxDef_8356 : Prop := (∀ k k' R R', k ≤ k' → R ≤ R' → aux_sym_8248 k R ≤ aux_sym_8248 k' R') ∧ (∀ k R, R + 65536 ≤ aux_sym_8248 k R) ∧
  (∀ k R x, x ≤ aux_sym_8248 k R → (x ^ x ^ x ^ x ^ x).factorial ≤ aux_sym_8248 (k + 1) R) ∧ (∀ k k' R, aux_sym_8248 k (aux_sym_8248 k' R) ≤ aux_sym_8248 (k + k' + 1) R) ∧
  (∀ k ≤ 99, ∀ R, 0 < R → aux_sym_8248 k R ≤ ack 5 R) ∧ ∀ j R, 5 ≤ j → 2 ≤ R → ack j (ack j (ack j R)) ≤ ack (j + 1) (R + 3) ∧
    aux_sym_8248 9 (ack j (aux_sym_8248 9 R)) ≤ ack (j + 1) R
def auxDef_260 : Prop := ∀ (ι F : Type) [Finite ι] [Field F] [NumberField F] (i : F →+* Q) (y : ι → F),
  ht (i ∘ y) = Height.logHeight y / finrank ℚ F
def aux_sym_7685 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), 0 ≤ ht x ∧ (∀ x', aux_sym_5591 x x' → ht x = ht x') ∧
  (∀ s : Q →+* Q, ht (s ∘ x) = ht x) ∧ (x ≠ 0 → y ≠ 0 → ht (aux_sym_4751 x y) = ht x + ht y) ∧ (∀ e, ht (aux_sym_176 e x) = e * ht x) ∧
  ((∀ j, y j = 0 ∨ ∃ i ζ, IsOfFinOrder ζ ∧ y j = ζ * x i) → ht y ≤ ht x) ∧ ht (aux_sym_62 (Sum.elim x y)) ≤ ht (aux_sym_62 x) + ht (aux_sym_62 y) ∧
  ∀ a : Matrix κ ι Q, ht (a *ᵥ x) ≤ ht (fun p : κ × ι => a p.1 p.2) + ht x + Real.log (card ι)
def auxDef_1208 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (x : ι → Q) (y : κ → Q) (z : μ → Q) (Δ : Q) (a b C : ℕ),
  Δ ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < C → (∀ v : aux_sym_3574, v Δ * aux_sym_225 v x ^ a ≤ wt v C * aux_sym_225 v y ^ b * aux_sym_225 v z) → a * ht x ≤ Real.log C + b * ht y + ht z
def auxDef_6416 : Prop := ∀ (ι : Type) [Fintype ι] (k : aux_sym_789) (x : ι → Q), FiniteDimensional ℚ k → AuxStruct101 k x →
  aux_sym_10349 (finrank ℚ k * ht (aux_sym_62 x)) fun v => ∀ i, v (x i) ≤ 1
def mvpolyIdealCardDef_3 : Prop := ∀ (ι : Type) [Fintype ι] (R : ℕ) (S : Set (MvPolynomial ι Q)), card ι ≤ R →
  (∀ P ∈ S, ∃ e ≤ R, P.IsHomogeneous e) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y = 0) →
    ∃ t ≤ aux_sym_8248 1 R, ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span S
def auxDef_6409 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (R δ β : ℕ) (F : Matrix κ (Fin δ → ι) Q)
  (G : Matrix μ (Fin β → ι) Q), card ι + δ + β ≤ R → (∀ y, G *ᵥ aux_sym_176 β y = 0 → F *ᵥ aux_sym_176 δ y = 0 → y = 0) → ∃ Δ ≠ 0,
    (∀ k, AuxStruct101 k (co F G) → Δ ∈ k) ∧ ∀ v : aux_sym_3574, v Δ ≤ wt v (aux_sym_8248 2 R) * aux_sym_225 v (co F G) ^ aux_sym_8248 2 R ∧ ∀ y ≠ 0, G *ᵥ aux_sym_176 β y = 0 →
      v Δ * aux_sym_225 v y ^ δ ≤ wt v (aux_sym_8248 2 R) * aux_sym_225 v (co F G) ^ aux_sym_8248 2 R * aux_sym_225 v (F *ᵥ aux_sym_176 δ y)
def aux_sym_556 : Prop := ∀ (α ι : Type) [Fintype ι] (k : aux_sym_789) (r : α → ι → Q), (∀ (s : Q ≃ₐ[k] Q) a, ∃ a', aux_sym_5591 (s ∘ r a) (r a')) →
  ∃ G : Matrix ι ι Q, (∀ i, AuxStruct101 k (G i)) ∧ (∀ p, (∀ a, p ⬝ᵥ r a = 0) ↔ p ∈ Submodule.span Q (Set.range G)) ∧
    ∀ H : ℝ, 0 ≤ H → (∀ a, ht (r a) ≤ H) → ∀ i, ht (aux_sym_62 (G i)) ≤ card ι * (H + card ι)
def auxDef_12405 : Prop := ∀ (α ι : Type) [Fintype ι] (k : aux_sym_789) (R : ℕ) (H : ℝ) (Y : α → ι → Q), FiniteDimensional ℚ k →
  card ι ≤ R → 0 ≤ H → (∀ a, AuxStruct101 k (Y a) ∧ ht (aux_sym_62 (Y a)) ≤ H) → aux_sym_10349 (finrank ℚ k * aux_sym_8248 1 R * (H + 1)) fun v => ∀ i j,
    (∀ a, (∀ l, v (Y a l) ≤ 1) → v (Y a i - Y a j) < 1) → ∀ y ∈ Submodule.span Q (Set.range Y), y ≠ 0 → v (y i - y j) < aux_sym_225 v y
def auxDef_12418 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (e : Q →+* ℂ) (S : Set (MvPolynomial (ι ⊕ κ) ℂ)),
  (∀ P ∈ S, ∃ n, P.IsHomogeneous n) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y ∘ Sum.inl = 0 ∨ y ∘ Sum.inr = 0 → y = 0) →
    ∃ C : ℝ, ∀ (a : ι → Q) (b : κ → Q) (s t : ℂ), s • (e ∘ a) ≠ 0 →
      (∀ P ∈ S, P.eval (Sum.elim (s • (e ∘ a)) (t • (e ∘ b))) = 0) → |ht a - ht b| ≤ C

def auxDef_9635 : Prop := ∀ (T : Type) [AddCommGroup T] (h : T → ℝ) (C : ℝ), (∀ a, 0 ≤ h a) →
  (∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) → aux_sym_5642 h ∧ ∀ a, |h a + h (-a) - 2 * aux_sym_7115 h a| ≤ 4 * C
def AuxNs300 : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ), auxDef_3417 q → (∀ (n : ℤ) a, q (n • a) = n ^ 2 * q a) ∧
  (∀ a b, IsOfFinAddOrder b → q (a + b) = q a) ∧ ∀ S n (t : ℝ), 0 ≤ t → (∀ a ∈ S, q a ≤ t) → ∀ a ∈ aux_sym_7815 S n, q a ≤ n ^ 2 * t
def auxDef_1838 : Prop := ∀ (T : Type) [AddCommGroup T] (U : Submodule Q (T → Q)) (Z S : Set T) (n : ℕ), FiniteDimensional Q U →
  finrank Q U ≤ n → (∀ b, ∃ E ⊆ (U : Set (T → Q)), ∀ a, a + b ∈ Z ↔ ∀ f ∈ E, f a = 0) → aux_sym_7815 S n ⊆ Z →
    (AddSubgroup.closure S : Set T) ⊆ Z
def cardDef_32 : Prop := ∀ (ι κ T : Type) [Fintype ι] [Fintype κ] [AddCommGroup T] (x : T → ι → Q) (y : T → κ → Q) L L' e e' p S,
  aux_decl_75 x L → aux_decl_75 y L' → (∀ a ∈ aux_sym_7815 S ((2 * e + 1) ^ card ι * (2 * e' + 1) ^ card κ), p ⬝ᵥ aux_sym_4751 (aux_sym_176 e (x a)) (aux_sym_176 e' (y a)) = 0) →
    ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ aux_sym_4751 (aux_sym_176 e (x a)) (aux_sym_176 e' (y a)) = 0
def auxDef_3369 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L, aux_decl_75 x L →
  (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = aux_decl_224 x Γ) ∧
    ∀ k, (∀ i, AuxStruct101 k (L i)) → ∀ a b, aux_sym_9773 k (x a) → aux_sym_9773 k (x b) → aux_sym_9773 k (x (a + b)) ∧ aux_sym_9773 k (x (a - b))
def auxDef_13919 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (v : aux_sym_3574) (n : ℕ) a b, aux_decl_75 x L →
  IsNonarchimedean v → aux_sym_8606 v x L → v n = 1 → n • (a - b) = 0 → AuxNs1940 v (x a) (x b) → aux_sym_5591 (x (a - b)) (x 0)
def AuxNs539 : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B : ℕ), auxDef_3417 q → {a | B * q a ≤ 1}.encard ≤ B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B ^ 3 * q a) ∧ ∀ (r t : ℕ) (Γ : AddSubgroup T), Module.rank ℤ Γ ≤ r →
    {a ∈ Γ | q a ≤ t}.encard ≤ (B * ((4 * B ^ 3 * t).sqrt + 1) ^ r : ℕ)
def auxDef_12682 : Prop := ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ), 0 < ε → M.IsSymm →
  (∀ n : Fin r → ℤ, n ≠ 0 → ε ≤ (fun i => (n i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n i : ℝ)) → ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧
    ∏ j, ((fun i => (n j i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n j i : ℝ)) ≤ r ^ r * M.det
def auxDef_9754 : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B r : ℕ) (P : Fin r → T), auxDef_3417 q → 0 < B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B * q a) → LinearIndependent ℤ P → 1 ≤ (B * r) ^ r * aux_decl_156 q P ∧
    ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * aux_decl_156 q P ∧ ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t}
def auxDef_10349 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ S : AddSubgroup E),
  DiscreteTopology Λ → Submodule.span ℝ (Λ : Set E) = ⊤ → Λ ≤ S → IsClosed (S : Set E) → ∃ (U : Submodule ℝ E) (N : ℕ), N ≠ 0 ∧
    (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧ U = Submodule.span ℝ (U ∩ Λ : Set E) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U
def auxDef_9049 : Prop := ∀ (g : ℕ) (p q b : (Fin g → ℂ) → ℂ), Differentiable ℂ p → Differentiable ℂ q → q ≠ 0 → Continuous b →
  (∀ z, ‖p z‖ ≤ ‖b z‖ * ‖q z‖) → ∃ r, Differentiable ℂ r ∧ p = r * q

def auxDef_229 : Prop := auxDef_13530 fun {ι _ _} _ _ _ k R β x ξ => ∃ (L : aux_sym_4778 ι) (G : Matrix (Fin β → ι) _ Q), AuxNs2290 k x ξ L G ∧ aux_sym_9773 k (x 0) ∧
  ∀ H, aux_sym_7179 ξ H → ht (co L G) ≤ aux_sym_8248 1 R * (H + 1)
def auxDef_9058 (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], aux_sym_789 → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) →
    aux_sym_4778 ι → ℝ → Prop) : Prop := auxDef_13530 fun {ι _ _} _ _ _ k R β x ξ =>
  ∀ (L : aux_sym_4778 ι) (G : Matrix (Fin β → ι) _ Q), AuxNs2290 k x ξ L G → P k R β x ξ L (ht (co L G))
def auxDef_10684 : Prop := auxDef_9058 fun _ R _ x _ _ H => aux_sym_5642 (ht ∘ x) ∧ ∀ a, ht (x a) ≤ aux_sym_7115 (ht ∘ x) a + aux_sym_8248 3 R * (H + 1)
def auxDef_9884 : Prop := auxDef_9058 fun k R _ x _ L H => aux_sym_10349 (finrank ℚ k * aux_sym_8248 3 R * (H + 1)) fun v => aux_sym_8606 v x L
def Lw (R d B : ℕ) : Prop := ∀ M β r, 1 ≤ M → M + 4 + β ≤ R → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs5267.Y.AuxNs462 K M 4 β r),
  finrank ℚ K ≤ d → f.aux_sym_7951 → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : AuxNs5267.Y.AuxNs462 K M 4 β r') (H : MvPolynomial (Fin (M + 1)) K),
    f.AuxNs39 u g ∧ (∃ e ≤ B, H.IsHomogeneous e) ∧ ¬ f.AuxNs6466 (H.map (algebraMap K _)) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.aux_sym_7508 x → H.eval x ≠ 0 → ∃ B' ≤ B, 1 + g.size ≤ B' * f.aux_decl_273 x
def auxDef_9967 : Prop := auxDef_9058 fun {ι _ _} _ _ _ k R β x ξ _ _ => ∀ d B, finrank ℚ k ≤ d → Lw R d B → ∃ (H : ℝ) (e : ℕ) (p : AuxStruct153 e ι),
  aux_sym_8668 β ξ H ∧ e ≤ B ∧ (∃ a, p ⬝ᵥ aux_sym_176 e (x a) ≠ 0) ∧ ∀ a, aux_sym_9773 k (x a) → p ⬝ᵥ aux_sym_176 e (x a) ≠ 0 → 1 + H ≤ d * B * aux_sym_7115 (ht ∘ x) a
def auxDef_8739 : Prop := AuxNs6005.aux_sym_270 → auxDef_13530 fun k R _ x _ =>
  {a | aux_sym_9773 k (x a) ∧ (ack 8 (R + finrank ℚ k) : ℕ) * aux_sym_7115 (ht ∘ x) a ≤ 1}.encard ≤ (ack 8 (R + finrank ℚ k) : ℕ)
def auxDef_3802 : Prop := auxDef_13530 fun _ R β _ ξ => ∀ H, aux_sym_8668 β ξ H → 0 ≤ H ∧ aux_sym_7179 ξ (aux_sym_8248 3 R * (H + 1))
def AuxStruct134 : Prop := auxDef_13530 fun {_ T _} _ _ _ k R _ x ξ => (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = aux_decl_224 x Γ) ∧
  ∀ d B S (t : ℝ), finrank ℚ k ≤ d → Lw R d B → 0 ≤ t → (∀ a ∈ S, aux_sym_9773 k (x a) ∧ aux_sym_7115 (ht ∘ x) a ≤ t) →
    (∀ b, b ∈ aux_decl_224 x (AddSubgroup.closure S)) → 1 ≤ (B + 2 * d) ^ aux_sym_8248 4 R * t ∧ aux_sym_7179 ξ ((B + 2 * d) ^ aux_sym_8248 4 R * t)
def algHomDef_153 : Prop := auxDef_13530 fun {ι T _} _ _ _ k R _ x ξ => ∀ (K : aux_sym_789) (G : Type) [AddCommGroup G] (ρ : (Q ≃ₐ[K] Q) → G ≃+ G) (ψ : G →+ T)
  (S : Set G) (t H : ℝ), Function.Injective ψ → 0 ≤ t → aux_sym_7179 ξ H → (∀ a ∈ S, (∀ s, ρ s a = a) ∧ aux_sym_9773 k (x (ψ a)) ∧ aux_sym_7115 (ht ∘ x) (ψ a) ≤ t) →
    aux_sym_10349 (finrank ℚ k ^ 3 * aux_sym_8248 5 R * (H + t + 1)) fun v => ∀ (s : Q ≃ₐ[K] Q) (n : ℕ) b, (∀ z, v z ≤ 1 → v (s z - z) < 1) → v n = 1 → n • b = 0 →
      b ∈ aux_decl_224 (fun a => aux_sym_4751 (x (ψ (ρ s a))) (s ∘ x (ψ a))) (AddSubgroup.closure S) → ρ s b = b
theorem aux_lem_4357 (h : AuxNs3535.auxDef_11444) (R d : ℕ) : Lw R d (ack 7 (R + d)) := fun M β r m l K _ _ f k p =>
  have n := ack_mono_right 7 (Nat.add_le_add l k)
  let ⟨r', u, g, H, a, ⟨e, b, b'⟩, c, c'⟩ := h M 4 β r m (by norm_num) K f p
  ⟨r', u, g, H, a, ⟨e, b.trans n, b'⟩, c, fun x x0 x1 aux_sym_9368 => ⟨_, n, c' x x0 x1 aux_sym_9368⟩⟩

end aux_sym_3085
