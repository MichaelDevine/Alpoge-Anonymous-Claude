import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set
open AuxNs5946 (aux_sym_7787)
section aux_sym_4681
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def aux_decl_357 (D : κ → R → R) (f : Option κ → R) : R := (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det
variable (Ω) in
def aux_sym_251 (x : ι → R) : Submodule Ω R := span Ω (range x)
variable (Ω) in
def aux_sym_9497 (D : κ → R → R) (x : ι → R) : Submodule Ω R := aux_sym_251 Ω fun J : Option κ → ι => aux_decl_357 D (x ∘ J)
variable (Ω) in
structure aux_sym_6412 (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) : Prop where
  mem : insert 1 (range y) ⊆ range x
  top : adjoin Ω (range x) = ⊤
  ne : θ ≠ 0
  pos : 0 < e
  cert : span Ω {θ} * aux_sym_251 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ aux_sym_9497 Ω D x ^ e * aux_sym_251 Ω x ^ N
variable (Ω) in
def aux_sym_5458 (D : κ → R → R) (x : ι → R) (θ : R) (a w : ℕ) : Submodule Ω R := span Ω {θ ^ a} * aux_sym_9497 Ω D x ^ w * aux_sym_251 Ω x ^ (a - w * (Fintype.card κ + 1))
def AuxNs423 (δ : τ → R → R) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (ρ : ℕ) : Prop :=
  ∀ i < ρ, ∀ v ∈ V, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I]
def Z (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) : τ ⊕ I × κ → L := Sum.elim (algebraMap Ω L ∘ t) fun p => ι p.1 (y p.2)
variable (k) in
def aux_sym_8606 [Algebra k L] (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, AuxStruct153 (k := k) (Z t y ι) D → AuxStruct77 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
variable {r : ℕ} (ψ : Fin r → R) {Λ : Type} [Fintype Λ] (j : Λ × Fin r → R →ₐ[Ω] L)
def aux_sym_1028 : L := ∏ l, (Matrix.of fun a b => j (l, a) (ψ b)).det
variable (k) in
def Φ [Algebra k L] : IntermediateField k L := adjoin k (range fun π : Equiv.Perm (Λ × Fin r) => aux_sym_1028 ψ (j ∘ π) / aux_sym_1028 ψ j)
variable (Ω) in
def auxDef_6619 : Prop := 0 < r ∧ LinearIndependent Ω ψ ∧ adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤
end aux_sym_4681
def auxDef_9744 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, AuxNs15 k Ω → IsTranscendenceBasis k t → AuxStruct153 y D → AuxNs360 Ω R → auxDef_13048 Ω R → p Ω R τ κ t y D
def auxDef_3532 (k Ω R I : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Fintype I]
    (p : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] ι, AuxNs216 ι → p L ι
def auxDef_2177 (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k], p k

def auxDef_11663 : Prop := auxDef_8161 fun Ω R _ _ _ _ _ _ y D => auxDef_13048 Ω R → ∃ (M : ℕ) (x : Fin M → R) (θ : R) (e N : ℕ), aux_sym_6412 Ω y (D ·) x θ e N
def cardDef_131 : Prop := auxDef_8161 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, aux_sym_6412 Ω y (D ·) x θ e N → auxDef_13048 Ω R ∧
  ∀ a w, w * (Fintype.card κ + 1) ≤ a → ∀ g ∈ aux_sym_5458 Ω (D ·) x θ a w, AuxStruct77 D (e * a + w) (fun _ => 1) g
def auxDef_2292 : Prop := auxDef_11663 → cardDef_131 → auxDef_12162 → auxDef_10264 → auxDef_2625 → auxDef_13854 → AuxNs5791
def cardProdDef : Prop := auxDef_2177 fun k _ => auxDef_9744 k fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ M (x : Fin M → R) θ e N, aux_sym_6412 Ω y (D ·) x θ e N → ∀ a w, w * (Fintype.card κ + 1) ≤ a →
  ∀ U ≤ aux_sym_5458 Ω (D ·) x θ a w, ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), aux_sym_251 Ω g = U ∧ range t ⊆ range b ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, auxDef_3532 k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, aux_sym_8606 k t y ι (e * a + w) c b (∏ i, ι i (g (J i)))
def auxDef_5734 : Prop := auxDef_8161 fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (x : ι → R), ∃ δ ≠ 0, ∃ (c n : ℕ) (μ : Fin n → R), ∀ m a g,
  AuxStruct77 D m (fun O => ht x O ^ a) g → δ ^ (m + a + 1) * g ∈ span Ω (insert 1 (range y)) ^ (c * (m + a + 1)) * aux_sym_251 Ω μ
def auxDef_1838 : Prop := auxDef_8161 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, aux_sym_6412 Ω y (D ·) x θ e N → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) m ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → 0 < m → ∃ (l : ℕ) (K : ℕ → Submodule Ω R), ρ * (Fintype.card κ + 1) ≤ l ∧ AuxNs423 (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ aux_sym_5458 Ω (D ·) x θ (m * l) (i * m)) ∧ ∃ d ∈ aux_sym_251 Ω x ^ (m * l), d ≠ 0 ∧ θ ^ (m * l) * d ∈ K 0
def mvpolyOptionAevalDef_16 : Prop := auxDef_8161 fun Ω R κ _ _ _ _ _ _ D => ∀ M (x : Fin M → R) l (J : Option κ → Fin M), aux_decl_357 (D ·) (x ∘ J) ≠ 0 → ∀ d ∈ aux_sym_251 Ω x ^ l, d ≠ 0 →
  ∃ l', ∃ d' ∈ aux_sym_251 Ω x ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ J) P

def aux_sym_5368 : Prop := auxDef_9744 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), auxDef_6619 Ω ψ ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), auxDef_3532 aux_sym_7787 Ω R (Λ × Fin r) fun _ _ _ _ _ ι => aux_sym_8606 aux_sym_7787 t y ι m c b (g • aux_sym_1028 ψ ι)
def prodDef_3 (k : Type) [Field k] : Prop := auxDef_9744 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, AuxStruct77 D m (fun _ => 1) (ψ i)) ∧
  ∀ n, auxDef_3532 k Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, aux_sym_8606 k t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
def auxDef_13956 : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra aux_sym_7787 Ω] [Algebra Ω L] [Algebra aux_sym_7787 L] [IsScalarTower aux_sym_7787 Ω L] [Algebra aux_sym_7787 S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), AuxNs15 aux_sym_7787 L →
  IsTranscendenceBasis aux_sym_7787 t → aux_sym_2744 aux_sym_7787 O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : aux_sym_7787, ∃ h, φ ⟨algebraMap aux_sym_7787 L c, h⟩ = algebraMap aux_sym_7787 S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  auxDef_13048 (adjoin aux_sym_7787 (range s)) S → auxDef_13048 Ω L

def auxDef_13449 : Prop := auxDef_8161 fun k L σ _ _ _ _ _ z D => ∀ (O : ValuationSubring L) i π D', aux_sym_2744 k O z i → AuxNs2909 O π → AuxStruct153 (k := k) (Function.update z i π) D' →
  (∃ e : ℕ, 0 < e ∧ O.valuation (aux_sym_7980 D' z * π / z i - e) < 1) ∧ ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S) Δ, IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨z j.1, h⟩ = w j) → AuxStruct153 (k := k) w Δ → ∀ j (f : O), ∃ h, φ ⟨D j.1 f, h⟩ = Δ j (φ f)
def auxDef_13447 : Prop := prodDef_3 aux_sym_7787 → ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F], AuxNs15 aux_sym_7787 F → prodDef_3 F
def ringHomAlgHomComapDef_2 : Prop := auxDef_2177 fun k _ => auxDef_9744 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ (O : ValuationSubring R) i₀, aux_sym_2744 k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) →
  ∀ n, auxDef_3532 k Ω R (Fin (n + 1)) fun L _ _ _ _ ι => let T := {O' : ValuationSubring L | aux_sym_2744 k O' (Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
    (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
    (AuxNs2909 O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, AuxStruct153 (k := k) (Z t y ι) D → ∀ a, AuxNs5301 (D a) O' univ)
def auxDef_1272 : Prop := auxDef_2177 fun k _ => prodDef_3 k → auxDef_9744 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => auxDef_13048 k Ω → auxDef_13048 k R
def auxDef_4855 : Prop := auxDef_12162 → auxDef_6731 → AuxNs5791 → (∀ (F : Type) [Field F] [Algebra aux_sym_7787 F], AuxNs15 aux_sym_7787 F → prodDef_3 F) → auxDef_1272 → auxDef_6544
def auxDef_3007 (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (r : ℕ), (Fin r → R) → Prop) : Prop :=
  AuxNs6835 fun k Ω R _ _ _ _ _ _ => AuxNs15 Ω R → AuxNs360 Ω R → ∀ r ψ, auxDef_6619 Ω ψ → p k Ω R r ψ
def auxDef_3520 : Prop := auxDef_3007 fun k Ω R _ _ _ _ _ r ψ => ∀ (Λ : Type) [Fintype Λ], auxDef_3532 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => aux_sym_1028 ψ ι ≠ 0 ∧
  (∀ (Λ' : Type) [Fintype Λ'] (e : Λ' × Fin r ↪ Λ × Fin r), Φ k ψ (ι ∘ e) ≤ Φ k ψ ι) ∧ (4 ≤ Fintype.card Λ → ∀ e : Option (Fin r) ↪ Λ × Fin r,
    ∃ A : Matrix (Fin r) (Fin r) L, A.det ≠ 0 ∧ (∀ a b, A a b ∈ ⨆ i, (ι (e i)).fieldRange) ∧ ∀ z, ∃ (c : L) (ν : Fin r → L), (∀ a, ν a ∈ Φ k ψ ι) ∧ ι z ∘ ψ = c • A.mulVec ν)
def auxDef_11238 : Prop := auxDef_3007 fun k Ω R _ _ _ _ _ r ψ => auxDef_13048 Ω R → ∃ s₀, ∀ s ≥ s₀, auxDef_3532 k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
  Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L
def intermediateFieldDef_72 : Prop := auxDef_9744 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∃ n > 0, auxDef_3532 aux_sym_7787 Ω R (Fin n) fun L _ _ _ _ _ =>
  ∃ W : IntermediateField aux_sym_7787 L, auxDef_13048 aux_sym_7787 W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def auxDef_11421 : Prop := auxDef_12162 → cardDef_144 → auxDef_3761 → auxDef_12860 → auxDef_2625 → auxDef_13854 → auxDef_3520 → auxDef_11238 → aux_sym_5368 → intermediateFieldDef_72
def auxDef_8082 : Prop := auxDef_12162 → auxDef_6731 → AuxNs5791 → auxDef_5391 → auxDef_12860 → auxDef_10406 → AuxNs6879 → intermediateFieldDef_72 → intermediateFieldAlgHomDef_16
def auxDef_13925 : Prop := ringHomAlgHomProdDef → auxDef_6731 → AuxNs5791 → auxDef_13956 → intermediateFieldRingHomAlgHomDef_2

def aux_sym_4553 : Prop := ∀ (W : Type) [Field W] [CharZero W], auxDef_13048 ℚ W → aux_sym_7939 ℚ W → Algebra.IsAlgebraic ℚ W
def intermediateFieldDef_29 : Prop := auxDef_959 fun Ω R _ _ _ => ∀ [CharZero Ω], aux_sym_7939 ℚ Ω → aux_sym_7939 Ω R → AuxNs360 Ω R ∧ ∀ C : IntermediateField Ω R, auxDef_13048 Ω C → C = ⊥
def auxDef_4949 : Prop := ∀ (L ι ν μ : Type) [Field L] [Algebra aux_sym_7787 L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ aux_sym_407 aux_sym_7787 c,
  ∀ (c' : ι → aux_sym_7787) (L' : Type) [Field L'] [Algebra aux_sym_7787 L'] (aux_sym_444 : ν → L'), s ∉ aux_sym_407 aux_sym_7787 c' → aux_sym_407 aux_sym_7787 (Sum.elim c ξ) ≤ aux_sym_407 aux_sym_7787 (Sum.elim (algebraMap _ L' ∘ c') aux_sym_444) →
    (∀ x : ν → aux_sym_7787, aux_sym_407 aux_sym_7787 (Sum.elim c ξ) ≤ aux_sym_407 aux_sym_7787 (Sum.elim c' x) → aux_sym_407 aux_sym_7787 aux_sym_444 ≤ aux_sym_407 aux_sym_7787 x) → auxDef_13048 aux_sym_7787 (adjoin aux_sym_7787 (range (aux_sym_444 ∘ e))) →
    auxDef_13048 (adjoin aux_sym_7787 (range c)) (adjoin (adjoin aux_sym_7787 (range c)) (range (ξ ∘ e)))
def auxDef_4071 : Prop := auxDef_6731 → AuxNs6879 → intermediateFieldDef_29 → auxDef_4949 → auxDef_122
def auxDef_3335 : Prop := ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → aux_sym_7787), AuxNs200 δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, AuxNs5946.auxDef_7465 X Z ∧ AuxNs200 B Z
def auxDef_10081 : Prop := auxDef_3335 → auxDef_122 → aux_sym_280
def AuxNs539 : Prop := aux_sym_280 → AuxNs20
def auxDef_313 : Prop := GT.auxDef_56 → auxDef_6731 → AuxNs20 → AuxNs5871
end aux_sym_9017
