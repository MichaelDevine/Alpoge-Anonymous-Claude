import Proofs.NumberField.NumberFieldPlaceMvpoly25
import Proofs.NumberField.NumberFieldPlaceMvpoly24

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.V.AuxNs272 (aux_decl_954)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_4157 (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def auxDef_12480 {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def matrixDetLogDef {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F) (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ), (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F, C.det ≠ 0 →
      (∀ w, (∀ a, auxDef_12480 w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def aux_decl_136 {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : AuxNs455 σ r) (c : 𝓛.γ → F)

def auxDef_10386 (x v : σ ⊕ Fin r → F) : Prop := ∀ i, ∑ l, aux_sym_636 c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure aux_sym_6738 (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, aux_sym_636 c x (𝓛.ρ i) = 0
  aeval_fld_4 : aeval x (aux_sym_343 fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : mvpolyFinsetAevalDef_14 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, auxDef_10386 𝓛 c x (V i)
  aux_sym_1516 : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  aux_sym_8078 : ∀ k, auxDef_10386 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, aux_sym_636 c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def AuxNs143 {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def AuxNs285 {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, auxDef_10386 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ aux_sym_2211 m ≤ Λ ∧ (∀ w : FinitePlace F, AuxNs143 x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, AuxNs143 x A ν fun t => w t ≤ Real.exp Λ

def matrixCardDef_9 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) ∧ AuxNs285 𝓛 c x A ν Λ

def aux_sym_5042 {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F) (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : AuxNs4590 ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def aux_decl_310 (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def AuxNs3317 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : AuxNs455 σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → aux_sym_6738 𝓛 c x V A → AuxNs285 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (aux_sym_7889 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J → matrixDetLogDef x V (J / k) →
  let z := aux_sym_5042 ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (aux_sym_6518 : InfinitePlace F → AuxStruct121 σ s 𝓛.s r) (κ₁ : FinitePlace F → AuxStruct121 σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range aux_sym_6518 ∪ Set.range κ₁, κ.AuxNs315 z W) ∧
    (∀ (w : InfinitePlace F) i, w (aux_decl_310 u (aux_sym_6518 w).real ((aux_sym_6518 w).aux_sym_201 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (aux_decl_310 u (κ₁ w).real ((κ₁ w).aux_sym_201 z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ numberFieldPlaceLogDef_2 (fun κ : AuxStruct121 σ s 𝓛.s r => aux_decl_310 u κ.real (κ.aux_sym_5421 z D W l')) aux_sym_6518 κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def mvpolyMatrixIdealDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.AuxNs32 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → aux_sym_6738 𝓛 c₀ x V A →
  AuxNs285 𝓛 c₀ x A ν Λ → (∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) →
  (mvpolyDef_257 (G g) (G g * (aux_decl_136 c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : AuxNs400 γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), AuxNs91 (G g) 𝓜 I ∧ 𝒩.classes.AuxNs32 (G g) ∧
    AuxNs1139 I c ∧ (∀ k, ht (c k) ≤ G g * (aux_decl_136 c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), AuxNs1139 I c'' → aux_decl_954 𝓜 c'' T Θ v' →
      𝒩.AuxNs2627 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    aux_decl_954 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, ht (v f) ≤ G g * (aux_decl_136 c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = aux_sym_5042 ε x V A ν ∧
    ∀ κ : AuxStruct121 σ s 𝓛.s r, κ.AuxNs315 (aux_sym_5042 ε x V A ν) W → κ ∈ Set.range 𝒩.aux_sym_7565

def mvpolyCardSumDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : AuxNs455 σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.AuxNs32 g → aux_sym_6738 𝓛 c x V A → matrixCardDef_9 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (aux_decl_136 c + Λ + numberFieldFinrankLogDef_10 (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J → matrixDetLogDef x V (J / k) →
    mvpolyDef_257 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def auxDef_12697 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s → 𝓛.AuxNs32 (2 ^ 2 ^ L) →
  aux_sym_6738 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ auxDef_4408 K k L : ℕ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ 2 ^ auxDef_4408 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → matrixDetLogDef x V (J / k) → mvpolyDef_257 (2 ^ 2 ^ auxDef_4408 K k L) (J / (Q + 1)) (x ∘ .inl)

def auxDef_3755 : Prop := AuxNs6724 → numberFieldPlaceFinrankDef_26 → AuxNs3317
def auxDef_1115 : Prop := AuxNs3435 → auxDef_8382 → ∀ a G G', AuxNs391.AuxNs57 a G G' → numberFieldMvpolyFinsetDef_5 a G → mvpolyMatrixIdealDef_5 a G'
def auxDef_8041 : Prop := numberFieldDef_42 → auxDef_8382 → AuxNs3317 → mvpolyIdealPrimeDef_10 → ∀ a G G', AuxNs391.AuxNs57 a G G' →
  mvpolyMatrixIdealDef_5 a G → numberFieldPlaceFinrankDef_51 a G → mvpolyCardSumDef a G'
def AuxNs3470 : Prop := numberFieldDef_42 → auxDef_8382 → (∀ a, mvpolyCardSumDef a (aux_sym_217 a 8)) → auxDef_12697

end aux_sym_5167.AuxNs108
