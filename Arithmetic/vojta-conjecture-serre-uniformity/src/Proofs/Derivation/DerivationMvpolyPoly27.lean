module
public import Proofs.Matrix.MatrixDetLinIndep6
public import Proofs.NumberField.NumberFieldMvpolyPoly31
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open aux_sym_5167.V.AuxNs1934 (AuxNs245)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef AuxNs5252)
open Fintype (card)

def size (L : ℕ) : ℕ := 2 ^ 2 ^ L

def aux_sym_4185 (a k : ℕ) : ℕ := (1000 * (a + 1)) ^ k

def AuxNs302 (X L : ℕ) {σ K : Type} [CommRing K] (y : σ → K) (f : K) : Prop :=
  ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ aux_sym_270 X (size L) P ∧ aeval (fun o : Option σ => o.elim f y) P = 0

structure Germ (F : Type) [Field F] : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis ℚ T
  D : Fin s → Derivation ℚ K K
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
  z : AuxStruct13 K F
  isLocal : AuxNs245 z
  aux_sym_4111 : Subfield.closure (z.A : Set K) = ⊤
  mem : ∀ i, T i ∈ z.A

attribute [instance] Germ.field Germ.charZero

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def aux_sym_8954 (X L : ℕ) (f : 𝒢.K) : Prop := f ∈ 𝒢.z.A ∧ AuxNs302 X L 𝒢.T f

def aux_sym_311 (X L : ℕ) {κ : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  LinearIndependent 𝒢.K v ∧ ∀ a i, 𝒢.aux_sym_8954 X L (v a (𝒢.T i))

def AuxNs74 (X L : ℕ) {κ β : Type} [Fintype κ] [Fintype β] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop := 𝒢.aux_sym_311 X L (Sum.elim v u) ∧ card κ + card β = 𝒢.s

def aux_sym_6674 {κ ι : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) : Matrix κ ι F :=
  Matrix.of fun a l => 𝒢.z.val (v a (f l))

def AuxNs1374 (a X L k : ℕ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 2 ≤ X ∧
  ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → aux_sym_270 X (size (L + aux_sym_4185 a k)) H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def aux_decl_607 (a X L L' : ℕ) (J : ℝ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 0 < L ∧ 2 ≤ X ∧
  ∃ m : ℕ, ((m + 2) ^ size L' : ℕ) * Real.log X ≤ J ∧
    ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → aux_sym_5167.AuxNs296 (size L') m J H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def AuxNs220 (a X L : ℕ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  card ι ≤ a ∧ ∀ l, 𝒢.aux_sym_8954 X L (f l) ∧ 𝒢.z.val (f l) ≠ 0

def AuxNs345 (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  𝒢.AuxNs220 a X L f ∧ ∑ l, logHeight₁ (𝒢.z.val (f l)) ≤ a * J

structure AuxNs447 {F' : Type} [Field F'] [Algebra F F'] (𝒢' : Germ F') where
  j : 𝒢.K →+* 𝒢'.K
  e : Fin 𝒢.s ↪ Fin 𝒢'.s
  coord : ∀ i, 𝒢'.T (e i) = j (𝒢.T i)
  val : ∀ x ∈ 𝒢.z.A, j x ∈ 𝒢'.z.A ∧ 𝒢'.z.val (j x) = algebraMap F F' (𝒢.z.val x)
  deriv : ∀ x, (∀ i, 𝒢'.D (e i) (j x) = j (𝒢.D i x)) ∧ ∀ k ∉ Set.range e, 𝒢'.D k (j x) = 0
end Germ

def mvpolyFinsetCardDef_13 : Prop := ∀ (a X L : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (h : MvPolynomial ι ℤ) (x : ι → K), card ι ≤ 2 ^ (a + 2) → a ≤ L → 2 ≤ X →
  (∀ i, aux_sym_270 X (size L) (ρ i)) → aux_sym_270 X (size L) h → mvpolyFinsetAevalDef_14 T ρ x →
    AuxNs302 X (L + 900 * (a + 1)) (fun t : T => x t) (aeval x h)

def cardAevalDef : Prop := ∀ (a X L s : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Fin s → K) (y : ι → K),
  IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, AuxNs302 X L T (y l)) →
    (∀ P, aux_sym_270 X (size L) P → AuxNs302 X (L + aux_sym_4185 a 1) T (aeval y P)) ∧ ∀ f, AuxNs302 X L T f → AlgebraicIndependent ℚ y →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f → AuxNs302 X (L + aux_sym_4185 a 1) y f

def mvpolyPolyCardDef : Prop := ∀ (a X L s : ℕ) (K μ : Type) [Field K] [CharZero K] [Fintype μ] (T : Fin s → K) (y : μ → K)
  (b : K), IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, AuxNs302 X L T (y m)) → AuxNs302 X L T b →
  IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → ∃ (P : Polynomial (MvPolynomial μ ℤ)) (N : ℕ), 0 < N ∧
    P.leadingCoeff = C (N : ℤ) ∧ aux_sym_10678.AuxNs6472.AuxNs6277 X (size (L + aux_sym_4185 a 3)) P ∧ P.eval₂ (aeval y).toRingHom b = 0

def derivationMvpolyLogDef : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.aux_sym_8954 X L f → 𝒢.aux_sym_8954 X' L' f) ∧ (2 ≤ X → 𝒢.aux_sym_311 X L 𝒢.D ∧ ∀ i, 𝒢.aux_sym_8954 X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a →
    (∀ l, 𝒢.aux_sym_8954 X L (y l)) → aux_sym_270 X (size L) P → 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (aeval y P)) ∧
  (∀ f, 𝒢.AuxNs1374 a X L 0 → 𝒢.aux_sym_8954 X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.aux_sym_8954 X (L + 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.AuxNs1374 a X L 2 → 𝒢.aux_sym_8954 X L f → (∀ i, 𝒢.aux_sym_8954 X L (v (𝒢.T i))) →
    𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (v f)) ∧
  ∀ L' J, 𝒢.aux_decl_607 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧ ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ →
    (L₁' ≤ L' → 𝒢.aux_decl_607 a₁ X L₁ L₁' J) ∧ (∀ k, L₁ + aux_sym_4185 a₁ k ≤ L' → 𝒢.AuxNs1374 a₁ X L₁ k) ∧
    ∀ k, L₁ + aux_sym_4185 a₁ k < L' → 𝒢.AuxNs1374 a₁ (X ^ 2 ^ size L₁) L₁ k

def sumDef_148 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ), 𝒢.AuxNs1374 a X L 2 →
  (∀ (μ ν : Type) [Fintype μ] [Fintype ν] (M : Matrix μ ν 𝒢.K), card ν ≤ a → (∀ i j, 𝒢.aux_sym_8954 X L (M i j)) →
    (M.map 𝒢.z.val).rank = M.rank) ∧
  (∀ (μ : Type) [Fintype μ] [DecidableEq μ] (M : Matrix μ μ 𝒢.K), card μ ≤ a → (∀ i j, 𝒢.aux_sym_8954 X L (M i j)) →
    𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) M.det ∧ (∀ i j, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (M⁻¹ i j)) ∧ M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹) ∧
  ∀ (κ : Type) [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.aux_sym_311 X L v → card κ ≤ 𝒢.s ∧
    (∀ c : κ → 𝒢.K, (∀ i, 𝒢.aux_sym_8954 X L ((∑ b, c b • v b) (𝒢.T i))) → ∀ b, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (c b)) ∧
    ∀ (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K), (∀ m i, 𝒢.aux_sym_8954 X L (A m i)) → (∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.aux_sym_311 X (L + aux_sym_4185 a 2) (Sum.elim v u) ∧ ∀ d : Derivation ℚ 𝒢.K 𝒢.K,
        d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔ ∀ m, ∑ i, A m i * d (𝒢.T i) = 0

def derivationMatrixDetDef : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (t : κ → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.AuxNs1374 a X L 3 → 𝒢.AuxNs220 a X L t → 𝒢.aux_sym_311 X L v →
  aux_sym_7846 v t ≠ 0 → ∃ P : Matrix κ κ 𝒢.K, let v' := fun i => ∑ b, P i b • v b
    (∀ i b, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3) (P i b)) ∧ P.map 𝒢.z.val = (matrixDef_211 (𝒢.z.val ∘ t) (𝒢.aux_sym_6674 v t) id)⁻¹ ∧
    (matrixDef_211 (𝒢.z.val ∘ t) (𝒢.aux_sym_6674 v t) id).det ≠ 0 ∧ 𝒢.aux_sym_311 X (L + aux_sym_4185 a 3) v' ∧
    (∀ i k, v' i (t k) = if i = k then t k else 0) ∧
    (derivationSubmoduleDef (Submodule.span 𝒢.K (Set.range v)) → ∀ i k, ⁅v' i, v' k⁆ = 0)

def auxDef_230 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (β : Type) [Fintype β] (y : β → 𝒢.K),
  (AlgebraicIndependent ℚ y ↔ LinearIndependent 𝒢.K fun b i => 𝒢.D i (y b)) ∧ ∀ (a X L : ℕ) (f : 𝒢.K),
    𝒢.AuxNs1374 a X L 2 → AlgebraicIndependent ℚ y → (∀ b, 𝒢.aux_sym_8954 X L (y b)) → 𝒢.aux_sym_8954 X L f →
    (∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0) → ∃ P : MvPolynomial (Option β) ℤ,
      aux_sym_270 X (size (L + aux_sym_4185 a 2)) P ∧ aeval (fun o : Option β => o.elim f y) P = 0 ∧
        aeval (fun o : Option β => 𝒢.z.val (o.elim f y)) (pderiv none P) ≠ 0

def cardDef_125 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L d : ℕ) (μ : Type) [Fintype μ]
  (y : μ → 𝒢.K) (b : 𝒢.K) (w : AbsoluteValue F ℝ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, 𝒢.aux_sym_8954 X L (y m)) →
  𝒢.aux_sym_8954 X L b → IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → (∀ n : ℕ, n ≠ 0 → 1 ≤ w n * n ^ d) →
  (∀ m, w (𝒢.z.val (y m)) ≤ 1) → w (𝒢.z.val b) ≤ X ^ ((d + 1) * size (L + aux_sym_4185 a 4))

def mvpolyAlgHomFinsetDef_7 : Prop := ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (a X L : ℕ)
  (π τ : Type) [Fintype π] [Fintype τ] (p : π → 𝒢.K) (U : Finset τ) (ρ : τ → MvPolynomial (π ⊕ τ) ℤ) (ω : τ → F),
  𝒢.s ≤ a → a ≤ L → 2 ≤ X → card π + card τ ≤ 2 ^ a → (∀ k, 𝒢.aux_sym_8954 X L (p k)) → (∀ i, aux_sym_270 X (size L) (ρ i)) →
  mvpolyFinsetAevalDef_14 U (fun i => subst (fun k => algebraMap F₀ F (𝒢.z.val (p k))) (ρ i)) ω →
    ∃ (𝒢' : Germ F) (ε : 𝒢.AuxNs447 𝒢') (c : τ → 𝒢'.K) (e : Fin 𝒢.s ⊕ U ≃ Fin 𝒢'.s),
      (∀ i, 𝒢'.aux_sym_8954 X (L + aux_sym_4185 a 1) (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧ (∀ i, e (.inl i) = ε.e i) ∧
      (∀ i, 𝒢'.T (e (.inr i)) = c i) ∧ ∀ i ∉ U, aeval (Sum.elim (ε.j ∘ p) c) (ρ i) = 0

def auxDef_78 : Prop := ∀ (𝒢 : Germ ℚ) (a X L A : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), 𝒢.s + card τ ≤ a →
  aux_sym_4185 a 3 ≤ A → 𝒢.aux_decl_607 a X L (A ^ (2 * card τ + 2) * L) J →
    ∃ (𝒢' : Germ ℚ) (ε : 𝒢.AuxNs447 𝒢') (c : τ → 𝒢'.K) (X' L' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' ≤ A ^ (2 * card τ + 1) * L ∧
      𝒢'.s ≤ 𝒢.s + card τ ∧ (∀ i, 𝒢'.aux_sym_8954 X' L' (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧
      (∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) ∧ 𝒢'.aux_decl_607 a X' L' (A * L') J

def auxDef_10347 : Prop := (∀ (F₀ F : Type) [Field F₀] [Field F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
    (ε : 𝒢.AuxNs447 𝒢') (X L : ℕ) f, 𝒢.aux_sym_8954 X L f → 𝒢'.aux_sym_8954 X L (ε.j f)) ∧
  ∃ 𝒢 : Germ ℚ, 𝒢.s = 0 ∧ ∀ a L L' (J : ℝ), a ≤ L → 0 < L → (2 ^ size L' : ℕ) ≤ J → 𝒢.aux_decl_607 a 2 L L' J

def AuxNs207 : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < a → 𝒢.aux_decl_607 a X L (aux_sym_4185 a 9 * L) J →
  𝒢.AuxNs345 a X L J f → 𝒢.AuxNs74 X L v u → (∀ i l, v i (f l) = 0) → LinearIndependent ℚ (𝒢.aux_sym_6674 u f).row →
    ¬ AuxNs6593 (𝒢.z.val ∘ f) (matrixDef_95 ι) (𝒢.aux_sym_6674 u f) (J / a)

def AuxNs5085 : Prop := AuxNs391.auxDef_8382 → (∀ a, AuxNs391.AuxNs5243 a (AuxNs391.aux_sym_6031 a)^[81]) → mvpolyFinsetCardDef_13
def AuxNs2816 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → mvpolyFinsetCardDef_13 → cardAevalDef
def auxDef_12382 : Prop := AuxNs5957.intermediateFieldDerivationDef_13 → cardAevalDef → derivationMvpolyLogDef
def auxDef_13148 : Prop := derivationMvpolyLogDef → sumDef_148
def AuxNs2316 : Prop := derivationMvpolyLogDef → sumDef_148 → derivationMatrixDetDef
def AuxNs5993 : Prop := auxDef_12438 → cardAevalDef → derivationMvpolyLogDef → auxDef_230
def AuxNs839 : Prop := AuxNs391.auxDef_8382 → (∀ a, AuxNs391.auxDef_13261 a (AuxNs391.aux_sym_6031 a)^[81]) → cardAevalDef →
  mvpolyPolyCardDef
def AuxNs1339 : Prop := mvpolyPolyCardDef → cardDef_125
def AuxNs5849 : Prop := intermediateFieldMvpolyAlgHomDef → auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → mvpolyFinsetCardDef_13 → mvpolyAlgHomFinsetDef_7
def auxDef_2532 : Prop := AuxNs5252 → derivationMvpolyLogDef → mvpolyAlgHomFinsetDef_7 → auxDef_78
def auxDef_2343 : Prop := One.auxDef_12697 → matrixDetDef_27 → derivationMvpolyLogDef → sumDef_148 → auxDef_230 → AuxNs207

end aux_sym_5167.V.AuxNs1303
