import Proofs.NumberField.NumberFieldPlaceMvpoly126
import Proofs.Topology.PrimeFilterLog
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs13
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs12
import Proofs.NumberField.NumberFieldPlaceMvpoly129

noncomputable section
namespace aux_sym_4781.AuxNs3157
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs1934 _root_.aux_sym_4157 NumberField MvPolynomial Module Matrix aux_sym_5167.V.aux_sym_7037
  AuxNs2616
open AuxNs2616.aux_sym_66 (aux_sym_195)
open Fintype (card)

def AuxNs245 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def auxDef_12161 (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K)
    (z : aux_sym_5167.V.AuxStruct13 K F) : Prop :=
  ∀ f, aux_sym_9536 e y f → f ∈ z.A

structure AuxStruct121 : Type 1 extends IntermediateFieldDerivationStruct where
  γ : Type
  ι : Type
  [h_step_37851 : Fintype γ]
  [h_step_49356 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : aux_sym_5167.V.AuxStruct13 K ℚ
  isLocal : AuxNs245 z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] AuxStruct121.h_step_37851 AuxStruct121.h_step_49356

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def aux_sym_127 (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace AuxStruct121
variable (X : AuxStruct121)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def AuxNs32 (g : ℕ) : Prop :=
  AuxNs508.Field.CardStruct2 g X.toIntermediateFieldDerivationStruct X.y X.c X.w

def aux_sym_7257 (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i,
    ht (X.z.val (X.T i)) ≤ g * J

def AuxNs296 (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def AuxNs995 (e : ℕ) (r : ℝ) : Prop := aux_sym_6190 e (X.z.val ∘ X.y) ∨ mvpolyDef_267 e r (X.z.val
    ∘ X.T)

def aux_decl_607 (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.AuxNs32 g ∧ X.aux_sym_7257 g J ∧ ∃ g' ≥ g, X.AuxNs296 (G g') J ∧ ¬ X.AuxNs995 (G g) (J / (g' + 1))

def AuxNs1374 (g e : ℕ) (J : ℝ) : Prop := X.AuxNs32 g ∧ X.aux_sym_7257 g J ∧ X.AuxNs296 e J ∧ auxDef_12161 e X.y X.z

def AuxNs2493 (g : ℕ) (Φ : Finset X.K) : Prop :=
  aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 +
      (X.T i)⁻¹ ∈ Φ

def AuxNs670 (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, aux_sym_9536 g X.y (v a (X.T i))

def derivationSubmoduleDef_10 (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.AuxNs670 g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def aux_sym_9047 (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → AuxNs2616.aux_sym_5179 w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ :=
    fun a => X.z.val (v a f / f)

open Classical in
def finsetOptionDef_6 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  AuxNs2616.aux_sym_219 (AuxNs2616.aux_sym_66.aux_sym_195 w)
      fun f : Φ => if X.aux_sym_9047 E w f then X.row v f else 0

def aux_sym_10069 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.finsetOptionDef_6 E Φ v w)

def aux_sym_5624 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.aux_sym_10069 E Φ X.D - X.aux_sym_10069 E Φ v

def derivationMatrixDetDef_15 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.aux_sym_9047 E w f → ∀ a, AuxNs2616.aux_sym_5179 w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def derivationFinsetSumDef_2 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k) ∧ AuxNs2616.aux_sym_5179 w (c k) ≤ bound (-Λ) w) ∧ aux_sym_10671 v
        f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def derivationDef_68 (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧
    (∀ k, aux_sym_9536 g X.y (t k)) ∧ ∀ a k, v a (t k) = 0

structure AuxNs447 (X X' : AuxStruct121) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, aux_sym_9536 g X.y x → aux_sym_9536 g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def AuxNs447.derivationDef_22 {X X' : AuxStruct121} (ε : AuxNs447 X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K,
    (∀ x ∈ X'.κ, u x = 0) → (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def auxDef_9139 (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : AuxStruct121) (ε : AuxNs447 X X') (g₁ : ℕ), ε.derivationDef_22 ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.aux_decl_607 G g₁ J
end AuxStruct121

variable (G G' : ℕ → ℕ)

def auxDef_9063 : Prop := ∀ (G G' : ℕ → ℕ) (X : AuxStruct121) (g g₁ k : ℕ) (J : ℝ), aux_sym_8606 G → g ≤ g₁ → g₁ ≤
  G^[k] g → (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.aux_decl_607 G' g J → X.aux_decl_607 G g₁ J

def AuxNs1781 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (J : ℝ), (X.aux_decl_607 G g J → X.AuxNs1374 g g J) ∧
  (X.AuxNs1374 g (G g) J → ∀ f, aux_sym_9536 g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g *
      J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def _root_.aux_sym_5167.V.AuxNs1934.auxDef_78 : Prop :=
  ∀ (X : AuxStruct121) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.aux_decl_607 G' g J → X.auxDef_9139 G ω g (G' g) J

def AuxNs6074 : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.AuxNs1374 g (G g) J → X.AuxNs2493 g Φ → X.AuxNs670 g v →
    X.derivationFinsetSumDef_2 E Φ v Λ ∨ X.derivationMatrixDetDef_15 E Φ v (Λ + G g)

def derivationFinsetDef_5 : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.AuxNs1374 g (G g) J → X.AuxNs2493 g Φ → X.AuxNs2493 g Φ' →
    Φ ⊆ Φ' → X.AuxNs670 g v → X.aux_sym_5624 E Φ v ≤ X.aux_sym_5624 E Φ' v + G g

def derivationFinsetDef_4 : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.aux_decl_607 G' g J → X.AuxNs2493 g Φ → X.derivationSubmoduleDef_10 g v →
    -(g * J) ≤ Λ → X.derivationFinsetSumDef_2 E Φ v Λ →
      ∃ (X' : AuxStruct121) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), r' < r ∧
        g ≤ g₁ ∧ X'.aux_decl_607 G g₁ J ∧ X'.AuxNs2493 g₁ Φ' ∧ X'.derivationSubmoduleDef_10 g₁ v' ∧
            X.aux_sym_5624 E Φ v + min Λ (r * Λ) ≤ X'.aux_sym_5624 E Φ' v' + J / (g + 1)

def auxDef_3850 : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.AuxNs1374 g (G g) J → X.AuxNs2493 g Φ →
    X.derivationSubmoduleDef_10 g v → (∀ Φ', X.AuxNs2493 (G g) Φ' → Φ ⊆ Φ' →
        X.derivationMatrixDetDef_15 E Φ' v (-(J / (g + 1)))) → X.derivationDef_68 (G g) v

def AuxNs3730 : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.aux_decl_607 G g J → X.AuxNs2493 g Φ → X.AuxNs670 g v →
    X.derivationDef_68 g v → X.aux_sym_5624 E Φ v ≤ aux_sym_127 E + J / (g + 1)

def derivationFinsetDef_8 (n : ℕ) : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.aux_decl_607 G g J → X.AuxNs2493 g Φ →
    X.derivationSubmoduleDef_10 g v → X.aux_sym_5624 E Φ v ≤ aux_sym_127 E + J / (g + 1)

def _root_.aux_sym_5167.V.AuxNs1934.finsetDef_74 (q : ℕ → Prop) : Prop :=
  ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), q X.s →
    X.aux_decl_607 G g J → X.AuxNs2493 g Φ → X.derivationMatrixDetDef_15 E Φ X.D (aux_sym_127 E + J / (g + 1))

def AuxNs6852 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) →
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
      (b : FinitePlace F → σ → σ ⊕ ν), aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x v → G g ≤ ∑ l, ht (x l) →
          (∀ w, aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, aux_sym_5167.V.aux_sym_7037.matrixDetDef_2
              x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        aux_sym_5167.V.aux_sym_5267 (aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 x v)
            (fun I s => x (I s)) a b → aux_sym_6190 (G g) (x ∘ .inl)

def aux_decl_571 (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def aux_sym_9406 (G : ℕ → ℕ) (b : ℕ) : ℕ := aux_sym_1727^[4 * b + 8] G b

def auxDef_9320 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 G →
    AuxNs1781 G'
def auxDef_13053 : Prop := auxDef_9063 → ∀ n G G₁ H G', aux_decl_571 G G₁ H G' → AuxNs1781 G → AuxNs6074 G →
  derivationFinsetDef_5 G → auxDef_3850 G → AuxNs3730 G → derivationFinsetDef_4 G H → derivationFinsetDef_8 G n →
      derivationFinsetDef_8 G' (n + 1)
def auxDef_2652 : Prop := auxDef_9063 → AuxNs2616.AuxNs370.intermediateFieldDerivationSumDef_2 → ∀ n G G₁ H G',
  aux_decl_571 G G₁ H G' → AuxNs1781 G → AuxNs6074 G → derivationFinsetDef_4 G H → derivationFinsetDef_8 G n →
    aux_sym_5167.V.AuxNs1934.finsetDef_74 G' (· ≤ n)
def AuxNs4116 : Prop := auxDef_9063 → ∀ G, aux_sym_8606 G → aux_sym_8606 (aux_sym_9406 G) ∧ (∀ b, G b ≤ aux_sym_9406 G b) ∧
  ((∀ n, aux_sym_5167.V.AuxNs1934.finsetDef_74 (aux_sym_1727^[4 * n + 4] G) (· ≤ n)) → AuxNs5983 (aux_sym_9406 G) fun G' =>
      aux_sym_5167.V.AuxNs1934.finsetDef_74 G' fun _ => True)
def auxDef_11678 : Prop := ∀ e C, auxDef_9033 e C → auxDef_11775

end aux_sym_4781.AuxNs3157
