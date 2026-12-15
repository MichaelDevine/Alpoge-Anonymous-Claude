import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticPred44

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

def box (U : Submodule k V) (U' : Submodule k V') : Submodule k (V ⊗[k] V') :=
  Submodule.map₂ (TensorProduct.mk k V V') U U'

variable (k) in
def sums (A : Set V) (A' : Set V') : AddSubgroup (V ⊗[k] V') :=
  .closure (Set.image2 (fun v v' => v ⊗ₜ[k] v') A A')

def core_arithmetic_mem_lem_4 (ν : V → ℝ≥0) (W : Submodule k V) : Set V := {v | v ∈ W ∧ ν v ≤ 1}

def submoduleDef_66 (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0) (W : Submodule k V) (W' : Submodule k V') :
    V ⊗[k] V' → ℝ≥0 := expDef_2 b (Set.image2 (fun v v' => v ⊗ₜ[k] v') (core_arithmetic_mem_lem_4 ν W) (core_arithmetic_mem_lem_4 ν' W'))

end Linear

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def artinGaloisDef_1108 (D : Derivation k F F) (i : ℕ) : F ⊗[k] F →ₗ[k] F :=
  LinearMap.mul' k F ∘ₗ LinearMap.lTensor F ((D : F →ₗ[k] F) ^ i)

def matrix_det_eq_lem_252 (D : Derivation k F F) (i : ℕ) : Submodule k (F ⊗[k] F) := ⨅ j < i, LinearMap.ker (artinGaloisDef_1108 D j)

def CoreArithmeticNs3092 (X : Frame k F) (a b : ℤ) (i : ℕ) : Submodule k (F ⊗[k] F) := box (X.R a 0) (X.R b 0) ⊓ matrix_det_eq_lem_252 X.D i

def core_arithmetic_eq_lem_236 (P : Place k F) (n : ℤ) : Submodule k F := .span k {f | P.suppSumProdDef n f}

def AbelianHeightsNs130 (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop :=
  ∀ e ∈ box ⊤ (X.R b 0) ⊓ matrix_det_eq_lem_252 X.D i, e ∈ Submodule.span F (CoreArithmeticNs3092 X a b i : Set (F ⊗[k] F))

def Full (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop := (CoreArithmeticNs3092 X a b i).map (artinGaloisDef_1108 X.D i) = X.R (a + b + i) 0

def IsMatrixLinearNePred6 (y : Place k F) (d : Derivation ℤ k k) (a : Derivation ℤ F F) : Prop :=
  ConvexMeasureNs256 d a ∧ y.nat_deg_exists_lem (a y.polynomial_rings_exists_lem_18) = -1 ∧ ∀ P : Place k F, P ≠ y → P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)

def MatrixLinearExpansionNs (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0) (ξ : F) (ρ : ℝ≥0) (n : ℕ) : Set F :=
  {a | ∃ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) ∧ m (a - α.sum fun j e => e • ξ ^ j) ≤ ρ ^ n}

def absDef_86 (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : Set (F ⊗[k] F) :=
  {s | s ∈ sums k (core_arithmetic_mem_lem_4 (IsAbsExistsPred188 X a b) (X.R a 0)) (core_arithmetic_mem_lem_4 (IsAbsExistsPred188 X a' b) (X.R a' 0)) ∧ s ∈ matrix_det_eq_lem_252 X.D i}

def IsLogPrimeEqPred (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : ℝ := drop (IsAbsExistsPred188 X (a + a' + i) b)
  (coreArithmeticDef_68 (submoduleDef_66 b (IsAbsExistsPred188 X a b) (IsAbsExistsPred188 X a' b) (X.R a 0) (X.R a' 0)) (artinGaloisDef_1108 X.D i) (CoreArithmeticNs3092 X a a' i)) (X.R (a + a' + i) 0)

structure IsSubmoduleSubmoduleExistsPred (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) {r : ℕ} (e : Fin r → F)
    (c : Fin r → k) : Prop where
  span : Submodule.span k (Set.range e) = X.R (a + a' + i) 0
  on : MatrixLinearNs1310 b (IsAbsExistsPred188 X (a + a' + i) b) e
  size : ∀ l, c l ≠ 0 ∧ b (c l) ≤ 1
  lead : ∀ l, ∃ s ∈ absDef_86 X b a a' i, artinGaloisDef_1108 X.D i s = c l • e l

structure MatrixLinearLinearNs (X : Frame k F) where
  Φ : Type
  G : Type
  [val_fld_5078 : Field Φ]
  [val_fld_2854 : Field G]
  [val_fld_6546 : Algebra k Φ]
  [prop_fld_2276 : Algebra k G]
  [alg : Algebra Φ G]
  [tower : IsScalarTower k Φ G]
  [polynomial_rings_mem_of_has_deriv_deriv_lem : MatrixLinearNs232 Φ G]
  i : F →ₐ[k] Φ
  j : F →ₐ[k] G
  Y : Frame Φ G
  core_arithmetic_prop_lem_1492 : ∀ c : Φ, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0
  finrank_mem_lem_8 : genus Φ G = genus k F
  inj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Φ G) j)
  frame : Y.x = j X.x ∧ ∀ f, Y.D (j f) = j (X.D f)
  card_le_lem_860 : ∀ P' : Place Φ G, (∃ P : Place k F, ∀ f, P'.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f) ∨ ∀ f, P'.suppSumProdDef 0 (j f)
  above : ∀ P : Place k F, ∃! P' : Place Φ G, ∀ f, P'.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f
  deriv_sum_eq_of_coeff_lem : ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), ConvexMeasureNs256 d a →
    ∃ (a' : Derivation ℤ Φ Φ) (A : Derivation ℤ G G), ConvexMeasureNs256 a' A ∧ (∀ f, a' (i f) = i (a f)) ∧ ∀ f, A (j f) = j (a f)

attribute [instance] MatrixLinearLinearNs.val_fld_5078 MatrixLinearLinearNs.val_fld_2854 MatrixLinearLinearNs.val_fld_6546 MatrixLinearLinearNs.prop_fld_2276 MatrixLinearLinearNs.alg MatrixLinearLinearNs.tower MatrixLinearLinearNs.polynomial_rings_mem_of_has_deriv_deriv_lem

namespace MatrixLinearLinearNs
variable {X : Frame k F} (Q : MatrixLinearLinearNs X)

def ι : F ⊗[k] F →ₐ[k] Q.G := Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k Q.Φ Q.G).comp Q.i) Q.j

def WittSubspaceWeightNs2 (P' : Place Q.Φ Q.G) (P : Place k F) : Prop := ∀ f, P'.nat_deg_exists_lem (Q.j f) = P.nat_deg_exists_lem f

def PolynomialRingsNs910 (P' : Place Q.Φ Q.G) : Prop := ∀ f, P'.suppSumProdDef 0 (Q.j f)

def CoreArithmeticNs238 (Δ : Place Q.Φ Q.G) : Prop := Q.PolynomialRingsNs910 Δ ∧ ∀ f, Δ.val (Q.j f) = Q.i f

def CoreArithmeticNs2660 (a : Derivation ℤ F F) (a' : Derivation ℤ Q.Φ Q.Φ) (A : Derivation ℤ Q.G Q.G) : Prop :=
  ConvexMeasureNs256 a' A ∧ (∀ f, a' (Q.i f) = Q.i (a f)) ∧ ∀ f, A (Q.j f) = Q.j (a f)

def WittSubspaceNs64 (Δ : Place Q.Φ Q.G) (a b : ℤ) (i : ℕ) : Prop := ∀ P' : Place Q.Φ Q.G, ∃ s ∈ CoreArithmeticNs3092 X a b i, s ≠ 0 ∧
  P'.nat_deg_exists_lem (Q.ι s) + (b • Q.Y.K + -Finsupp.single Δ (i : ℤ) : SchemesCurvesNs8 Q.Φ Q.G) P' = 0

end MatrixLinearLinearNs

def IsMatrixLinearPropPred60 (p : ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], Prop) :
    Prop := ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], p k V V'

def CoreArithmeticNs3454 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F), p k F X

def IsMatrixLinearPropPred80 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F), MatrixLinearLinearNs X → Prop) :
    Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F), 2 ≤ genus k F →
  ∀ Q : MatrixLinearLinearNs X, p k F X Q

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
