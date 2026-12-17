import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.Valuation.ValuationAlgHomSubring2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

def box (U : Submodule k V) (U' : Submodule k V') : Submodule k (V ⊗[k] V') :=
  Submodule.map₂ (TensorProduct.mk k V V') U U'

variable (k) in
def aux_sym_10018 (A : Set V) (A' : Set V') : AddSubgroup (V ⊗[k] V') :=
  .closure (Set.image2 (fun v v' => v ⊗ₜ[k] v') A A')

def aux_decl_65 (ν : V → ℝ≥0) (W : Submodule k V) : Set V := {v | v ∈ W ∧ ν v ≤ 1}

def valuationSubmoduleNnrealDef_3 (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0) (W : Submodule k V) (W' : Submodule k V') :
    V ⊗[k] V' → ℝ≥0 := aux_sym_156 b (Set.image2 (fun v v' => v ⊗ₜ[k] v') (aux_decl_65 ν W) (aux_decl_65 ν' W'))

end Linear

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def aux_sym_7426 (D : Derivation k F F) (i : ℕ) : F ⊗[k] F →ₗ[k] F :=
  LinearMap.mul' k F ∘ₗ LinearMap.lTensor F ((D : F →ₗ[k] F) ^ i)

def aux_sym_7754 (D : Derivation k F F) (i : ℕ) : Submodule k (F ⊗[k] F) := ⨅ j < i, LinearMap.ker (aux_sym_7426 D j)

def aux_sym_8373 (X : Frame k F) (a b : ℤ) (i : ℕ) : Submodule k (F ⊗[k] F) := box (X.R a 0) (X.R b 0) ⊓ aux_sym_7754 X.D i

def aux_decl_367 (P : aux_sym_9762 k F) (n : ℤ) : Submodule k F := .span k {f | P.aux_decl_218 n f}

def AuxNs1695 (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop :=
  ∀ e ∈ box ⊤ (X.R b 0) ⊓ aux_sym_7754 X.D i, e ∈ Submodule.span F (aux_sym_8373 X a b i : Set (F ⊗[k] F))

def aux_sym_142 (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop := (aux_sym_8373 X a b i).map (aux_sym_7426 X.D i) = X.R (a + b + i) 0

def derivationDef_41 (y : aux_sym_9762 k F) (d : Derivation ℤ k k) (a : Derivation ℤ F F) : Prop :=
  AuxNs1031 d a ∧ y.aux_sym_61 (a y.aux_sym_350) = -1 ∧ ∀ P : aux_sym_9762 k F, P ≠ y → P.aux_decl_218 0 (a P.aux_sym_350)

def aux_sym_7087 (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0) (ξ : F) (ρ : ℝ≥0) (n : ℕ) : Set F :=
  {a | ∃ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) ∧ m (a - α.sum fun j e => e • ξ ^ j) ≤ ρ ^ n}

def auxDef_1902 (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : Set (F ⊗[k] F) :=
  {s | s ∈ aux_sym_10018 k (aux_decl_65 (aux_sym_5384 X a b) (X.R a 0)) (aux_decl_65 (aux_sym_5384 X a' b) (X.R a' 0)) ∧ s ∈ aux_sym_7754 X.D i}

def aux_sym_7170 (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : ℝ := drop (aux_sym_5384 X (a + a' + i) b)
  (aux_decl_310 (valuationSubmoduleNnrealDef_3 b (aux_sym_5384 X a b) (aux_sym_5384 X a' b) (X.R a 0) (X.R a' 0)) (aux_sym_7426 X.D i) (aux_sym_8373 X a a' i)) (X.R (a + a' + i) 0)

structure submodule_aux_3 (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) {r : ℕ} (e : Fin r → F)
    (c : Fin r → k) : Prop where
  span : Submodule.span k (Set.range e) = X.R (a + a' + i) 0
  on : AuxNs3290 b (aux_sym_5384 X (a + a' + i) b) e
  size : ∀ l, c l ≠ 0 ∧ b (c l) ≤ 1
  lead : ∀ l, ∃ s ∈ auxDef_1902 X b a a' i, aux_sym_7426 X.D i s = c l • e l

structure AuxNs161 (X : Frame k F) where
  Φ : Type
  G : Type
  [h_step_41638 : Field Φ]
  [h_step_22750 : Field G]
  [h_step_54161 : Algebra k Φ]
  [dist_fld_12 : Algebra k G]
  [alg : Algebra Φ G]
  [aux_sym_8097 : IsScalarTower k Φ G]
  [aux_sym_5632 : AuxNs699 Φ G]
  i : F →ₐ[k] Φ
  j : F →ₐ[k] G
  Y : Frame Φ G
  aux_sym_4310 : ∀ c : Φ, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0
  aux_sym_9579 : aux_sym_2928 Φ G = aux_sym_2928 k F
  inj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Φ G) j)
  frame : Y.x = j X.x ∧ ∀ f, Y.D (j f) = j (X.D f)
  aux_sym_7738 : ∀ P' : aux_sym_9762 Φ G, (∃ P : aux_sym_9762 k F, ∀ f, P'.aux_sym_61 (j f) = P.aux_sym_61 f) ∨ ∀ f, P'.aux_decl_218 0 (j f)
  above : ∀ P : aux_sym_9762 k F, ∃! P' : aux_sym_9762 Φ G, ∀ f, P'.aux_sym_61 (j f) = P.aux_sym_61 f
  aux_sym_1508 : ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), AuxNs1031 d a →
    ∃ (a' : Derivation ℤ Φ Φ) (A : Derivation ℤ G G), AuxNs1031 a' A ∧ (∀ f, a' (i f) = i (a f)) ∧ ∀ f, A (j f) = j (a f)

attribute [instance] AuxNs161.h_step_41638 AuxNs161.h_step_22750 AuxNs161.h_step_54161 AuxNs161.dist_fld_12 AuxNs161.alg AuxNs161.aux_sym_8097 AuxNs161.aux_sym_5632

namespace AuxNs161
variable {X : Frame k F} (Q : AuxNs161 X)

def ι : F ⊗[k] F →ₐ[k] Q.G := Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k Q.Φ Q.G).comp Q.i) Q.j

def AuxNs4698 (P' : aux_sym_9762 Q.Φ Q.G) (P : aux_sym_9762 k F) : Prop := ∀ f, P'.aux_sym_61 (Q.j f) = P.aux_sym_61 f

def AuxNs2755 (P' : aux_sym_9762 Q.Φ Q.G) : Prop := ∀ f, P'.aux_decl_218 0 (Q.j f)

def AuxNs463 (Δ : aux_sym_9762 Q.Φ Q.G) : Prop := Q.AuxNs2755 Δ ∧ ∀ f, Δ.val (Q.j f) = Q.i f

def AuxNs4553 (a : Derivation ℤ F F) (a' : Derivation ℤ Q.Φ Q.Φ) (A : Derivation ℤ Q.G Q.G) : Prop :=
  AuxNs1031 a' A ∧ (∀ f, a' (Q.i f) = Q.i (a f)) ∧ ∀ f, A (Q.j f) = Q.j (a f)

def aux_sym_311 (Δ : aux_sym_9762 Q.Φ Q.G) (a b : ℤ) (i : ℕ) : Prop := ∀ P' : aux_sym_9762 Q.Φ Q.G, ∃ s ∈ aux_sym_8373 X a b i, s ≠ 0 ∧
  P'.aux_sym_61 (Q.ι s) + (b • Q.Y.K + -Finsupp.single Δ (i : ℤ) : AuxNs84 Q.Φ Q.G) P' = 0

end AuxNs161

def auxDef_5692 (p : ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], Prop) :
    Prop := ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], p k V V'

def aux_sym_9420 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F), p k F X

def auxDef_8824 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F), AuxNs161 X → Prop) :
    Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F), 2 ≤ aux_sym_2928 k F →
  ∀ Q : AuxNs161 X, p k F X Q

end aux_sym_5167.AuxNs6291.AuxNs417
