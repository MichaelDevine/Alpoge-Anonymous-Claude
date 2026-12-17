import Proofs.Matrix.MatrixDetComplex32

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N
open Matrix Complex Filter Topology aux_sym_6671.AuxStruct54 NormedSpace

def submoduleContinuousExpDef : Prop := (∀ (n : ℕ) (A : aux_sym_5046 n ℝ), (∀ (c : ℝ) v, A *ᵥ v = c • v → exp A *ᵥ v = Real.exp c • v) ∧
    (∀ S : Submodule ℝ (aux_sym_3583 n ℝ), (∀ v ∈ S, A *ᵥ v ∈ S) → ∀ v ∈ S, exp A *ᵥ v ∈ S) ∧ exp A * exp (-A) = 1) ∧
  ∀ D : AuxStruct54, Continuous (fun Z => exp (ad D.L ℝ Z)) ∧
    ∀ Z, ad D.L ℝ Z ^ 3 = 0 → (exp (ad D.L ℝ Z)).map ofReal = D.e2 (aux_sym_135 Z)
def LT : Prop := ∀ (D : AuxStruct54) (S : Submodule ℝ (aux_sym_3583 D.n ℝ)), (∀ y ∈ D.X, ∀ v, ∃ s ∈ S, aux_sym_1028 D ℝ y (v - s) = 0) →
  (∀ y ∈ D.X, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y) ∧
  ∀ p : aux_sym_3583 D.n ℝ → Prop, (∀ x ∈ D.X, ∀ Z ∈ S, p x → p (exp (ad D.L ℝ Z) *ᵥ x)) → ∀ x ∈ D.X, ∀ y ∈ D.X, p x → p y
def auxDef_1240 : Prop := aux_sym_8136 → auxDef_11238 → auxDef_13518 → submoduleContinuousExpDef → LT
def auxDef_8225 : Prop := ∀ (D : AuxStruct54), ∀ K ⊆ D.X, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ D.aux_sym_6532 x *ᵥ v
def auxDef_10560 : Prop := ∀ (n r : ℕ) (V : ℕ → aux_sym_5898 n) (S : ℕ → aux_sym_3583 n ℝ) (O : ℕ → Set (aux_sym_3583 n ℝ)), Monotone V → V 0 = ⊥ →
  (∀ i < r, S i ∈ aux_sym_4713 (V (i + 1)) ∧ S i ∉ aux_sym_4713 (V i) ∧ O i ∈ 𝓝 (S i)) →
  ∃ (m : ℕ) (N : Fin m → aux_sym_3583 n ℤ) (k : Fin m → ℕ) (c : Fin m → aux_sym_3583 n ℝ →ₗ[ℝ] ℝ), LinearIndependent ℤ N ∧
    (∀ j, k j < r ∧ aux_sym_7755 (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • aux_sym_8218 (aux_sym_7755 (N j)) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
      ∀ v ∈ aux_sym_4713 (V (k j)), c j v = 0) ∧ ∀ v ∈ aux_sym_4713 (V r), v = ∑ j, c j v • aux_sym_8218 (aux_sym_7755 (N j))

end aux_sym_6671.N
