import Proofs.Scheme.SchemeNumberFieldMvpoly

namespace AuxNs4304

open AuxNs2092.K Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def complexDef_335 (κ : ℂ) (k : ℕ) (z : V (Fin h)) (l : (Fin h → ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * aux_sym_79 1 (aux_decl_185 k l) (aux_sym_4578 W) z

structure AuxNs3271 (v : V (Fin h) →ₗ[ℝ] V (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, aux_sym_5201 W (v a) = M *ᵥ aux_sym_5201 W a
  integral : ∀ l, ∃ m, v (aux_sym_5846 l) = aux_sym_5846 m

structure AuxNs1135 (R : Subring ℂ) (r t : ℕ) (B : V (Fin h) → V (Fin h) → ℝ) (F : V (Fin h) → ℂ) : Prop where
  aux_sym_5811 : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = ex (v a ⬝ᵥ aux_sym_5201 W a) * f (aux_sym_5201 W a)) ∧ ∀ a b, v a ⬝ᵥ aux_sym_5201 W b = v b ⬝ᵥ aux_sym_5201 W a + B a b
  period : ∀ l x, ex (B (r ^ 2 • aux_sym_5846 l) x) * F (x + r ^ 2 • aux_sym_5846 l) = ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (aux_decl_185 (r ^ i) l) ∈ R

end AuxNs4304
