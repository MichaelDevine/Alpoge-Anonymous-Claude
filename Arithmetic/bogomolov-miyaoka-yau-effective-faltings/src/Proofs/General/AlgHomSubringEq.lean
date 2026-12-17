import Proofs.Finset.LinIndepRingHomAlgHom

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1427
open TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

section
variable (R R' : Subring K) [Algebra R R'] (hR : ∀ a : R, (algebraMap R R' a : K) = a)
include hR

omit hR in
theorem aux_eq_lem_5311 {s t : Set L} (hst : gen R s ≤ gen R t) (x : gen R s) : (auxDef_11972 hst x : L) = x := by
  show ((Subring.inclusion hst x : gen R t) : L) = x
  simp

theorem aux_eq_lem_3943 {s t : Set L} (hst : gen R s ≤ gen R t) (x : R' ⊗[R] gen R s) :
    aux_sym_255 R R' hR t (Algebra.TensorProduct.map (AlgHom.id R R') (auxDef_11972 (R := R) hst) x) = aux_sym_255 R R' hR s x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [Algebra.TensorProduct.map_tmul, alg_hom_eq_lem_16, alg_hom_eq_lem_16, AlgHom.id_apply, aux_eq_lem_5311]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem aux_lem_21749 {s t : Set L} (hst : gen R s ≤ gen R t) (h : AuxNs2553 R R' hR s) {g : L} (hg : g ∈ gen R s)
    (hg0 : g ≠ 0) (hinv : g⁻¹ ∈ gen R t) (hl : ∀ y ∈ gen R t, ∃ n : ℕ, g ^ n * y ∈ gen R s) :
    AuxNs2553 R R' hR t := by
  let ι := Algebra.TensorProduct.map (AlgHom.id R R') (auxDef_11972 (R := R) hst)
  have hι : ∀ x, aux_sym_255 R R' hR t (ι x) = aux_sym_255 R R' hR s x := aux_eq_lem_3943 R R' hR hst
  let G : gen R s := ⟨g, hg⟩
  let u := Algebra.TensorProduct.includeRight (R := R) (A := R') (auxDef_11972 (R := R) hst G)
  have hu : ι (Algebra.TensorProduct.includeRight G) = u := by
    simp only [ι, u, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one]
  have key : ∀ x, ∃ (n : ℕ) (y : R' ⊗[R] gen R s), u ^ n * x = ι y := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul a y =>
      obtain ⟨n, hn⟩ := hl y y.2
      refine ⟨n, a ⊗ₜ ⟨_, hn⟩, ?_⟩
      simp only [u, ι, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      congr 1
    | add x y hx hy =>
      obtain ⟨n₁, y₁, e₁⟩ := hx; obtain ⟨n₂, y₂, e₂⟩ := hy
      refine ⟨n₁ + n₂, (Algebra.TensorProduct.includeRight G) ^ n₂ * y₁ +
        (Algebra.TensorProduct.includeRight G) ^ n₁ * y₂, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hu, ← e₁, ← e₂, pow_add, mul_add]
      congr 1 <;> ac_rfl
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨n, y, e⟩ := key x
  have hy : y = 0 := by
    refine (injective_iff_map_eq_zero _).1 h y ?_
    rw [← hι, ← e, map_mul, hx, mul_zero]
  rw [hy, map_zero] at e
  have aux_sym_10153 : IsUnit u := by
    refine IsUnit.of_mul_eq_one (Algebra.TensorProduct.includeRight (R := R) (A := R') ⟨g⁻¹, hinv⟩) ?_
    rw [← map_mul, ← map_one (Algebra.TensorProduct.includeRight (R := R) (A := R'))]
    congr 1
    exact Subtype.ext (by simp only [Subring.coe_mul, aux_eq_lem_5311, Subring.coe_one]; exact mul_inv_cancel₀ hg0)
  exact (aux_sym_10153.pow n).mul_right_eq_zero.1 e

end
end aux_sym_5167.AuxNs99.AuxNs1427
