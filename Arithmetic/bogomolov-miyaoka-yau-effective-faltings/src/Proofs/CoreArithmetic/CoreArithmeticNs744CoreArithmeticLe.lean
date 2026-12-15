import Proofs.MatrixLinear.CoreArithmeticNs744ArtinGalois938

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs744
open TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

section
variable (R R' : Subring K) [Algebra R R'] (hR : ∀ a : R, (algebraMap R R' a : K) = a)
include hR

omit hR in
theorem core_arithmetic_le_lem_2210 {s t : Set L} (hst : gen R s ≤ gen R t) (x : gen R s) : (convexMeasureDef_748 hst x : L) = x := by
  show ((Subring.inclusion hst x : gen R t) : L) = x
  simp

theorem core_arithmetic_prop_lem_900 {s t : Set L} (hst : gen R s ≤ gen R t) (x : R' ⊗[R] gen R s) :
    core_arithmetic_le_lem_90 R R' hR t (Algebra.TensorProduct.map (AlgHom.id R R') (convexMeasureDef_748 (R := R) hst) x) = core_arithmetic_le_lem_90 R R' hR s x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [Algebra.TensorProduct.map_tmul, polynomial_rings_eq_lem_282, polynomial_rings_eq_lem_282, AlgHom.id_apply, core_arithmetic_le_lem_2210]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem core_arithmetic_prop_lem_2560 {s t : Set L} (hst : gen R s ≤ gen R t) (h : AbelianHeightsNs216 R R' hR s) {g : L} (hg : g ∈ gen R s)
    (hg0 : g ≠ 0) (hinv : g⁻¹ ∈ gen R t) (hl : ∀ y ∈ gen R t, ∃ n : ℕ, g ^ n * y ∈ gen R s) :
    AbelianHeightsNs216 R R' hR t := by
  let ι := Algebra.TensorProduct.map (AlgHom.id R R') (convexMeasureDef_748 (R := R) hst)
  have hι : ∀ x, core_arithmetic_le_lem_90 R R' hR t (ι x) = core_arithmetic_le_lem_90 R R' hR s x := core_arithmetic_prop_lem_900 R R' hR hst
  let G : gen R s := ⟨g, hg⟩
  let u := Algebra.TensorProduct.includeRight (R := R) (A := R') (convexMeasureDef_748 (R := R) hst G)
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
  have sumDef_606 : IsUnit u := by
    refine IsUnit.of_mul_eq_one (Algebra.TensorProduct.includeRight (R := R) (A := R') ⟨g⁻¹, hinv⟩) ?_
    rw [← map_mul, ← map_one (Algebra.TensorProduct.includeRight (R := R) (A := R'))]
    congr 1
    exact Subtype.ext (by simp only [Subring.coe_mul, core_arithmetic_le_lem_2210, Subring.coe_one]; exact mul_inv_cancel₀ hg0)
  exact (sumDef_606.pow n).mul_right_eq_zero.1 e

end
end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs744
