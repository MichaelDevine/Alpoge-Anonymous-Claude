module
public import Proofs.ArtinGalois.CurvesTableMatrixSum28

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Arithmetic2.V

namespace CoreArithmeticNs2108

variable {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F)

private theorem polynomial_rings_eq_lem_4206 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem artin_galois_mem_lem_22 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, polynomial_rings_eq_lem_4206 z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem artin_galois_mem_lem_24 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem artin_galois_mem_lem_6 {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem, ← map_one z.φ]
  rfl

end CoreArithmeticNs2108

open CoreArithmeticNs2108 in
theorem core_arithmetic_eq_lem_12512 : CoreArithmeticNs2108 := by
  intro L F M _ _ _ _ N S z hz
  refine ⟨{
    V := fun α ρ l => {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
    mono := fun α ρ ρ' l l' hρ hl a ha => ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
    zero_mem := fun α ρ l => ⟨z.A.zero_mem, by rw [artin_galois_eq_zero_lem_6]; exact S.zero_mem α ρ l⟩
    one_mem := ⟨z.A.one_mem, by rw [tensor_liouville_eq_zero_lem_2]; exact S.one_mem⟩
    neg_mem := fun α ρ l a ha => ⟨z.A.neg_mem ha.1, by rw [artin_galois_mem_lem_6 z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
    add_mem := fun α ρ l a b ha hb =>
      ⟨z.A.add_mem ha.1 hb.1, by rw [artin_galois_mem_lem_22 z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
    mul_mem := fun α β ρ ρ' l l' a b ha hb =>
      ⟨z.A.mul_mem ha.1 hb.1, by rw [artin_galois_mem_lem_24 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
    inv_mem := fun j hj => by
      have e : algebraMap ℚ L (j : ℚ)⁻¹ = (j : L)⁻¹ := by simp
      refine ⟨e ▸ (hz j hj).1, ?_⟩
      rw [e, (hz j hj).2]
      simpa using S.inv_mem j hj }, fun α ρ l a => Iff.rfl⟩

end Corollaries.Curves
