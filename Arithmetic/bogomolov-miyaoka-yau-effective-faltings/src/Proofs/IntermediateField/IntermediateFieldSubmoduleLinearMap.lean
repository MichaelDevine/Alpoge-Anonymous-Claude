import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_26790 : auxDef_9506 := by
  intro cl or re k K _ _ _ _ X s b hb z J w aux_sym_5952
  obtain ⟨-, -, -, h1, -⟩ := or k K X s b hb
  have h2 (φ) : aux_sym_7527 X z J φ = ∑ y ∈ (h1 J.1).toFinset, y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2 :=
    finsum_mem_eq_finite_toFinset_sum _ (h1 J.1)
  have h3 (φ : X.R w 0) (y) (hy : y ∈ (h1 J.1).toFinset) : AuxNs346 y φ.1 (y.val φ.1) :=
    have h := AuxNs346.aux_sym_4252 cl ((h1 J.1).mem_toFinset.mp hy)
    ⟨((re k K X s b hb w φ φ.2).2.2.2 y h.1 (h.2 ▸ aux_sym_5952)).1, rfl⟩
  obtain ⟨μ, hμ⟩ := LinearMap.exists_extend (p := X.R w 0) (
    { toFun φ := aux_sym_7527 X z J φ
      map_add' φ ψ := by
        simp only [h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y hy => by rw [Submodule.coe_add, ((h3 φ y hy).add cl (h3 ψ y hy)).2]; ring
      map_smul' c φ := by
        simp only [h2, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun y hy => by rw [Submodule.coe_smul, ((h3 φ y hy).smul cl c).2]; ring } :
    X.R w 0 →ₗ[k] k)
  exact ⟨μ, fun φ hφ => LinearMap.congr_fun hμ ⟨φ, hφ⟩⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
