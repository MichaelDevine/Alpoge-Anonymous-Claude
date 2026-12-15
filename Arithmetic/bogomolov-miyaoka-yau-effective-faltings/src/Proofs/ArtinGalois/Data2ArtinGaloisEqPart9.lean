import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_8478 : IsArtinGaloisEqPred1452 := by
  intro cl or re k K _ _ _ _ X s b hb z J w matrix_eq_zero_lem_168
  obtain ⟨-, -, -, h1, -⟩ := or k K X s b hb
  have h2 (φ) : core_arithmetic_iff_lem_726 X z J φ = ∑ y ∈ (h1 J.1).toFinset, y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2 :=
    finsum_mem_eq_finite_toFinset_sum _ (h1 J.1)
  have h3 (φ : X.R w 0) (y) (hy : y ∈ (h1 J.1).toFinset) : ConvexMeasureNs74 y φ.1 (y.val φ.1) :=
    have h := ConvexMeasureNs74.artin_galois_eq_lem_3832 cl ((h1 J.1).mem_toFinset.mp hy)
    ⟨((re k K X s b hb w φ φ.2).2.2.2 y h.1 (h.2 ▸ matrix_eq_zero_lem_168)).1, rfl⟩
  obtain ⟨μ, hμ⟩ := LinearMap.exists_extend (p := X.R w 0) (
    { toFun φ := core_arithmetic_iff_lem_726 X z J φ
      map_add' φ ψ := by
        simp only [h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y hy => by rw [Submodule.coe_add, ((h3 φ y hy).add cl (h3 ψ y hy)).2]; ring
      map_smul' c φ := by
        simp only [h2, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun y hy => by rw [Submodule.coe_smul, ((h3 φ y hy).smul cl c).2]; ring } :
    X.R w 0 →ₗ[k] k)
  exact ⟨μ, fun φ hφ => LinearMap.congr_fun hμ ⟨φ, hφ⟩⟩

end Arithmetic2.Parshin.Data2
