import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.MatrixLinear.MatrixLinearNs2338IdealSum
set_option autoImplicit false

theorem ProjectiveVarieties.ideal_eq_lem_362 : ProjectiveVarieties.IsIdealCoeffSumExistsPred := by
  intro N K L _ _ _ I
  refine ⟨le_antisymm (fun _ h => ProjectiveVarieties.MatrixLinearNs2338.ideal_prime_eq_zero_lem h) Ideal.le_comap_map, le_antisymm (fun g h => ProjectiveVarieties.MatrixLinearNs2338.abs_le_of_sum_lem fun p l => ?_) (Ideal.map_le_iff_le_comap.2 fun f h l => ?_),
    fun ι κ _ M g p h => ⟨fun i => ProjectiveVarieties.MatrixLinearNs2338.idealSumDef p (g i), fun i => ProjectiveVarieties.MatrixLinearNs2338.co p (g i), fun j => ?_⟩⟩
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ProjectiveVarieties.MatrixLinearNs2338.core_arithmetic_le_lem_90, ProjectiveVarieties.MatrixLinearNs2338.tensorPower]
    exact ProjectiveVarieties.MatrixLinearNs2338.convex_measure_mem_lem_12 p m
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ProjectiveVarieties.MatrixLinearNs2338.tensorPower (K := K), ← map_mul]
    exact Ideal.mem_map_of_mem _ m
  · simpa only [ProjectiveVarieties.MatrixLinearNs2338.mvpoly_poly_ideal_mem_lem_34, ProjectiveVarieties.MatrixLinearNs2338.core_arithmetic_le_lem_90] using ProjectiveVarieties.MatrixLinearNs2338.convex_measure_mem_lem_12 p (h j)
