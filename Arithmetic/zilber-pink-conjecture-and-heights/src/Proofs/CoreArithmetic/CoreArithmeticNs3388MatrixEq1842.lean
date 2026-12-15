import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CombinatoricsGraph.HAbsLe1170
import Proofs.ArtinGalois.MatrixLinearNs1876Sum210

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 200000
set_option pp.maxSteps 200
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3388
open MatrixLinearNs2372.N
variable [Sc]
theorem matrix_eq_lem_1842 (g : ℕ) : ArtinGaloisNs1958 (CoreArithmeticNs3798 g) (CoreArithmeticNs3798 (zmodZmodDef g)) 9999 := by unfold zmodZmodDef; infer_instance
theorem core_arithmetic_eq_lem_4136 (g : ℕ) : ArtinGaloisNs1958 (CoreArithmeticNs3798 g) (CoreArithmeticNs3798 (CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g)) (convex_measure_le_lem_54 1) := by
  have b : ArtinGaloisNs1958 (CoreArithmeticNs3798 g) (CoreArithmeticNs3798 (g + 99)) 99 := inferInstance
  have : ArtinGaloisNs1958 (CoreArithmeticNs3798 g) (CoreArithmeticNs3798 (ack 5 (g + 99))) 100 := ⟨fun R s => (ack_le_ack (by omega) (b.le R s)).trans ((Sc.le _).trans_eq (inj_eq_lem_186 1 99 R).symm)⟩
  unfold CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476
  generalize ack 5 (g + 99) = x at this
  infer_instance
theorem core_arithmetic_eq_lem_17036 (g n : ℕ) : ArtinGaloisNs1958 ((CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 n)) (CoreArithmeticNs3798 (abelianHeightsDef_42 g n)) (convex_measure_le_lem_54 1) := by
  have r := matrix_eq_lem_1842 g
  unfold abelianHeightsDef_42 abelianHeightsDef_840 matrix_linear_exists_lem_1164 IsSumLePred16 abelianHeightsDef_404 IsCoreArithmeticLePred268 coreArithmeticDef_406
  generalize zmodZmodDef g = x at r
  infer_instance
theorem zmodZmodDef (h : IsAbelianHeightsExistsPred208) : IsArtinGaloisExistsPred504 := fun g => .up (.intro (1 / MatrixLinearNs2372.N.zmodZmodDef g : ℝ) (b := ⟨fun R s => show |(1 / (MatrixLinearNs2372.N.zmodZmodDef g : ℝ))⁻¹| ≤ _ by
  rw [one_div, inv_inv, Nat.abs_cast]; exact Nat.cast_le.2 ((matrix_eq_lem_1842 g).le R s)⟩)
    ⟨one_div_pos.2 (Nat.cast_pos.2 (abelian_heights_lt_lem_88 g)), fun τ m => ((h g).1 τ m).imp fun _ => (h g).2 _⟩)
theorem ArtinGaloisStruct12 (h : IsAbelianHeightsLtPred34) : IsConvexMeasureEqPred2 := fun g c c0 => by
  have n0 : 0 < ⌈c⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 c0)
  have l : (1 : ℝ) / ⌈c⁻¹⌉₊ ≤ c := (one_div _).trans_le (inv_le_of_inv_le₀ c0 (Nat.le_ceil _))
  refine .intro (abelianHeightsDef_42 g ⌈c⁻¹⌉₊) (b := ⟨fun R s => (core_arithmetic_eq_lem_17036 g _).le R ⟨s.1, Nat.ceil_le.2 ((le_abs_self _).trans s.2)⟩⟩) ⟨abelian_heights_lt_lem_134 _ _, fun M m d => ?_⟩
  obtain ⟨a, b, -⟩ := h g _ M n0 m d
  exact ⟨a, _, { b with decay := b.decay.imp fun _ => .imp fun _ => .imp_right fun k τ r => k τ ⟨r.1, fun i => l.trans (r.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (r.2.2.1 i j), fun v => (mul_le_mul_of_nonneg_right l
      (Finset.sum_nonneg fun i _ => mul_nonneg (c0.le.trans (r.2.1 i)) (sq_nonneg _))).trans (r.2.2.2.1 v), r.2.2.2.2⟩ }⟩
variable (h : MatrixLinearNs1876.IsArtinGaloisLtPred24)
include h
theorem polynomial_rings_eq_lem_2960 : IsArtinGaloisExistsPred268 := fun g => .intro _ (b := core_arithmetic_eq_lem_4136 g) ⟨Nat.factorial_pos _, fun M m d => (h g M m d).1.galois_mem_lem_4⟩
theorem polynomial_rings_prop_lem_952 : IsMatrixLinearExistsPred50 := fun g => .intro _ (b := core_arithmetic_eq_lem_4136 g) ⟨Nat.factorial_pos _, fun M m d => ⟨_, (h g M m d).1.polynomial_rings_prop_lem_952⟩⟩
theorem ht : ComplexAnalyticNs108 := fun g => .intro _ (b := core_arithmetic_eq_lem_4136 g) ⟨Nat.factorial_pos _, fun M m d => .up (j := 90) (.intro (CoreArithmeticNs1418.E 90 M)
  (b := ⟨fun _ s => (PureShimuraBounds.H.matrix_linear_le_lem_2194 90 M).trans ((core_arithmetic_le_lem_2526 90 M).trans (mono_eq_lem_126 le_rfl s.2))⟩) (h g M m d).2)⟩
end PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3388
