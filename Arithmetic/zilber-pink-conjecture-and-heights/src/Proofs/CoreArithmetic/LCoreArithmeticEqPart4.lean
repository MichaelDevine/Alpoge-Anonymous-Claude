import Proofs.CoreArithmetic.LCoreArithmeticIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : PolynomialRingsNs280} {y b : IsPolynomialRingsEqPred490 D.n ℝ} {w : IsPolynomialRingsEqPred490 D.n ℂ}

theorem core_arithmetic_eq_lem_4782 : N.PolynomialRingsMapsNs := fun D => ⟨fun y h => by
  have p := matrix_linear_mem_lem_2604 h
  have k : ∀ x ∈ D.X, ∃ b ∈ matrixLinearDef_486 D.L y, absDef_232 D.L y b = x := fun x m => (closed_eq_lem_2 p).1.le ((matrix_linear_iff_lem_1008 h).ge m)
  have c : Continuous D.pm := by
    have : Continuous D.artinGaloisDef_152 := cont_det_mem_lem.comp (matrixLinearDef_406 _).continuous_of_finiteDimensional
    unfold PolynomialRingsNs280.pm
    fun_prop
  refine ⟨fun x m => ?_, fun x m => ?_⟩ <;> obtain ⟨b, q, rfl⟩ := k x m
  · have a := ContinuousAt.comp (f := fun x => D.pm x * D.pm y + (1 - D.pm x) * (1 - D.pm y))
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (det_ne_zero_lem_106 p q).isUnit.unit)) (by fun_prop)
    exact (((Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (a.prodMk (c.matrix_mulVec continuous_const).continuousAt)).const_smul I).continuousWithinAt
  rw [matrix_linear_eq_lem_3852 p q]
  refine ⟨matrix_linear_eq_lem_5052 (matrix_linear_eq_lem_12942 q.1), matrix_linear_eq_lem_9360 h q, det_ne_zero_lem_106 p q, fun O o => ?_⟩
  obtain ⟨O', o', s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 o
  have r : Filter.Tendsto (fun (ξ : IsPolynomialRingsEqPred490 D.n ℂ) i => (ξ i).re) (𝓝 (Lie.IsMvpolyPolyMvpolyLePred2 D.L y b)) (𝓝 b) :=
    Continuous.tendsto' (by fun_prop) _ _ (matrix_linear_mem_lem_1394 y b)
  filter_upwards [nhdsWithin_le_nhds (r ((cont_eq_lem_312 q).preimage_mem_nhds o')), nhdsWithin_le_nhds (r (abs_mem_lem_354 p q)),
    self_mem_nhdsWithin] with ξ a1 a2 a3
  obtain ⟨u, v⟩ := core_arithmetic_exists_lem_258 (core_arithmetic_eq_lem_13404 p a3)
  exact ⟨_, s ⟨a1, (matrix_linear_eq_lem_9360 h (a2 u)).1⟩, (matrix_linear_eq_lem_3852 p (a2 u)).trans v⟩, det_mem_lem_16 D⟩


end PureShimura.L
