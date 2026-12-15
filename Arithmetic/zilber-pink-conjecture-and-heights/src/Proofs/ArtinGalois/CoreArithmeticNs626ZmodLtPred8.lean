import Proofs.CoreArithmetic.CoreArithmeticNs626AbelianHeightsLt
import Proofs.ArtinGalois.ArtinGaloisNs1388MatrixLinearEq

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace PureShimura.MatrixLinearNs1454.CoreArithmeticNs626
open PureShimura.ComplexAnalyticNs108.ArtinGaloisNs1388 Filter Topology
section
variable {C : Type} [NormedField C] [IsUltrametricDist C] (K : Subfield C) {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] C]
  (hj : ∀ c, algebraMap ℚ_[p] C c ∈ K)
def IsZmodLtPred8 : ConvexMeasureNs860 p where
  Λ := C
  G := CoreArithmeticNs4008 K
  a := ⟨⟨fun g => AlgEquiv.ofRingEquiv (f := g.1) fun c => g.2.2 _ (hj c), rfl⟩, fun _ _ => rfl⟩
  χ := complex_analytic_eq_lem_4 K p
  𝒪 := CoreArithmeticNs112 K
theorem core_arithmetic_eq_lem_17954 [IsAlgClosed C] [CharZero C] (odd : 2 < p) (lt : ‖(p : C)‖ < 1) (W : Subring C) (hW : ∀ a ∈ W, a ∈ K ∧ ‖a‖ ≤ 1)
    (hK : ∀ a ∈ K, ‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1)
    (den : ∀ (a : C) (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ ‖a - b‖ < ε)
    (g1 : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∃ τ : CoreArithmeticNs4008 K, ∀ a, IsAlgebraic K a → τ.1 a = σ a)
    (g2 : ∀ z : ℤ_[p]ˣ, ∃ g : CoreArithmeticNs4008 K, ∀ (i : ℕ) (ζ : C), ζ ^ p ^ i = 1 → g.1 ζ = ζ ^ z.1.appr i)
    (coreArithmeticDef_2204 : ∀ (j : ℕ) (ζ : C), ζ ^ p ^ j = 1 → ∀ x ∈ Subfield.closure (insert ζ K), ‖x‖ ≤ 1 → x ∈ Subring.closure (insert ζ W)) :
    ∃ (ζ : ℕ → C) (A : Subalgebra ℚ_[p] C), (IsZmodLtPred8 K hj).IsMatrixLinearEqPred1230 ζ A ∧ ∀ x : C, x ∈ A → IsAlgebraic K x := by
  obtain ⟨ζ, hζ⟩ := tower C p
  have matrixLinearDef_800 : ∀ a ∈ K, a ∈ algebraicClosure K C := fun a h => IntermediateField.algebraMap_mem _ (⟨a, h⟩ : K)
  let A : Subalgebra ℚ_[p] C := ⟨(algebraicClosure K C).toSubsemiring, fun c => matrixLinearDef_800 _ (hj c)⟩
  have matrix_eq_lem_2602 : ∀ x : C, x ∈ A ↔ IsAlgebraic K x := fun _ => mem_algebraicClosure_iff
  have deriv_norm_integral_le_lem_2 : Dense (A : Set C) := Metric.dense_iff.2 fun a ε e => (den a ε e).imp fun b h =>
    ⟨mem_ball_iff_norm'.2 h.2, (matrix_eq_lem_2602 b).2 h.1⟩
  have matrix_linear_le_lem_2338 : ∀ y ∈ A, (∀ g : CoreArithmeticNs4008 K, g.1 y ∈ A) ∧ ∃ N ∈ CoreArithmeticNs112 K, ∀ g ∈ N, g.1 y = y := fun y hy =>
    ⟨fun g => (matrix_eq_lem_2602 _).2 (((matrix_eq_lem_2602 y).1 hy).algHom (CoreArithmeticNs4008.mvpoly_poly_exists_of_ideal_prime_lem g).toAlgHom), (matrix_linear_eq_lem_1386 {y} fun a ha => by
      rw [Finset.mem_singleton.1 ha]; exact (matrix_eq_lem_2602 y).1 hy).imp fun N n => ⟨n.1, fun g hg => n.2 g hg y (Finset.mem_singleton_self _)⟩⟩
  refine ⟨ζ, A, ⟨odd, fun g => g.2.1, fun N h => ?_, norm_exists_lem_158, ⟨deriv_norm_integral_le_lem_2, matrix_linear_le_lem_2338⟩,
    fun N h => matrix_linear_eq_of_mvpoly_poly_lem lt (fun a ha => ⟨hK a ha, fun a1 => ?_⟩)
      (fun σ s a ha => (g1 σ s).elim fun τ t => (congrArg norm (t a ha)).symm.trans (τ.2.1 a)) h,
    ⟨IsPrimitiveRoot.one_right_iff.1 (hζ 0).1, ?_, fun j => ⟨(hζ j).2, ((hζ j).1.isOfFinOrder (pow_pos hp.1.pos j).ne').norm_eq_one.le,
      fun g => witt_subspace_iff_of_prime_lem_12 g j _ (hζ j).1.pow_eq_one⟩⟩, fun x hx fx x1 => ?_⟩, fun x => (matrix_eq_lem_2602 x).1⟩
  · obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := artin_galois_exists_lem_142 h
    exact ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, @norm_exists_of_surj_lem p _ _ _ (complex_analytic_eq_lem_4 K p) (fun z => (g2 z).imp fun g e => core_arithmetic_mem_lem_778 g z e) N n1 polynomial_rings_not_lem_24⟩
  · obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
    have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
    obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := res t t1
    have polynomial_rings_eq_lem_4406 : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact combinatorics_graph_le_lem_32 t1 mvpoly_poly_eq_lem_1986.le
    refine ⟨b, matrix_linear_eq_lem_4104, lt_of_le_of_lt ?_ mvpoly_poly_eq_lem_1986⟩
    simpa using abelian_heights_le_lem (Finset.range p) (fun _ => t) (norm_nonneg _) polynomial_rings_eq_lem_4406 fun _ => ⟨t1, le_rfl⟩
  · have := (hζ 1).1
    rw [pow_one] at this
    exact this.geom_sum_eq_zero hp.1.one_lt
  · obtain ⟨j, e⟩ := artin_galois_exists_lem_274 g1 (fun j => (hζ j).1) ((matrix_eq_lem_2602 x).1 hx) fx
    refine AddSubgroup.closure_mono ?_ (abs_exists_lem_496 W _ (coreArithmeticDef_2204 j _ (hζ j).1.pow_eq_one x e x1))
    rintro _ ⟨c, c1, i, rfl⟩
    exact ⟨c, matrixLinearDef_800 c (hW c c1).1, j, i, fun g _ => g.2.2 c (hW c c1).1, (hW c c1).2.trans (Nat.one_le_cast.2 hp.1.pos), rfl⟩
end

def MatrixLinearNs2538 {p : ℕ} [Fact p.Prime] (_ : ArtinGaloisNs880.CoreArithmeticNs3786 p) : Type := ℂ
section
variable {p : ℕ} [Fact p.Prime] (u : ArtinGaloisNs880.CoreArithmeticNs3786 p)
instance : NormedField (MatrixLinearNs2538 u) := u.v.ν.toNormedField
instance : IsUltrametricDist (MatrixLinearNs2538 u) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm u.v.sum_le_lem_288
instance : IsAlgClosed (MatrixLinearNs2538 u) := Complex.isAlgClosed
instance : CharZero (MatrixLinearNs2538 u) := inferInstanceAs (CharZero ℂ)
instance : NormedAlgebra ℚ_[p] (MatrixLinearNs2538 u) := { RingHom.toAlgebra (S := MatrixLinearNs2538 u) u.j with
  norm_smul_le := fun c x => ((map_mul u.v.ν (u.j c) x).trans (congrArg (· * u.v.ν x) (u.hj c).2)).le }
instance : CompleteSpace (MatrixLinearNs2538 u) := Metric.complete_of_cauchySeq_tendsto fun x hx =>
  (u.tendsto_eq_lem_400 x (((cauchySeq_iff_tendsto_dist_atTop_0.1 hx).comp (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp
    tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))).imp fun _ h => tendsto_iff_norm_sub_tendsto_zero.2 h.1
end

theorem polynomialRingsDef_528 : IsPolyDiscrFinrankExistsPred2 := fun p _ u odd => by
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := galois_mem_lem_4 p u
  obtain ⟨ζ, A, a, b⟩ := core_arithmetic_eq_lem_17954 (C := MatrixLinearNs2538 u) u.K (fun c => (u.hj c).1) odd (mvpoly_poly_val_lt_lem_4 u) u.W (fun a => (u.hW a).1)
    (fun a ha h => (u.polynomial_rings_eq_zero_of_inj_lem_4.1 a ha h).trans_eq u.v.hp.2.symm) u.polynomial_rings_eq_zero_of_inj_lem_4.2 u.den
    (fun σ h => (g1 σ h).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩) (fun z => (g2 z).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩)
    fun j ζ e => (coreArithmeticDef_2204 j ζ e).1
  exact ⟨IsZmodLtPred8 (C := MatrixLinearNs2538 u) u.K fun c => (u.hj c).1, RingEquiv.refl ℂ, (CoreArithmeticNs4008 (C := MatrixLinearNs2538 u) u.K).subtype, ζ, A,
    ⟨⟨inferInstanceAs (CompleteSpace (MatrixLinearNs2538 u)), fun _ => rfl, fun _ => rfl⟩, ⟨Subtype.val_injective, Set.ext fun σ =>
      ⟨fun ⟨g, e⟩ => e ▸ ⟨g.2.1, g.2.2, fun _ e => (Finset.notMem_empty _ e).elim⟩, fun h => ⟨⟨σ, h.1, h.2.1⟩, rfl⟩⟩,
      fun g => ⟨witt_subspace_iff_of_prime_lem_12 (C := MatrixLinearNs2538 u) g, fun _ => rfl⟩⟩,
      fun N ⟨c, c1, _, matrix_linear_eq_lem_12938⟩ => ⟨c, c1, fun g => (matrix_linear_eq_lem_12938 g).trans ⟨fun h => ⟨g.2.1, g.2.2, h⟩, fun h => h.2.2⟩⟩,
      fun c c1 => (matrix_linear_eq_lem_1386 (C := MatrixLinearNs2538 u) c c1).imp fun N n => ⟨n.1, fun g hg => ⟨g.2.1, g.2.2, n.2 g hg⟩⟩⟩, a, b⟩
theorem artin_galois_le_lem_292 : IsMatrixLinearEqPred438 := fun _ _ => polynomialRingsDef_528

end PureShimura.MatrixLinearNs1454.CoreArithmeticNs626
