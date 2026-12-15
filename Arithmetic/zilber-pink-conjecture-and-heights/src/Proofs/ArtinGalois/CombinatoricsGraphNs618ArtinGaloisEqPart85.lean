module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois678
public import Proofs.CoreArithmetic.FieldMapCoreArithmeticLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1586
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

theorem artin_galois_eq_of_inj_lem_14 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ Δ Δ' : Type} (Y : towerBound → Γ) {f : Γ → Δ}
    {g : Γ → Δ'} (h : Setoid.ker f = Setoid.ker g) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun o => f (Y o)) = IsMvpolyPolyIdealEqZeroPred12 W (fun o => g (Y o)) := by
  apply convex_measure_eq_lem_5488
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mpr he
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mp he

variable (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) {X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364}

theorem artin_galois_ne_zero_lem_268 (α : κ) : sumDef_204 α = w.m0 * D.M α * D.v₁ := by
  rw [D.prop_fld_952 α]
  simp only [ArtinGaloisNs2172.M, ArtinGaloisNs2172.N₀]
  ring

theorem artin_galois_ne_zero_lem_244 (α : κ) : w.m0 ≠ 0 ∧ D.M α ≠ 0 ∧ D.v₁ ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : sumDef_204 α ≠ 0 := NeZero.ne _
  have h2 : matrix_linear_exists_lem_1364 ≠ 0 := NeZero.ne _
  rw [artin_galois_ne_zero_lem_268 D α] at h1
  rw [D.prop_fld_516 α] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h2; simp [h]

open Classical in
theorem ideal_eq_lem_156 (hX : MatrixLinearNs1134 fun o i => X i o) {p : CoreArithmeticNs226 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun i : κ × Fin D.N => (D.artinGaloisDef_678 i.1 p).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o =>
      (Ideal.Quotient.mk (D.idealDef_218 p) (w.artinGaloisDef_1058 1 (fun o => IsZmodZmodLePred (sumDef_204 i.1) (X i o)) o),
        injDef_126 (D.Ω i.1) (IsZmodZmodLePred (sumDef_204 i.1) (X i o)), zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)))) = D.artinGaloisDef_1078 X p := by
  haveI : NeZero w.m0 := ⟨w.val_fld_6436.val_fld_5288.ne'⟩
  have h_le_hyp_10292 := convex_measure_iff_lem_316.1 hX
  have h_eq_hyp_9734 : ∀ i : κ × Fin D.N, IsConvexMeasureEqPred184 (D.artinGaloisDef_860 X i) (X i) := by
    intro i ω ω' h
    simp only [ArtinGaloisNs2172.artinGaloisDef_860, ArtinGaloisNs2172.artinGaloisDef_122, ArtinGaloisNs2172.artinGaloisDef_352, CombinatoricsGraphNs232.artinGaloisDef_1058, h]
  unfold ArtinGaloisNs2172.artinGaloisDef_1078
  by_cases hPs : p ∈ D.Ps
  · rw [if_pos hPs]
    unfold coreArithmeticDef_1216
    refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun i => ?_)
    beta_reduce
    haveI : NeZero (D.M i.1) := ⟨(artin_galois_ne_zero_lem_244 D i.1).2.1⟩
    haveI : NeZero D.v₁ := ⟨(artin_galois_ne_zero_lem_244 D i.1).2.2.1⟩
    haveI : NeZero (D.v' i.1) := ⟨(artin_galois_ne_zero_lem_244 D i.1).2.2.2⟩
    have h_le_hyp_566 : D.artinGaloisDef_678 i.1 p = D.s i.1 p := by simp only [ArtinGaloisNs2172.artinGaloisDef_678, if_pos hPs]
    rw [h_le_hyp_566]
    congr 1
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h0
      rw [CharP.cast_eq_zero_iff (PrimeZmodPrimeStruct p.1.P) (p.1.P : ℕ)] at h0
      have hlt : (w.m0 : ℝ) < ((p.1.P : ℕ) : ℝ) := lt_of_le_of_lt w.val_fld_6436.val_fld_1710 (D.prop_fld_2152 p hPs).2.1
      have hlt' : w.m0 < (p.1.P : ℕ) := by exact_mod_cast hlt
      exact absurd (Nat.le_of_dvd w.val_fld_6436.val_fld_5288 h0) (not_le.mpr hlt')
    have hn : D.idealDef_218 p = RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      simp only [ArtinGaloisNs2172.idealDef_218, if_pos hPs]
    exact artin_galois_eq_of_inj_lem_14 w.W (X i)
      (core_arithmetic_eq_of_ideal_lem_12 (artin_galois_ne_zero_lem_268 D i.1) (D.prop_fld_516 i.1) (w.matrix_linear_eq_of_mvpoly_poly_lem 1) p.1.ι hι hn)
  · have hP2 : p ∈ D.P₂ := by
      rcases Finset.mem_union.1 hp with h | h
      · exact absurd h hPs
      · exact h
    rw [if_neg hPs]
    have hI : CombinatoricsGraphNs454 (D.artinGaloisDef_860 X) := AnalyticZeroFree.CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 h_le_hyp_10292.2 h_eq_hyp_9734
    have hL : ∀ i, Loc (D.artinGaloisDef_860 X i) := fun i => Loc.convex_measure_eq_lem_7476 (h_le_hyp_10292.1 i).1 (h_eq_hyp_9734 i)
    calc _ = coreArithmeticDef_1216 w.W (D.artinGaloisDef_860 X) (D.a₂.toNNReal • 1) := by
          unfold coreArithmeticDef_1216
          refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun i => ?_)
          haveI : NeZero (D.M i.1) := ⟨(artin_galois_ne_zero_lem_244 D i.1).2.1⟩
          haveI : NeZero D.v₁ := ⟨(artin_galois_ne_zero_lem_244 D i.1).2.2.1⟩
          haveI : NeZero (D.v' i.1) := ⟨(artin_galois_ne_zero_lem_244 D i.1).2.2.2⟩
          have h_le_hyp_566 : D.artinGaloisDef_678 i.1 p = D.a₂ := by simp only [ArtinGaloisNs2172.artinGaloisDef_678, if_neg hPs, if_pos hP2]
          rw [h_le_hyp_566, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          congr 1
          have hn : D.idealDef_218 p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
            simp only [ArtinGaloisNs2172.idealDef_218, if_neg hPs]
          exact artin_galois_eq_of_inj_lem_14 w.W (X i)
            (core_arithmetic_eq_of_ideal_lem_10 (artin_galois_ne_zero_lem_268 D i.1) (D.prop_fld_516 i.1) (w.matrix_linear_eq_of_mvpoly_poly_lem 1) ⟨D.u i.1, rfl⟩ hn)
      _ = D.a₂.toNNReal • coreArithmeticDef_1216 w.W (D.artinGaloisDef_860 X) 1 := convex_measure_eq_lem_4372 w.W _ _
      _ = D.a₂.toNNReal • D.IsCoeffExistsPred14 X := by
          rw [zmod_exists_lem_20 w.W hI hL]
          rfl

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1586
