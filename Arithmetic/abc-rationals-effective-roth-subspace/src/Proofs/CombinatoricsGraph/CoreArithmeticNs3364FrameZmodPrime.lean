import Proofs.CoreArithmetic.CoreArithmeticNs3364LawsCardStruct94
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticEqPart2

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

private theorem zmod_prop_of_prime_lem {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit ((q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right n <|
    (Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)

private theorem combinatorics_graph_eq_lem_252 {Γ : Type} (g h : SchemesCurvesNs400) (X : towerBound → Γ) :
    convex_measure_eq_lem_1760 (g * h * g⁻¹) (convex_measure_eq_lem_1760 g X) = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h X) := by
  funext ω
  change X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

section CoreArithmeticNs502
variable {ι : Type} {dep : ι → ℕ} {N q : ℕ}

private def absZmodZmodDef_4 (u c : ι → ZMod N) : (MatrixLinearNs1586 dep → ZMod N) →+ (MatrixLinearNs1586 dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false) + c (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (β, true)
    | (β, true) => u (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring

private theorem surj_prop_of_zmod_lem_2 (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (absZmodZmodDef_4 (dep := dep) u c) := by
  intro w
  let x : WittSubspaceNs122 dep → ZMod N := fun β => ((hu (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false) - c (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * x β + c (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * x β = w (β, false)
    ring
  · change u (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * (_ * w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]

private theorem zmod_eq_lem_380 (CombinatoricsGraphNs978 : ι → ℕ) (z : ι → ℤ)
    (E : MatrixLinearNs1586 dep → towerBound → ZMod N) (ω : towerBound) :
    (fun α => absZmodZmodDef_8 q CombinatoricsGraphNs978 z E α ω) =
      absZmodZmodDef_4 (fun l => (q : ZMod N) ^ CombinatoricsGraphNs978 l) (fun l => (z l : ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl

end CoreArithmeticNs502

theorem combinatorics_graph_prop_lem_216 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (S : CoreArithmeticNs1672 d n) {dep : ι → ℕ} {F : MatrixLinearNs1586 dep → convexMeasureDef_228} {z : ι → ℤ}
    {g : SchemesCurvesNs400} {y : A.M.F} {e p p' m : ℝ} (hF : ∀ α, Loc (F α))
    (hoff : IsConvexMeasureExistsPred96 (convexMeasureDef_894 g F) (G.matrix_linear_exists_lem dep z F) p')
    (hy : CoreArithmeticNs60.IsMvpolyPolyPropPred200 S F y e (p + p') m) : CoreArithmeticNs60.IsMvpolyPolyPropPred200 S F (g⁻¹ • y) e p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, convex_measure_eq_lem_1842, zmod_exists_lem_36, zmod_eq_lem_1172, -⟩ :=
      core_arithmetic_eq_lem_20226
  obtain ⟨B, hB, hP⟩ := hy
  refine ⟨B, hB, fun P h_step_hyp_48220 h_le_hyp_15198 E hE => ?_⟩
  let N := (P : ℕ) ^ n
  have h_le_hyp_1368 := convex_measure_eq_lem_1842 _ (convexMeasureDef_894 g F) (G.matrix_linear_exists_lem dep z F) _ p p' (zmod_exists_lem_36 _ F E p hE hF g) hoff
  let Φ := absZmodZmodDef_4 (dep := dep) (N := N) (fun _ => 1) fun l => ((-z l : ℤ) : ZMod N)
  have hcast : ∀ ω, Φ (fun α => ((G.matrix_linear_exists_lem dep z F α ω : ℤ) : ZMod N)) =
      fun α => ((F α ω : ℤ) : ZMod N) := by
    intro ω
    funext ⟨β, b⟩
    cases b
    · change (((F (β, false) + z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) • F (β, true)) ω : ℤ) : ZMod N) +
          ((-z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod N) * ((F (β, true) ω : ℤ) : ZMod N) =
        ((F (β, false) ω : ℤ) : ZMod N)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P h_step_hyp_48220 h_le_hyp_15198 _ <|
    zmod_eq_lem_1172 _ (G.matrix_linear_exists_lem dep z F) (fun α => convex_measure_eq_lem_1760 g (E α)) (p + p') F Φ h_le_hyp_1368
      (surj_prop_of_zmod_lem_2 _ _ fun _ => isUnit_one) hcast
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := hw _ fun β => funext fun ω =>
      congrArg (fun v => Φ v β) <| funext fun α =>
        congrFun ((combinatorics_graph_eq_lem_252 g h (E α)).trans (congrArg (convex_measure_eq_lem_1760 g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rwa [show A.primeDef_126 P (g⁻¹ • y) = g⁻¹ • A.primeDef_126 P y from MatrixLinearNs110.convex_measure_eq_lem_7158 P g⁻¹ y,
      _root_.dist_smul]

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N q : ℕ} [NeZero N]

theorem combinatorics_graph_eq_of_zmod_lem_92 (CombinatoricsGraphNs978 : ι → ℕ) (z : ι → ℤ) (E : MatrixLinearNs1586 dep → towerBound → ZMod N)
    (hq : IsUnit (q : ZMod N)) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    MatrixLinearNs1134 fun ω α => absZmodZmodDef_8 q CombinatoricsGraphNs978 z E α ω := by
  have hs := surj_prop_of_zmod_lem_2 (dep := dep) (fun l => (q : ZMod N) ^ CombinatoricsGraphNs978 l)
    (fun l => (z l : ZMod N)) fun l => hq.pow _
  convert hE.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 _ hs) using 1
  funext ω
  exact zmod_eq_lem_380 CombinatoricsGraphNs978 z E ω

omit [DecidableEq ι] [Fintype ι] in
theorem combinatorics_graph_eq_of_zmod_lem_132 (CombinatoricsGraphNs978 : ι → ℕ) (z : ι → ℤ) (E : MatrixLinearNs1586 dep → towerBound → ZMod N)
    (hq : IsUnit (q : ZMod N)) (y : ι → ZMod N) (hy : ∀ l, (q : ZMod N) ^ CombinatoricsGraphNs978 l * y l = z l) :
    G.matrix_linear_exists_lem dep y (absZmodZmodDef_8 q CombinatoricsGraphNs978 0 E) = absZmodZmodDef_8 q CombinatoricsGraphNs978 z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω + ((0 : ι → ℤ) (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ZMod N) * E (β, true) ω +
        y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * ((q : ZMod N) ^ CombinatoricsGraphNs978 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * E (β, true) ω) =
      E (β, false) ω + (z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ZMod N) * E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl

end Frame

namespace CoreArithmeticLawsNs2
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ)

theorem combinatorics_graph_prop_lem_280 (z : ι → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (b : ℝ) :
    a.IsCoreArithmeticNePred10 (a.coreArithmeticDef_2120 z s t b) := by
  intro P hP h_eq_hyp_1520 E hE h hh
  have hF := combinatorics_graph_eq_of_zmod_lem_92 a.val_fld_5054 z E (zmod_prop_of_prime_lem h_eq_hyp_1520 n) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix : (fun α => convex_measure_eq_lem_1760 h (absZmodZmodDef_8 a.q a.val_fld_5054 z E α)) =
      absZmodZmodDef_8 a.q a.val_fld_5054 z E := by
    funext ⟨β, b⟩ ω
    cases b
    · change convex_measure_eq_lem_1760 h (E (β, false)) ω + _ * convex_measure_eq_lem_1760 h (E (β, true)) ω =
        E (β, false) ω + _ * E (β, true) ω
      rw [hh, hh]
    · change _ * convex_measure_eq_lem_1760 h (E (β, true)) ω = _ * E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.prime_eq_fld P (absZmodZmodDef_8 a.q a.val_fld_5054 z E) (G.wt dep s t)).step b) =
    (K.level.prime_eq_fld P (absZmodZmodDef_8 a.q a.val_fld_5054 z E) (G.wt dep s t)).step b
  rw [← ConvexMeasureNs210.convex_measure_eq_lem_2926, ← ConvexMeasureNs210.convex_measure_eq_lem_14, hz.zmod_eq_lem_226 _ _ h hF, hfix]

theorem combinatorics_graph_eq_lem_1270 {α : Type} (U : α → primeZmodDef_32 A n (MatrixLinearNs1586 dep)) (x : ArtinGaloisJoinNs α)
    (hU : ∀ i, a.IsCoreArithmeticNePred10 (U i)) :
    a.IsCoreArithmeticNePred10 fun P E => x.eval fun i => U i P E := by
  intro P hP h_eq_hyp_1520 E hE h hh
  induction x with
  | atom i => exact hU i P hP h_eq_hyp_1520 E hE h hh
  | sup x y ihx ihy => exact (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716 _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646 _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)

end CoreArithmeticLawsNs2

end ExplicitBounds.CoreArithmeticNs3364
