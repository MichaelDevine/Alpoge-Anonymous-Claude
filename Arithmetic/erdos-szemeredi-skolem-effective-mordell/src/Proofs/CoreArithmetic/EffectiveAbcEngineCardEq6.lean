import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.ConvexMeasure.ConvexMeasureNs1770CardNcardAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableAbsLe
import Proofs.ConvexMeasure.MatrixLinearConstructionWittSubspaceMem

open scoped NNReal
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_eq_lem_6 (j s : B → ℕ) : Fintype.card (MatrixLinearNs2108 p j s) =
    {I : MatrixLinearNs1650.WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) |
      ∀ β, MatrixLinearNs1650.WittSubspaceNs1048.absDef_436 p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_le_lem_132 (j s : B → ℕ) : 0 < Fintype.card (MatrixLinearNs2108 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [MatrixLinearNs1650.WittSubspaceNs1048.absDef_436]⟩⟩

private theorem convex_measure_le_lem_3746 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type}
    (G : MatrixLinearNs1280 M ι) {S : M.Sub Unit} (hS : G.MatrixLinearNs130 S) (H : Set ι) : S.matrixLinearDef_58 (G.card_abs_prod_le_lem H) ≤ S := by
  classical
  unfold MatrixLinearNs1280.card_abs_prod_le_lem Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.matrixLinearDef_58 f ≤ S)
    (fun f g hf hg => (Sub.submodule_matrix_le_lem_6 f g S).trans (sup_le hf hg))
    ((Sub.matrix_linear_le_lem_1668 S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.matrix_linear_le_lem_1668 S).trans_le bot_le

theorem core_arithmetic_eq_lem_8080 : IsPrimeExistsPred240 := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, witt_subspace_prop_of_exp_tot_deg_lem⟩ := ncard_abs_le_lem_56 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_eq_lem_6 j s, ← card_eq_lem_6 j fun β => s β + c * p ^ j β] at witt_subspace_prop_of_exp_tot_deg_lem
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (MatrixLinearNs2108 p j s) := Nat.cast_pos.2 (card_le_lem_132 j s)
  obtain ⟨C⟩ := convex_measure_eq_lem_6604 w s
  obtain ⟨Z⟩ : Nonempty (MatrixLinearConstructionNs.MatrixLinearNs598 C.𝕄 (Fintype.card (MatrixLinearNs2108 p j s) : ℝ)⁻¹) :=
    MatrixLinearConstructionNs.matrix_linear_eq_lem_13172 C.𝕄 (Fintype.card (MatrixLinearNs2108 p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (card_le_lem_132 j s).ne'))
  obtain ⟨a, ha⟩ := MatrixLinearConstructionNs.polynomial_rings_eq_lem_1816 C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := Z.submodule_eq_lem_6 S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.submodule_eq_lem_6
            lift_top := Z.matrix_linear_eq_lem_76
            length := fun S => ⟨?_, ?_⟩
            IsMatrixLinearIffPred80 := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl : MatrixLinearNs2108 p j s → MatrixLinearNs2108 p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.card_le_of_inj_lem_6 (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ matrixLinearDef_900 S := ENNReal.toReal_nonneg
    refine (Z.inj_card_eq_zero_lem_2 (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 witt_subspace_prop_of_exp_tot_deg_lem) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.convexMeasureDef_422, MatrixLinearConstructionNs.abs_eq_lem_1378]
    exact convex_measure_le_lem_3746 w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.abs_le_lem_1434 bound d).trans
      (mono (w.G.matrix_linear_eq_zero_lem_30 fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.abs_exists_lem_216 bound H).trans (a.G.matrix_linear_eq_zero_lem_30 fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.submodule_eq_lem_330 _).monotone_l (w.G.matrix_linear_eq_zero_lem_30 fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end Arithmetic2.EffectiveAbcEngine
