import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq
import Proofs.ConvexMeasure.GFiniteConvexMeasureMemPart3

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (primeZmodDef_40)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def IsAbsAbsMemPred (y : V → ι → WittSubspaceNs46 p) : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → Finset (ι → WittSubspaceNs46 p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => IsAbsAbsMemPred y x ∪ IsAbsAbsMemPred y x'
  | .inf x x' => IsAbsAbsMemPred y x ∪ IsAbsAbsMemPred y x'

private theorem abs_mem_lem_294 (y : V → ι → WittSubspaceNs46 p) {q : CoreArithmeticNs2806 ι V → Prop} {s : Finset (ι → WittSubspaceNs46 p)} :
    ∀ {x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)}, x.CoreArithmeticNs186 q → IsAbsAbsMemPred y x ⊆ s →
      x.CoreArithmeticNs186 fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [IsAbsAbsMemPred])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨abs_mem_lem_294 y hx.1 (fun _ h => hs (by simp [IsAbsAbsMemPred, h])),
      abs_mem_lem_294 y hx.2 (fun _ h => hs (by simp [IsAbsAbsMemPred, h]))⟩
  | .inf _ _, hx, hs => ⟨abs_mem_lem_294 y hx.1 (fun _ h => hs (by simp [IsAbsAbsMemPred, h])),
      abs_mem_lem_294 y hx.2 (fun _ h => hs (by simp [IsAbsAbsMemPred, h]))⟩
end Points

theorem witt_subspace_eq_lem_3312 : IsWittSubspaceEqPred382 := by
  classical
  intro h_step_hyp_26392 witt_subspace_eq_zero_lem_174 zmodDef_48 h_sum_hyp_72 h_step_hyp_28838 ι _ _ dep n k coeff_ne_zero_of_val_lem h_lin_indep_not_hyp h_step_hyp_41638 ε hε prop_fld_734 h_step_hyp_20680 h_step_hyp_53510 A ρ v₀ σ₀ hA core_arithmetic_eq_lem_15176 par
  have hne' : Nonempty (G.WittSubspaceNs122 dep) := ⟨⟨(coeff_ne_zero_of_val_lem.some, 0), (h_lin_indep_not_hyp coeff_ne_zero_of_val_lem.some).1⟩⟩
  set b : ℝ := (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ)
  have h_step_hyp_43146 : 100 * (b + 1) * ε ≤ 1 := h_step_hyp_20680
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, MatrixLinearNs922, CoreArithmeticStruct18, MatrixLinearNs816, h_step_hyp_53124, ok, convex_measure_eq_lem_7024⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := Arithmetic2.E.ConstantFamily.convex_measure_le_of_abs_lem_10 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have h_step_hyp_23924 : P.Δ = ε * P.N := h_step_hyp_53124 ▸ ok.abelian_heights_eq_lem_1160
  have h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p := by
    rw [MatrixLinearNs816, h_step_hyp_23924, CoreArithmeticStruct18, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (h_lin_indep_not_hyp i).2
  have base : ∀ (d : ArtinGaloisNs2300 ζ (σ ^ 2) (artinGaloisDef_1574 dep) E) (D : ℕ) (m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D) (h : PrimeStruct p (dep := dep) m.a.T D P.N),
      wittSubspaceDef_712 ξ E (zmodDef_304 dep p) σ ⟨A, ε, hA, hε⟩ = (G.IsZmodLePred14 d ok h_eq_hyp_4572 h).X.convexMeasureDef_642 (G.IsZmodLePred14 d ok h_eq_hyp_4572 h).P := by
    intro d D m h
    rw [(witt_subspace_eq_zero_lem_174 dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ ConvexMeasureNs2062.rel (G.convex_measure_eq_lem_5864.zmod_eq_lem_286 d hne' MatrixLinearNs922) (G.convex_measure_eq_lem_5864.measurable_abs_zmod_exists_lem d hne' MatrixLinearNs922 CoreArithmeticStruct18 h_step_hyp_23924)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := h_step_hyp_26392 dep p W n ζ ξ (σ ^ 2) l E P ok h_eq_hyp_4572 ∅ hp2 hdn hC hU
    let S := G.IsZmodLePred14 d ok h_eq_hyp_4572 h
    have sum_ne_zero_of_abs_lem := (abs_le.1 S.card_abs_le_lem_52).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_step_hyp_53124]; nlinarith
    have pos : 0 ≤ P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) P.N) := core_arithmetic_eq_lem_15176.le.trans convex_measure_eq_lem_7024
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (primeDef_218 _ P.N))) ≤
      S.X.convexMeasureDef_642 S.P - P.r * volume.real (primeDef_218 _ P.N) at sum_ne_zero_of_abs_lem
    nlinarith
  · obtain ⟨d, D, m, h, h_cont_hyp_126⟩ := h_step_hyp_26392 dep p W n ζ ξ (σ ^ 2) l E P ok h_eq_hyp_4572 (IsAbsAbsMemPred y x ∪ IsAbsAbsMemPred y x') hp2 hdn
      hC hU
    let S := G.IsZmodLePred14 d ok h_eq_hyp_4572 h
    have pr : ∀ a : CoreArithmeticNs2806 ι V, (a.ConvexMeasureSitesNs2 k ∧ ∀ v T θ, a = .t v T θ → y v ∈ IsAbsAbsMemPred y x ∪ IsAbsAbsMemPred y x') →
        IsWittSubspacePropPred28 S ((G.CoreArithmeticNs3364.S dep ⟨A, ε, hA, hε⟩ (G.absDef_576 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (matrixDef_172 ξ E (zmodDef_304 dep p) σ)) (submoduleAbsDef_4 p dep P.N y a) := fun a ha =>
      h_sum_hyp_72 dep p W n ζ ξ (σ ^ 2) l E d P ok h_eq_hyp_4572 D m h ⟨A, ε, hA, hε⟩ σ k y a witt_subspace_eq_zero_lem_174 zmodDef_48 hC h_lin_indep_not_hyp MatrixLinearNs922 CoreArithmeticStruct18 h_step_hyp_23924 ha.1
        fun v T θ e hT => h_cont_hyp_126 _ (ha.2 v T θ e) T hT
    have key := h_step_hyp_28838 dep S ((le_of_eq h_step_hyp_53124).trans prop_fld_734) (CoreArithmeticNs2806 ι V)
      (fun a => (G.CoreArithmeticNs3364.S dep ⟨A, ε, hA, hε⟩ (G.absDef_576 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (matrixDef_172 ξ E (zmodDef_304 dep p) σ)) (submoduleAbsDef_4 p dep P.N y) x x'
      ((abs_mem_lem_294 y hx Finset.subset_union_left).mono pr)
      ((abs_mem_lem_294 y hx' Finset.subset_union_right).mono pr)
    have h_step_hyp_4388 : CoreArithmeticNs3364.N ⟨A, ε, hA, hε⟩ * σ = P.N := CoreArithmeticStruct18.symm
    simp only [wittSubspaceDef_966, finrankDef_26, ArtinGaloisJoinNs.matrix_linear_eq_lem_13820]
    rw [h_step_hyp_4388, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.convex_measure_lt_lem_122.le)
    change Arithmetic2.E.ConstantFamily.coreArithmeticDef_2894 (Arithmetic2.E.ConstantFamily.absDef dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_step_hyp_53124]
    have hw' : ((absDef_456 x : ℝ) + absDef_456 x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (absDef_456 x : ℝ) + absDef_456 x' := by positivity
    rcases le_or_gt 0 (Arithmetic2.E.ConstantFamily.coreArithmeticDef_2894 (Arithmetic2.E.ConstantFamily.absDef dep)) with val_fld_5594 | val_fld_5594
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' val_fld_5594) hε.le).trans h_step_hyp_53510
    · have : Arithmetic2.E.ConstantFamily.coreArithmeticDef_2894 (Arithmetic2.E.ConstantFamily.absDef dep) * ((absDef_456 x : ℝ) + absDef_456 x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg val_fld_5594.le hw0) hε.le
      exact this.trans (by positivity)

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
