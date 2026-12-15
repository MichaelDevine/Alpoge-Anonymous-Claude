import Proofs.AbelianHeights.EffectiveFormAbelianHeightsNe
import Proofs.AbelianHeights.AbelianHeightsNs538Inj
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace SmoothHypersurfaces.EffectiveForm
open AbelianHeightsNs538

theorem abelian_heights_eq_lem_3142 : IsComputableEqPred14 → MvpolyPolyCardStruct76 → AbelianHeightsNs158 → IsAbelianHeightsNeZeroPred94 → Arithmetic2.PointBounds.IsWittSubspaceEqPred1382 → IsLogHeightDiscrFinrankExistsPred8 := by
  intro cp wd matrixLinearDef_284 fl scheme_eq_lem_284
  have ad : ∀ f g : ℕ → ℕ, Primrec f → Primrec g → Primrec fun σ => f σ ^ g σ := fun f g a b => ((cp f g).1 a b).2.2.1
  have absDef_436 : ∀ k : ℕ, (Primrec fun g : ℕ => AbcStatement.tower 3 (k * (g + 1) ^ 5)) ∧ Monotone fun g : ℕ => AbcStatement.tower 3 (k * (g + 1) ^ 5) := matrix_linear_le_lem_224 ad
  obtain ⟨T, ⟨mvpolyPolyIdealDef_116, matrix_linear_ne_zero_lem_350⟩, IsProdLePred14⟩ : ∃ T, (Primrec T ∧ Monotone T) ∧ Arithmetic2.PointBounds.IsMvpolyPolyInfPlaceNeZeroPred4 T := ⟨_, absDef_436 _, scheme_eq_lem_284⟩
  obtain ⟨pE, C, mvpoly_poly_coeff_le_lem_92, hC⟩ := IsAbelianHeightsLePred24 ad mvpolyPolyIdealDef_116 matrix_linear_ne_zero_lem_350
  refine ⟨_, pE, C, mvpoly_poly_coeff_le_lem_92, fun σ b p N ι K _ _ _ y τ h_step_hyp_17758 pb MatrixLinearNs996 ⟨c, IsCoreArithmeticLtPred24, m, coreArithmeticDef_2492, u, v, ξ, f, fr, linear_recurrence_eq_lem_96, _, h_lt_hyp_930, hj, c1, c2⟩ int i => (AbelianHeightsNs538.mvpoly_poly_eq_lem τ i).trans ?_⟩
  choose R hR using fun k : Fin c × Fin p => ((hj k.1).2.2.2 k.2).2
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := deriv_sum_eq_zero_lem (u := fun k : Fin c × Fin p => u k.1 k.2) (v := fun a k => v k.1 a k.2) (fun k => (hR k).2) fun _ => rfl
  obtain ⟨a, a', h⟩ := fl b c m p N ι K y τ u (fun j => matrix_linear_eq_lem_128 (u j) (v j)) ξ f IsCoreArithmeticLtPred24 coreArithmeticDef_2492 MatrixLinearNs996 linear_recurrence_eq_lem_96 (fun a => (h_lt_hyp_930 a).1) (fun j => ⟨(hj j).1, (hj j).2.1, fun l e => (hj j).2.1
    (Matrix.det_eq_zero_of_column_eq_zero l fun s => (congrArg (v j s l / ·) e).trans (div_zero _))⟩) c1 c2 int
  rcases IsProdLePred14 (2 * (b + 1) ^ 5) (Fin p) (Fin c × Fin p) _ (le_trans (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul IsCoreArithmeticLtPred24 pb]) (small b))
    (fun k => core_arithmetic_lt_lem_330 (inj k) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (small b) ((wd _ _ b).2.2 (hR k).1).2.1 ((wd _ _ b).2.2 (hR k).1).2.2) K _
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun k : Fin c × Fin p => v k.1 s k.2) ⟨t1, t2, fun _ _ => rfl, matrix_linear_le_lem_2088⟩ with ⟨H, H0, CoreArithmeticNs2000, e⟩ | k
  · exact absurd (fr H ((wd _ H _).1 (CoreArithmeticNs2000.1.trans Nat.lt_two_pow_self.le) (mvpoly_poly_exists_lem_2 CoreArithmeticNs2000.2)) e) H0
  have h0 := (Height.zero_le_logHeight₁ _).trans (AbelianHeightsNs538.mvpoly_poly_eq_lem τ i)
  exact abelian_heights_le_lem_14 coreArithmeticDef_2492 (Nat.one_le_cast.2 finrank_pos) h0 (Real.log_natCast_nonneg N) (IsSumLtPred K) (hC σ b h_step_hyp_17758) h
    ((k (fun w t => .inr (a w, t)) (fun w t => .inr (a' w, t)) (fun w => (hj _).2.1) fun w => (hj _).2.1).trans (add_le_add le_rfl (monoAbsDef _ K)))
    (AbelianHeightsNs538.core_arithmetic_prop_lem_8 IsCoreArithmeticLtPred24 pb h0 (Nat.cast_nonneg _) (AbelianHeightsNs538.mvpoly_poly_eq_lem τ) fun l => matrixLinearDef_284 b _ K τ _ _ ((hj l.1).2.2.2 l.2).2)

end SmoothHypersurfaces.EffectiveForm
