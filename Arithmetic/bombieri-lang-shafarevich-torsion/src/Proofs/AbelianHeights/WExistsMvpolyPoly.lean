import Proofs.MatrixLinear.WCoreArithmeticNs134

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E
namespace ProjectiveVarieties.W
theorem AbelianHeightsNs302.val_exists_of_mvpoly_poly_lem {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : IsDiscreteValuationRing (v.valuation K).valuationSubring :=
  inferInstance
theorem AbelianHeightsNs302.computable_exists_lem_38 (up : IsIdealLePred) : ∃ U : ℕ → ℕ, Computable U ∧ ∀ (a b : ℕ) (c κ : ℕ → ℕ → ℕ → ℕ), EffectiveCase.ConvexMeasureNs78 a b c →
    (∀ N d r, 1 ≤ r → ∃ σ, N + d ≤ σ ∧ U σ ≤ κ N d r ∧ c N (U σ) r ≤ κ N d r) → SmoothCase.ConvexMeasureNs78 a b κ := by
  obtain ⟨U, hU, h⟩ := up
  refine ⟨U, hU, fun a b c κ w k N n d K _ _ S => ?_⟩
  obtain ⟨σ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := k N d (finrank ℚ K) finrank_pos
  have c0 : 0 ≤ SmoothHypersurfaces.EffectiveCase.cond_2 S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _))
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have l := mul_le_mul_of_nonneg_right (Nat.cast_le.2 linear_recurrence_eq_lem_320) c0
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := w N n (U σ) K S
  exact ⟨T, t1.trans (Real.exp_le_exp.2 l), fun J m => (t2 J m).imp fun G g => ⟨g.1, fun f x => ⟨(g.2 f x).1.totalDegree_le.trans linear_recurrence_eq_lem_500, fun α => ((g.2 f x).2 α).trans l⟩⟩,
    fun I m ln g => matrix_linear_le_lem_2088 I (h σ N n d a b K I linear_recurrence_eq_lem_486 m).1 ln fun v x => (h σ N n d a b K I linear_recurrence_eq_lem_486 m).2 _ (AbelianHeightsNs302.val_exists_of_mvpoly_poly_lem v) (g v x)⟩
theorem abelian_heights_eq_lem_1902 : CoreArithmeticNs14 → IsComputableEqPred14 → IsComputableMonoExistsPred → IsIdealLePred → CoreArithmeticNs3310 := by
  intro _ k cm up
  obtain ⟨U, hU, h⟩ := AbelianHeightsNs302.computable_exists_lem_38 up
  have c : ∀ g, Computable g → Computable fun σ => g (σ + U σ) + U σ := fun g x => ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1
  constructor <;> rintro ⟨G, hG, w⟩ <;> obtain ⟨g, x, m, l⟩ := cm G hG
  · exact ⟨_, c g x, fun a a0 => h a 0 _ _ (w a a0) fun N d r r1 => ⟨N + d + a, le_self_add, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
      Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩⟩
  · exact ⟨_, c g x, fun a b a0 matrix_linear_eq_lem_4104 => h a b _ _ (w a b a0 matrix_linear_eq_lem_4104) fun N d r _ => ⟨N + d + a + b + r, by omega, le_add_self, ((l _).trans (m (by omega))).trans le_self_add⟩⟩
end ProjectiveVarieties.W
