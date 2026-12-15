import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

private theorem combinatorics_graph_le_of_abs_lem_22 (hF : WittSubspaceNs340) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : logHeightFinrankDef_2 (s - (N : 𝓞 F)) ≤ logHeightFinrankDef_2 s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, matrix_linear_le_lem_250, -⟩ := hF s (-(N : 𝓞 F))
  have h_le_hyp_11796 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have matrix_linear_eq_lem_5150 : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (h_le_hyp_11796.trans matrix_linear_eq_lem_5150)
  rw [sub_eq_add_neg]
  linarith

private theorem combinatorics_graph_eq_of_abs_zmod_lem {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem combinatorics_graph_eq_lem_3992 : IsCoreArithmeticEqPred982 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, h_step_hyp_26672⟩ := S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.red C
  have h_le_hyp_14672 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : IsPadicValLogPrimeLePred g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX h_le_hyp_14672)⟩
  have m1 := L.prop_fld_698 hfg hg' S.val_fld_6058
  have diff_on_diff_exists_lem_8 : ∀ v, logNorm (s - (N v : A.CoreArithmeticNs16)) ≤ T := fun v =>
    (hF (s - (N v : A.CoreArithmeticNs16)) 0).2.1.trans ((combinatorics_graph_le_of_abs_lem_22 hF s (C.le v)).trans hT)
  have log_sum_prod_exists_lem := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.CoreArithmeticNs16))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (diff_on_diff_exists_lem_8 v)
  have abelian_heights_eq_lem_2914 : S.ConvexMeasureNs2124 0 fun P : A.CoreArithmeticInjNs2 => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (combinatorics_graph_eq_of_abs_zmod_lem (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and abelian_heights_eq_lem_2914 log_sum_prod_exists_lem) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : WittSubspaceNs46 P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := h_step_hyp_26672 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
